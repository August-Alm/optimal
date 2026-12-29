typedef struct task {
    port root, result;
    u64 slot, count, fan[CUT_LIMIT];
    pair principal[CUT_LIMIT], aux[CUT_LIMIT];
    unsigned workers;
    int done;
    struct task *next;
} task;

typedef struct {
    pthread_t thread;
    task *queue;
    u64 slots;
} worker;

static worker pool[MAX_WORKERS];
static struct reducer *coordinator;
static task tasks[MAX_WORKERS], *available;
static unsigned workers;
u64 sine_tasks;
static int stopping;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER, completed = PTHREAD_COND_INITIALIZER;

static port pack_peer(cut *part, port peer, u64 slot) {
    if (TAG(peer) == BUF) {
        buf *value = BUFP(peer);
        u64 count = atomic_load_explicit(&value->rc, memory_order_relaxed);
        if (count > 1 && count != UINT64_MAX && value->len <= part->copy_left) {
            buf *copy = bnew(value->len);
            memcpy(copy->d, value->d, value->len);
            part->copy_left -= value->len;
            drop(peer);
            return (port)copy | BUF;
        }
    }
    if (TAG(peer) != VAR && TAG(peer) < CON) return peer;
    if (peer == (slot << 16)) return 0;
    for (u64 index = 0; index < part->count; index++)
        if (part->source[index] == peer >> 17)
            return ((index + 1) << 17) | (peer & 0x1ffff);
    die("incomplete graph transfer");
    return 0;
}

static void receive(task *work, int release) {
    pthread_mutex_lock(&lock);
    while (!work->done) pthread_cond_wait(&completed, &lock);
    local.mem[work->slot] = work->result;
    if (release) {
        work->next = available;
        available = work;
    }
    pthread_mutex_unlock(&lock);
}

static task *reserve_task(void) {
    task *work;
    if (local.stream_width && local.pending == local.stream_base + local.stream_width) {
        work = local.outstanding[local.stream_base];
        receive(work, 0);
        memmove(local.outstanding + local.stream_base, local.outstanding + local.stream_base + 1,
                (local.stream_width - 1) * sizeof work);
        local.pending--;
        return work;
    } else {
        pthread_mutex_lock(&lock);
        if (!available) die("worker budget exhausted");
        work = available;
        available = work->next;
        pthread_mutex_unlock(&lock);
        return work;
    }
}

enum { OFFER_LIMIT = 32, SAMPLE_EXPANSIONS = 32, RETRY_EXPANSIONS = 256 };

static void reset_offers(void) {
    memset(local.attempts, 0, sizeof local.attempts);
    memset(local.retry_epoch, 0, sizeof local.retry_epoch);
}

static void swap_operands(port agent, port left) {
    u64 slot = agent >> 16;
    port right = local.mem[slot];
    wire(slot << 16, left);
    wire(agent ^ (FLIP << 4), right);
}

static void offer(port agent) {
    u64 slot = agent >> 16, code = KIND(agent) >> 4;
    if (code >= SWI || TAG(local.mem[slot]) != VAR) return;
    if ((local.stream_width || local.sample_slot) && local.stream_code != KIND(agent)) return;
    if (local.sample_slot && (local.stream_right || slot == local.sample_slot ||
                              local.epoch - local.sample_epoch >= SAMPLE_EXPANSIONS)) return;
    if (local.epoch < local.retry_epoch[code]) return;
    if (++local.attempts[code] >= OFFER_LIMIT)
        local.retry_epoch[code] = local.epoch + RETRY_EXPANSIONS;
    cut part;
    for (int pass = 0; pass < 16; pass++) {
        if (TAG(local.mem[slot]) != VAR) return;
        if (isolate(&part, local.mem[slot], slot << 16)) {
            if (!part.first_ref) return;
            port left = local.links[slot / 2].b;
            cut head;
            if (TAG(left) == VAR && isolate(&head, left, agent) &&
                head.first_ref && head.first_ref != part.first_ref) {
                if (!local.stream_width) {
                    if (local.sample_slot) {
                        if (head.first_ref != local.sample_left || part.first_ref != local.sample_right) return;
                        local.stream_right = 1;
                        swap_operands(agent, left);
                    } else {
                        local.stream_right = 0;
                        local.stream_code = KIND(agent);
                        local.sample_left = head.first_ref;
                        local.sample_right = part.first_ref;
                    }
                    local.sample_slot = slot;
                    local.sample_epoch = local.epoch;
                    return;
                }
                if (!local.stream_right) part = head;
            } else if (local.stream_width || local.sample_slot) return;
            for (unsigned job = 0; job < local.pending; job++)
                for (u64 index = 0; index < part.count; index++)
                    if (part.source[index] == local.outstanding[job]->slot / 2) return;
            task *work = reserve_task();
            local.attempts[code] = local.retry_epoch[code] = 0;
            if (local.stream_width && !local.stream_right) swap_operands(agent, left);
            work->done = 0;
            work->workers = local.stream_width ? 1 : local.budget / 2;
            if (!local.stream_width) local.budget -= work->workers;
            work->slot = slot;
            work->count = part.count;
            part.copy_left = 1u << 20;
            work->root = pack_peer(&part, local.mem[slot], slot);
            for (u64 index = 0; index < part.count; index++) {
                u64 node = part.source[index];
                work->principal[index] = (pair){pack_peer(&part, local.links[node].a, slot),
                                                pack_peer(&part, local.links[node].b, slot)};
                work->aux[index] = (pair){pack_peer(&part, local.mem[2 * node], slot),
                                          pack_peer(&part, local.mem[2 * node + 1], slot)};
                work->fan[index] = TAG(local.links[node].a) == DUP ? local.identity[node] : 0;
                rm(2 * node);
            }
            local.mem[slot] = ERA;
            local.outstanding[local.pending++] = work;
            pthread_mutex_lock(&lock);
            sine_tasks++;
            work->next = pool[local.worker_id].queue;
            pool[local.worker_id].queue = work;
            pthread_cond_signal(&ready);
            pthread_mutex_unlock(&lock);
            return;
        }
        if (!separate(&part)) return;
    }
}

static void join_operand(u64 slot) {
    if (local.sample_slot == slot) {
        local.sample_slot = 0;
        u64 code = local.stream_code >> 4;
        if (local.epoch - local.sample_epoch >= SAMPLE_EXPANSIONS) {
            local.attempts[code] = local.retry_epoch[code] = 0;
            local.stream_base = local.pending;
            local.stream_width = local.budget - 1;
        } else local.retry_epoch[code] = local.epoch + RETRY_EXPANSIONS;
        return;
    }
    if (!local.pending) return;
    task *work = local.outstanding[local.pending - 1];
    if (work->slot != slot) return;
    unsigned returned = work->workers;
    receive(work, 1);
    local.pending--;
    if (local.stream_width && local.pending >= local.stream_base) {
        local.budget = 1;
        if (local.pending == local.stream_base) {
            local.budget += local.stream_width;
            local.stream_width = 0;
        }
    } else {
        local.stream_width = 0;
        local.budget += returned;
    }
}

static task *steal(void) {
    for (unsigned offset = 1; offset <= workers; offset++) {
        worker *victim = &pool[(local.worker_id + offset) % workers];
        task *work = victim->queue;
        if (work) {
            victim->queue = work->next;
            return work;
        }
    }
    return NULL;
}

static void *worker_loop(void *context) {
    worker *self = context;
    local.worker_id = self - pool;
    pthread_mutex_lock(&lock);
    while (!stopping) {
        task *work = steal();
        if (!work) {
            pthread_cond_wait(&ready, &lock);
            continue;
        }
        pthread_mutex_unlock(&lock);
        if (!local.mem) {
            prepare_demand(definitions);
            local.mem = calloc(sine_cap, sizeof *local.mem);
            local.loc = malloc(max_nodes * sizeof *local.loc);
            if (!local.mem || (max_nodes && !local.loc)) die("worker allocation failed");
        }
        local.budget = work->workers;
        local.stream_width = local.sample_slot = 0;
        reset_offers();
        local.top = 2;
        local.fl = local.allocated = local.depth = 0;
        schedule_collection();
        local.mem[0] = work->root;
        for (u64 index = 0; index < work->count; index++) {
            u64 slot = mk();
            local.mem[slot] = work->aux[index].a;
            local.mem[slot + 1] = work->aux[index].b;
            local.links[slot / 2] = work->principal[index];
            local.identity[slot / 2] = work->fan[index];
            if (work->fan[index] > local.labels) local.labels = work->fan[index];
        }
        run(0);
        if (TAG(local.mem[0]) != NUM && TAG(local.mem[0]) != BUF) die("non-scalar worker result");
        work->result = local.mem[0];
        if (local.top > self->slots) self->slots = local.top;
        sweep(0);
        pthread_mutex_lock(&lock);
        work->done = 1;
        pthread_cond_broadcast(&completed);
    }
    coordinator->interactions += local.interactions;
    if (profiling && local.mem) {
        coordinator->collections += local.collections;
        coordinator->reclaimed += local.reclaimed;
        for (u64 key = 0; key < definitions; key++) coordinator->expansions[key] += local.expansions[key];
        for (unsigned site = 0; site < 4096; site++) {
            coordinator->instances[site] += local.instances[site];
            for (unsigned kind = 0; kind < 3; kind++)
                coordinator->crossings[site][kind] += local.crossings[site][kind];
        }
    }
    pthread_mutex_unlock(&lock);
    free(local.mem);
    free(local.loc);
    free(local.links);
    free(local.identity);
    free(local.waiting);
    free(local.expansions);
    return NULL;
}

static void classify_definitions(void) {
    impure = calloc(definitions, 1);
    if (!impure) die("definition classification failed");
    int changed;
    do {
        changed = 0;
        for (u64 key = 0; key < definitions; key++) {
            if (impure[key]) continue;
            port *def = defs[key];
            for (u64 index = 2; index < 3 + 2 * (def[0] + def[1]); index++) {
                port value = def[index];
                u64 code = (KIND(value) >> 4) & 0x7ff;
                if (TAG(value) == TOK || (TAG(value) == REF && impure[value >> 4]) ||
                    (TAG(value) == OPR && (code == PUSH || code == CALL))) {
                    impure[key] = 1;
                    changed = 1;
                    break;
                }
            }
        }
    } while (changed);
}

static void start_workers(void) {
    const char *setting = getenv("SINE_WORKERS");
    char *end;
    long requested = setting ? strtol(setting, &end, 10) : 1;
    if ((setting && *end) || requested < 1 || requested > MAX_WORKERS)
        die("SINE_WORKERS must be between 1 and 32");
    workers = (unsigned)requested;
    local.budget = workers;
    reset_offers();
    local.stream_width = local.sample_slot = 0;
    sine_tasks = stopping = 0;
    available = NULL;
    for (unsigned index = 1; index < workers; index++) {
        tasks[index].next = available;
        available = &tasks[index];
    }
    if (workers == 1) return;
    coordinator = &local;
    classify_definitions();
    memset(pool, 0, sizeof pool);
    for (unsigned index = 1; index < workers; index++)
        if (pthread_create(&pool[index].thread, NULL, worker_loop, &pool[index]))
            die("cannot start worker");
}

static void stop_workers(void) {
    if (workers == 1) return;
    pthread_mutex_lock(&lock);
    stopping = 1;
    pthread_cond_broadcast(&ready);
    pthread_mutex_unlock(&lock);
    u64 slots = local.top;
    for (unsigned index = 1; index < workers; index++) {
        pthread_join(pool[index].thread, NULL);
        slots += pool[index].slots;
    }
    if (profiling) fprintf(stderr, "workers=%u tasks=%llu total_slots=%llu\n", workers, (unsigned long long)sine_tasks,
                           (unsigned long long)slots);
    free(impure);
}