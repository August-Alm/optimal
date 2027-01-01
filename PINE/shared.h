typedef struct {
    struct reducer state;
    pthread_t thread;
    u64 root;
    int parked, draining;
    enum { IDLE, OFFERED, RUNNING, SUSPENDED, FINISHED } state_of_job;
    unsigned waiter;
    u64 operand, temporary;
} lane;

static lane lanes[MAX_WORKERS];
static struct reducer *heap;
static u64 barriers[CUT_LIMIT], rounds, fan_rounds;
static _Atomic u64 barrier_count;
static _Atomic u64 boundary_bits[64];
static unsigned active, remaining;
static unsigned widest;
static unsigned occupied;
static unsigned capacity, runnable[MAX_WORKERS];
static u64 promotions, suspensions, steals, resumes;
static _Atomic u64 modal_distributions;
static pair detached[MAX_WORKERS];

enum fan_status { SERIAL, AVAILABLE, FORCING, SCALAR, CONSTRUCTOR, STRUCTURE, PAUSED };
typedef struct {
    enum fan_status status;
    u64 output, proxy;
    port value;
    int consumed;
    unsigned waiter;
} fan_sync;
static fan_sync fans[CUT_LIMIT];
static u64 claims, waits, scalars, structures;
static u64 constructors, fields, deliveries;

enum { WINDOW = 16 };
typedef struct {
    u64 input, output, first, last;
    pair cells[WINDOW];
    int closed, sent;
} channel;
static channel channels[MAX_WORKERS];
static u64 pipelines, transfers, pipe_collections, pipe_fallbacks;
static u64 pipe_work;
static unsigned pipe_width;
static int pipe_done;

enum { REGION_MIN = 16384 };
struct region {
    u64 root, input, count, limit, capacity, collections, reclaimed, traced;
    uint32_t *nodes;
    u64 *stack, stack_capacity;
};
static struct region regions[MAX_WORKERS];
static uint32_t *positions;
static int local_gc;
static u64 region_collections, region_reclaimed, region_traced;

static void region_add(struct region *area, u64 node) {
    if (area->count == area->capacity) {
        area->capacity = area->capacity ? 2 * area->capacity : 1024;
        area->nodes = realloc(area->nodes, area->capacity * sizeof *area->nodes);
        if (!area->nodes) die("region allocation failed");
    }
    positions[node] = ++area->count;
    area->nodes[area->count - 1] = node;
}

enum visit_mode { ADOPT, EXPORT_CELL, TRACE_REGION };
#define REGION_MARK (1u << 31)

static inline void region_visit(struct region *area, port value, enum visit_mode mode, u64 *size) {
    if (TAG(value) != VAR && TAG(value) < CON) return;
    u64 node = value >> 17;
    if (!node) return;
    uint32_t pos = positions[node];
    if (mode == ADOPT) {
        if (pos) return;
        region_add(area, node);
    } else if (mode == EXPORT_CELL) {
        if (!pos) return;
        u64 last = area->nodes[--area->count];
        area->nodes[pos - 1] = last;
        positions[last] = pos;
        positions[node] = 0;
    } else {
        if (!pos) die("unowned node in pipeline region");
        if (area->nodes[pos - 1] & REGION_MARK) return;
        area->nodes[pos - 1] |= REGION_MARK;
    }
    if (*size == area->stack_capacity) {
        area->stack_capacity = area->stack_capacity ? 2 * area->stack_capacity : 256;
        area->stack = realloc(area->stack, area->stack_capacity * sizeof *area->stack);
        if (!area->stack) die("region stack allocation failed");
    }
    area->stack[(*size)++] = node;
}

static void region_walk(struct region *area, port start, enum visit_mode mode) {
    u64 size = 0;
    region_visit(area, start, mode, &size);
    while (size) {
        u64 node = area->stack[--size];
        region_visit(area, local.mem[node * 2], mode, &size);
        region_visit(area, local.mem[node * 2 + 1], mode, &size);
        if (local.links[node].a) region_visit(area, local.links[node].b, mode, &size);
    }
}

static void region_roots(struct region *area, enum visit_mode mode) {
    region_walk(area, area->root ? area->root << 16 : local.mem[0], mode);
    if (area->input) region_walk(area, area->input << 16, mode);
}

static int region_collect(struct region *area) {
    region_roots(area, TRACE_REGION);
    for (u64 pos = 0; pos < local.depth; pos++) region_walk(area, local.waiting[pos], TRACE_REGION);
    for (u64 slot = local.fl; slot; slot = local.mem[slot])
        area->nodes[positions[slot / 2] - 1] |= REGION_MARK;
    u64 before = local.credit;
    for (u64 pos = 0; pos < area->count; pos++) {
        u64 node = area->nodes[pos];
        if (node & REGION_MARK) area->nodes[pos] &= ~REGION_MARK;
        else {
            dispose_node(node);
            rm(2 * node);
        }
    }
    area->collections++;
    area->reclaimed += local.credit - before;
    u64 live = area->count - local.credit;
    area->traced += live;
    area->limit = 2 * live + REGION_MIN;
    return local.credit >= max_nodes + 4;
}

static void shared_roots(unsigned char *seen, u64 *stack, u64 *size) {
    if (!active) return;
    for (u64 index = 0; index < barrier_count; index++)
        mark(barriers[index] << 17, seen, stack, size);
    for (unsigned index = 0; index < active; index++) {
        struct reducer *state = &lanes[index].state;
        mark(lanes[index].root << 16, seen, stack, size);
        if (index && piping) {
            channel *edge = &channels[index];
            mark(edge->input << 16, seen, stack, size);
            for (u64 pos = edge->first; pos < edge->last; pos++)
                mark(edge->cells[pos % WINDOW].a, seen, stack, size);
        } else if (index) {
            mark(detached[index - 1].a, seen, stack, size);
            mark(detached[index - 1].b << 16, seen, stack, size);
        }
        for (u64 pos = 0; pos < state->depth; pos++) mark(state->waiting[pos], seen, stack, size);
    }
}

static void index_boundary(u64 node) {
    atomic_fetch_or_explicit(&boundary_bits[(node >> 6) & 63], 1ull << (node & 63), memory_order_release);
}

static int frozen(u64 node) {
    if (local.lane && !(atomic_load_explicit(&boundary_bits[(node >> 6) & 63], memory_order_acquire)
                         & (1ull << (node & 63)))) return 0;
    u64 count = atomic_load_explicit(&barrier_count, memory_order_acquire);
    for (u64 index = 0; index < count; index++)
        if (barriers[index] == node) return (int)index + 1;
    return 0;
}

static void prepare_fans(void) {
    if (modal_state.arena) modal_prepare(barriers, barrier_count);
    for (unsigned index = 0; index < 64; index++)
        atomic_store_explicit(&boundary_bits[index], 0, memory_order_relaxed);
    for (u64 index = 0; index < barrier_count; index++) {
        index_boundary(barriers[index]);
        pair link = local.links[barriers[index]];
        cut part = {0};
        int eligible = async_fans && (ISVAL(link.b) ||
            (TAG(link.b) == REF && !impure[link.b >> 4]) || isolate(&part, link.b, link.a));
        for (u64 pos = 0; eligible && pos < part.count; pos++)
            if (frozen(part.source[pos])) eligible = 0;
        fans[index] = (fan_sync){.status = eligible ? AVAILABLE : SERIAL};
    }
}

static void schedule(unsigned index, unsigned owner) {
    lanes[index].state_of_job = OFFERED;
    runnable[owner] |= 1u << index;
    pthread_cond_signal(&ready);
}

static void wake(unsigned *waiter) {
    if (*waiter) {
        schedule(*waiter - 1, local.worker_id);
        *waiter = 0;
    }
}

static int demand_fan(port edge, int key) {
    fan_sync *fan = &fans[key - 1];
    pthread_mutex_lock(&lock);
    if (fan->status == AVAILABLE && !local.claim) {
        fan->status = FORCING;
        fan->output = edge >> 16;
        local.claim = key;
        claims++;
        pthread_mutex_unlock(&lock);
        return 1;
    }
    if (fan->status == FORCING && !local.claim) {
        waits++;
        local.await_fan = key;
        pthread_mutex_unlock(&lock);
        return 0;
    }
    int ready_now = fan->status == SCALAR || fan->status == CONSTRUCTOR;
    if (fan->status == CONSTRUCTOR) deliveries++;
    if (ready_now) fan->consumed = 1;
    pthread_mutex_unlock(&lock);
    if (!ready_now) return 0;
    wire(fan->value, local.mem[edge >> 16]);
    local.mem[edge >> 16] = ERA;
    return 2;
}

enum { SPINE_LIMIT = 16 };

static int isolated_field(u64 slot) {
    for (unsigned pass = 0; pass < SPINE_LIMIT; pass++) {
        port value = local.mem[slot];
        if (TAG(value) == NUM || TAG(value) == BUF || value == ERA) return 1;
        if (TAG(value) == REF) return !impure[value >> 4];
        cut part = {0};
        if (isolate(&part, value, slot << 16)) return 1;
        u64 ready_count = 0;
        for (u64 index = 0; index < part.count; index++) {
            u64 node = part.source[index];
            if (RAW(local.links[node].a) == DUP) part.source[ready_count++] = node;
        }
        part.count = ready_count;
        if (!separate(&part)) return 0;
    }
    return 0;
}

static int publish_constructor(port agent, port value, fan_sync *fan) {
    u64 binders[SPINE_LIMIT], args[SPINE_LIMIT];
    unsigned count = 0, arity = 0, selected = SPINE_LIMIT;
    port body = value;
    while (RAW(body) == LAM && count < SPINE_LIMIT) {
        u64 slot = body >> 16;
        if (TAG(local.mem[slot]) != ERA) {
            if (selected != SPINE_LIMIT) return 0;
            selected = count;
        }
        binders[count++] = slot;
        body = local.mem[slot + 1];
    }
    int product = RAW(value) == PAIR;
    if (product) {
        args[arity++] = value >> 16;
        args[arity++] = (value >> 16) + 1;
    } else {
        if (selected == SPINE_LIMIT) return 0;
        port handler = local.mem[binders[selected]];
        while (RAW(handler) == APP && arity < SPINE_LIMIT) {
            args[arity++] = handler >> 16;
            handler = local.mem[(handler >> 16) + 1];
        }
        if (handler != (binders[count - 1] + 1) << 16) return 0;
    }
    if (local.credit < count + 2 * arity) return 0;
    unsigned needed = 0;
    for (unsigned index = 0; index < arity; index++) {
        if (!isolated_field(args[index])) return 0;
        port input = local.mem[args[index]];
        if (TAG(input) != NUM && TAG(input) != BUF && input != ERA) needed++;
    }

    pthread_mutex_lock(&lock);
    u64 next = barrier_count;
    if (next + needed > CUT_LIMIT) {
        atomic_store_explicit(&collect_requested, 1, memory_order_relaxed);
        pthread_mutex_unlock(&lock);
        return -1;
    }
    port target = 0, binder = 0;
    if (product) {
        u64 slot = mk();
        fan->value = KIND(value) | slot << 16;
        local.links[slot / 2] = (pair){0, 0};
    }
    for (unsigned index = 0; index < count; index++) {
        u64 slot = mk();
        if (!index) {
            fan->value = LAM | slot << 16;
            local.links[slot / 2] = (pair){0, 0};
        } else wire(target, LAM | slot << 16);
        if (index == selected) binder = slot << 16;
        else local.mem[slot] = ERA;
        target = (slot + 1) << 16;
    }
    for (unsigned index = 0; index < arity; index++) {
        u64 slot = product ? (fan->value >> 16) + index : mk(), original = args[index];
        if (!product) {
            wire(binder, APP | slot << 16);
            binder = (slot + 1) << 16;
        }
        port input = local.mem[original];
        if (TAG(input) == NUM || TAG(input) == BUF || input == ERA) {
            if (TAG(input) == BUF) retain(BUFP(input));
            local.mem[slot] = input;
        } else {
            u64 child = mk(), side = fan->output & 1;
            wire(relocate_agent(agent, child, 0), input);
            wire(original << 16, (child + side) << 16);
            wire(slot << 16, (child + !side) << 16);
            barriers[next] = child / 2;
            index_boundary(child / 2);
            fans[next++] = (fan_sync){.status = AVAILABLE};
        }
    }
    if (!product) wire(binder, target);
    fields += needed;
    constructors++;
    atomic_store_explicit(&barrier_count, next, memory_order_release);
    pthread_mutex_unlock(&lock);
    wire(value, local.mem[fan->output]);
    return 1;
}

static int expose_fan(port agent, port value) {
    if (barriers[local.claim - 1] != agent >> 17) return 0;
    fan_sync *fan = &fans[local.claim - 1];
    u64 output = fan->output;
    int scalar = TAG(value) == NUM || TAG(value) == BUF;
    int constructor = RAW(value) == LAM || RAW(value) == PAIR ? publish_constructor(agent, value, fan) : 0;
    if (constructor < 0) return -1;
    if (scalar) {
        if (TAG(value) == BUF) retain(BUFP(value));
        fan->value = value;
        wire(value, local.mem[output]);
    } else if (!constructor) {
        u64 proxy = mk(), copy = mk();
        fan->proxy = proxy;
        local.links[proxy / 2] = (pair){0, 0};
        local.mem[proxy + 1] = ERA;
        wire((copy + (output & 1)) << 16, local.mem[output]);
        wire((copy + !(output & 1)) << 16, proxy << 16);
        wire(relocate_agent(agent, copy, 0), value);
    }
    local.mem[output] = ERA;
    pthread_mutex_lock(&lock);
    fan->status = scalar ? SCALAR : constructor ? CONSTRUCTOR : STRUCTURE;
    if (scalar) scalars++; else structures++;
    wake(&fans[local.claim - 1].waiter);
    local.claim = 0;
    pthread_mutex_unlock(&lock);
    return 1;
}

static int finish_fans(void) {
    int connected = 0;
    u64 pending = 0;
    for (u64 index = 0; index < barrier_count; index++) {
        fan_sync *fan = &fans[index];
        if (fan->status != SCALAR && fan->status != STRUCTURE && fan->status != CONSTRUCTOR) {
            barriers[pending++] = barriers[index];
            continue;
        }
        port peer = local.mem[fan->output ^ 1];
        if (fan->status == STRUCTURE) {
            connected = 1;
            wire(local.mem[fan->proxy], peer);
            rm(fan->proxy);
        } else if (!fan->consumed) wire(fan->value, peer);
        rm(2 * barriers[index]);
    }
    barrier_count = pending;
    return connected || pending > CUT_LIMIT - SPINE_LIMIT;
}

enum { PIPE_BATCH = 1024 };
static u64 packed_free, refills, batched, parallel_sweeps;
static const unsigned char *sweep_marks;

static int shared_reserve(void) {
    struct region *area = local.region;
    if (area && area->count >= area->limit && region_collect(area)) return 1;
    u64 previous = local.fl;
    pthread_mutex_lock(&lock);
    refills++;
    u64 limit = max_nodes + 260;
    while (packed_free && local.credit < max_nodes + 4) {
        u64 head = heap->fl, tail = heap->mem[head + 1];
        u64 count = heap->links[head / 2].b;
        heap->fl = heap->mem[tail];
        if (!local.fl) local.tail = tail;
        heap->mem[tail] = local.fl;
        local.fl = head;
        local.credit += count;
        heap->allocated += count;
        packed_free -= count;
        batched += count;
    }
    if (packed_free || local.credit > limit) limit = local.credit;
    while (local.credit < limit && heap->fl) {
        u64 slot = heap->fl;
        heap->fl = heap->mem[slot];
        heap->allocated++;
        if (!local.fl) local.tail = slot;
        local.mem[slot] = local.fl;
        local.fl = slot;
        local.credit++;
    }
    u64 first = heap->top, count = limit - local.credit;
    if (count > (pine_cap - first) / 2) count = (pine_cap - first) / 2;
    heap->top += 2 * count;
    heap->allocated += count;
    if (async_fans && heap->allocated >= heap->threshold && heap->allocated >= modal_state.floor)
        atomic_store_explicit(&collect_requested, 1, memory_order_relaxed);
    pthread_mutex_unlock(&lock);
    if (count && !local.fl) local.tail = first;
    for (u64 slot = first; slot < first + 2 * count; slot += 2) {
        local.mem[slot] = local.fl;
        local.fl = slot;
    }
    local.credit += count;
    if (area) for (u64 slot = local.fl; slot != previous; slot = local.mem[slot])
        region_add(area, slot / 2);
    return local.credit >= max_nodes + 4;
}

static void reconnect(unsigned index) {
    lane *child = &lanes[index];
    wire(child->operand << 16, local.mem[child->temporary]);
    rm(child->temporary);
    child->state_of_job = IDLE;
    occupied--;
    local.children &= ~(1u << index);
}

static int lane_join(unsigned index) {
    pthread_mutex_lock(&lock);
    if (lanes[index].state_of_job == FINISHED) reconnect(index);
    else local.await_child = index + 1;
    pthread_mutex_unlock(&lock);
    return !local.await_child;
}

static int distribute_local_leaf(const cut *part, port agent) {
    for (u64 index = 0; index < part->count; index++) {
        u64 node = part->source[index];
        if (frozen(node)) continue;
        pair link = local.links[node];
        if (RAW(link.a) != DUP || (RAW(link.b) != NUM && RAW(link.b) != BUF)) continue;
        port first = local.mem[2 * node], second = local.mem[2 * node + 1];
        if (RAW(first) != VAR || RAW(second) != VAR || !(first >> 17) || !(second >> 17)) continue;
        if ((first >> 17) == (agent >> 17) || (second >> 17) == (agent >> 17)) continue;
        if (frozen(first >> 17) || frozen(second >> 17)) continue;
        if (local.mem[first >> 16] != PINE_VAR(node, 0) || local.mem[second >> 16] != PINE_VAR(node, 1)) continue;
        distribute_leaf(2 * node, link.b);
        if (profiling) atomic_fetch_add_explicit(&modal_distributions, 1, memory_order_relaxed);
        return 1;
    }
    return 0;
}

static int isolate_operands(cut *first, cut *second, port agent, port left) {
    u64 slot = agent >> 16;
    for (unsigned pass = 0;; pass++) {
        cut *failed;
        if (!isolate(first, left, agent)) failed = first;
        else if (!first->first_ref) return 0;
        else if (!isolate(second, local.mem[slot], slot << 16)) failed = second;
        else return second->first_ref != 0;
        if (!modal_admission || pass == SPINE_LIMIT || !distribute_local_leaf(failed, agent)) return 0;
    }
}

static int lane_offer(port agent, port left) {
    u64 slot = agent >> 16, code = KIND(agent) >> 4;
    if (!async_fans || active == capacity || local.claim || local.epoch < local.retry_epoch[code] ||
        atomic_load_explicit(&collect_requested, memory_order_relaxed)) return 0;
    cut first, second;
    if (!isolate_operands(&first, &second, agent, left)) {
        unsigned delay = local.attempts[code] ? local.attempts[code] : 1;
        local.retry_epoch[code] = local.epoch + delay;
        if (delay < RETRY_EXPANSIONS) local.attempts[code] = delay * 2;
        return 0;
    }
    local.attempts[code] = 0;
    int reverse = 0;
    for (unsigned offset = 1; offset <= 16; offset++) {
        port ref = local.recent[(local.epoch - offset) & 15];
        if (ref == first.first_ref) break;
        if (ref == second.first_ref) { reverse = 1; break; }
    }
    if (local.credit <= max_nodes + 4) return 0;
    pthread_mutex_lock(&lock);
    unsigned index = active;
    while (index < capacity && lanes[index].state_of_job != IDLE) index++;
    if (index == capacity && local.children) {
        for (unsigned pending = local.children; pending; pending &= pending - 1) {
            unsigned child = __builtin_ctz(pending);
            if (lanes[child].state_of_job == FINISHED) {
                reconnect(child);
                index = child;
                break;
            }
        }
    }
    if (index == capacity) {
        if (local.children) local.await_child = __builtin_ctz(local.children) + 1;
        pthread_mutex_unlock(&lock);
        return local.await_child != 0;
    }
    if (reverse) swap_operands(agent, left);
    lane *child = &lanes[index];
    child->temporary = mk();
    child->operand = slot;
    local.mem[child->temporary + 1] = ERA;
    local.links[child->temporary / 2] = (pair){0, 0};
    wire(child->temporary << 16, local.mem[slot]);
    local.mem[slot] = FUTURE | ((port)index << 4);
    local.children |= 1u << index;
    child->draining = 0;
    child->state.depth = 0;
    schedule(index, local.worker_id);
    if (++occupied > widest) widest = occupied > workers ? workers : occupied;
    promotions++;
    pine_tasks++;
    pthread_mutex_unlock(&lock);
    return reverse;
}

static void slice(lane *job) {
    if (!job->draining) {
        if (job - lanes >= active) reduce(job->temporary, 2);
        else if (!job->parked) reduce(job->root, 2);
        if (local.await_child || local.await_fan) return;
        job->draining = 1;
    }
    while (local.children) if (!lane_join(__builtin_ctz(local.children))) return;
    if (local.claim) {
        pthread_mutex_lock(&lock);
        fans[local.claim - 1].status = PAUSED;
        wake(&fans[local.claim - 1].waiter);
        local.claim = 0;
        pthread_mutex_unlock(&lock);
    }
}

static lane *take_lane(unsigned worker) {
    for (unsigned offset = 0; offset < workers; offset++) {
        unsigned owner = (worker + offset) % workers;
        unsigned mask = runnable[owner];
        if (!mask) continue;
        unsigned index = offset ? __builtin_ctz(mask) : 31 - __builtin_clz(mask);
        runnable[owner] &= ~(1u << index);
        if (offset && !sweep_marks) steals++;
        lane *job = &lanes[index];
        job->state_of_job = RUNNING;
        current = &job->state;
        local.worker_id = worker;
        if (local.await_child || local.await_fan) resumes++;
        if (local.await_child) reconnect(local.await_child - 1);
        local.await_child = local.await_fan = 0;
        return job;
    }
    return NULL;
}

static int list_cell(port value, pair *cell) {
    if (RAW(value) == PAIR) {
        u64 slot = value >> 16;
        port head = local.mem[slot];
        if (KIND(value) == (PAIR | 1 << 4) && head == ERA && local.mem[slot + 1] == ERA) {
            *cell = (pair){value, 0};
            return 1;
        }
        if (KIND(value) != (PAIR | 2 << 4) || local.mem[slot + 1] == ERA) return 0;
        cut part;
        if (TAG(head) != NUM && TAG(head) != BUF && TAG(head) != REF &&
            !isolate(&part, head, slot << 16)) return 0;
        *cell = (pair){value, slot + 1};
        return 1;
    }
    if (RAW(value) != LAM) return 0;
    u64 outer = value >> 16;
    port next = local.mem[outer + 1];
    if (RAW(next) != LAM) return 0;
    u64 inner = next >> 16;
    if (local.mem[outer] == (inner + 1) << 16 && TAG(local.mem[inner]) == ERA) {
        *cell = (pair){value, 0};
        return 1;
    }
    port head = local.mem[inner];
    if (TAG(local.mem[outer]) != ERA || RAW(head) != APP) return 0;
    port tail = local.mem[(head >> 16) + 1];
    if (RAW(tail) != APP || local.mem[(tail >> 16) + 1] != (inner + 1) << 16) return 0;
    port field = local.mem[head >> 16];
    if (TAG(field) != NUM && TAG(field) != BUF && TAG(field) != REF) {
        cut part;
        if (!isolate(&part, field, (head >> 16) << 16)) return 0;
    }
    *cell = (pair){value, tail >> 16};
    return 1;
}

static void notify_stage(unsigned index) {
    if (lanes[index].state_of_job == SUSPENDED) schedule(index, index);
}

static void stop_pipeline(void) {
    atomic_store_explicit(&collect_requested, 1, memory_order_relaxed);
    for (unsigned index = 0; index < active; index++) notify_stage(index);
}

static void advance_stage(unsigned index) {
    lane *job = &lanes[index];
    port value = local.mem[job->root];
    if (atomic_load_explicit(&collect_requested, memory_order_relaxed)) {
        stop_pipeline();
    } else if (TAG(value) == VAR && index + 1 < active && !channels[index + 1].closed) {
        channel *source = &channels[index + 1];
        if (source->first == source->last) {
            job->state_of_job = SUSPENDED;
            return;
        }
        pair cell = source->cells[source->first++ % WINDOW];
        if (local.region) region_walk(local.region, cell.a, ADOPT);
        wire(local.mem[source->input], cell.a);
        if (cell.b) wire(source->input << 16, cell.b << 16);
        else {
            local.mem[source->input] = ERA;
            source->closed = 1;
        }
        notify_stage(index + 1);
        schedule(index, index);
        return;
    } else if (index) {
        channel *sink = &channels[index];
        pair cell;
        if (!list_cell(value, &cell)) {
            pipe_fallbacks++;
            pipe_done = 1;
            stop_pipeline();
        } else if (sink->last - sink->first == WINDOW) {
            job->state_of_job = SUSPENDED;
            return;
        } else {
            if (cell.b) {
                wire(sink->output << 16, local.mem[cell.b]);
                local.mem[cell.b] = ERA;
            } else local.mem[sink->output] = ERA;
            local.links[cell.a >> 17] = (pair){0, 0};
            if (local.region) region_walk(local.region, cell.a, EXPORT_CELL);
            sink->cells[sink->last++ % WINDOW] = cell;
            transfers++;
            notify_stage(index - 1);
            if (cell.b) {
                schedule(index, index);
                return;
            }
            sink->sent = 1;
        }
    } else {
        pipe_done = 1;
        stop_pipeline();
    }
    job->state_of_job = IDLE;
    if (!--remaining) pthread_cond_broadcast(&ready);
}

static void sweep_range(unsigned index) {
    u64 nodes = heap->top / 2 - 1;
    u64 first = nodes * index / active + 1, end = nodes * (index + 1) / active + 1;
    u64 batch_tail = 0, size = 0;
    for (u64 node = end; node-- > first;) {
        if (sweep_marks[node]) continue;
        dispose_node(node);
        u64 slot = node * 2;
        if (!local.fl) local.tail = slot;
        local.mem[slot] = local.fl;
        local.fl = slot;
        local.credit++;
        if (!size) batch_tail = slot;
        if (++size == PIPE_BATCH) {
            local.mem[slot + 1] = batch_tail;
            local.links[node].b = size;
            size = 0;
        }
    }
    if (size) {
        local.mem[local.fl + 1] = batch_tail;
        local.links[local.fl / 2].b = size;
    }
}

#ifdef PINE_NATIVE_REDUCTIONS
struct native_batch {
    struct native_batch *next;
    const struct reduction *plan;
    port input, acc, *values;
    i64 first;
    u64 count, left, grain;
    unsigned running;
};
static struct native_batch *batches;
static u64 native_chunks, native_help, native_calls;

static port map_chunk(const struct reduction *plan, port input, i64 first, u64 count,
                      port acc, port *values) {
    for (u64 offset = 0; offset < count; offset++) {
        port index = NUMP(first - (i64)offset);
        port value = plan->mapper(plan->mode == INDEXED ? index : input, index);
        if (values) values[offset] = value;
        else acc = op(plan->combine, acc, value);
    }
    return acc;
}

static void run_chunk(struct native_batch *batch) {
    u64 size = batch->left < batch->grain ? batch->left : batch->grain;
    u64 offset = batch->count - batch->left;
    batch->left -= size;
    batch->running++;
    if (!batch->left) {
        struct native_batch **link = &batches;
        while (*link != batch) link = &(*link)->next;
        *link = batch->next;
    }
    pthread_mutex_unlock(&lock);
    port partial = map_chunk(batch->plan, batch->input, batch->first - (i64)offset, size,
                             NUMP(batch->plan->combine == MUL), batch->values ? batch->values + offset : NULL);
    pthread_mutex_lock(&lock);
    if (!batch->values) batch->acc = op(batch->plan->combine, batch->acc, partial);
    native_chunks++;
    if (!--batch->running && !batch->left) pthread_cond_broadcast(&completed);
}

static port native_reduce(const struct reduction *plan, port input, i64 first, port acc) {
    u64 count = first - INT(plan->limit);
    if (choosing_pool && async_fans && count >= 1024 && !local.sample_slot && !local.stream_width)
        shared_start();
    if (!shared_mode || count < 16) return map_chunk(plan, input, first, count, acc, NULL);
    enum { ORDERED_WINDOW = 4096 };
    int ordered = plan->combine == FADD || plan->combine == FMUL;
    port *values = ordered ? malloc(ORDERED_WINDOW * sizeof *values) : NULL;
    if (ordered && !values) return map_chunk(plan, input, first, count, acc, NULL);
    while (count) {
        u64 size = ordered && count > ORDERED_WINDOW ? ORDERED_WINDOW : count;
        u64 grain = (size + workers * 8 - 1) / (workers * 8);
        struct native_batch batch = {.plan = plan, .input = input, .acc = acc, .values = values,
            .first = first, .count = size, .left = size, .grain = grain < 4 ? 4 : grain};
        pthread_mutex_lock(&lock);
        native_calls += size;
        batch.next = batches;
        batches = &batch;
        pthread_cond_broadcast(&ready);
        while (batch.left) run_chunk(&batch);
        while (batch.running) pthread_cond_wait(&completed, &lock);
        pthread_mutex_unlock(&lock);
        acc = batch.acc;
        if (values) for (u64 index = 0; index < size; index++) acc = op(plan->combine, acc, values[index]);
        first -= (i64)size;
        count -= size;
    }
    free(values);
    return acc;
}
#endif

static void work_loop(unsigned worker) {
    for (;;) {
        if (stopping || (!worker && !remaining)) return;
        lane *job = take_lane(worker);
        if (!job) {
#ifdef PINE_NATIVE_REDUCTIONS
            if (batches) {
                native_help++;
                run_chunk(batches);
                continue;
            }
#endif
            pthread_cond_wait(&ready, &lock);
            continue;
        }
        pthread_mutex_unlock(&lock);
        if (sweep_marks) sweep_range(job - lanes);
        else if (piping) reduce(job->root, 2);
        else slice(job);
        pthread_mutex_lock(&lock);
        unsigned index = job - lanes;
        if (sweep_marks) {
            job->state_of_job = IDLE;
            if (!--remaining) pthread_cond_broadcast(&ready);
        } else if (piping) advance_stage(index);
        else if (local.await_child || local.await_fan) {
            suspensions++;
            job->state_of_job = SUSPENDED;
            if (local.await_child && lanes[local.await_child - 1].state_of_job != FINISHED)
                lanes[local.await_child - 1].waiter = index + 1;
            else if (local.await_fan && fans[local.await_fan - 1].status == FORCING)
                fans[local.await_fan - 1].waiter = index + 1;
            else schedule(index, worker);
        } else if (index >= active) {
            job->state_of_job = FINISHED;
            wake(&job->waiter);
        } else {
            job->state_of_job = IDLE;
            if (!--remaining) pthread_cond_broadcast(&ready);
        }
    }
}

static void *shared_worker(void *arg) {
    pthread_mutex_lock(&lock);
    work_loop((lane *)arg - lanes);
    pthread_mutex_unlock(&lock);
    return NULL;
}

static int linear_image(void) {
    for (u64 key = 0; key < definitions; key++) {
        port *def = defs[key];
        for (u64 index = 2; index < 3 + 2 * (def[0] + def[1]); index++) {
            port value = def[index];
            if (TAG(value) != OPR) continue;
            u64 code = (KIND(value) >> 4) & 0x7ff;
            if (code > MUL && code != EQ && code != LT && code != SWI) return 0;
        }
    }
    return 1;
}

static int pipeline_enabled(void) {
    const char *policy = getenv("PINE_ASYNC");
    async_fans = !policy || strcmp(policy, "0");
    const char *linear = getenv("PINE_LINEAR");
    return async_fans && (!linear || strcmp(linear, "0")) && !impure[0] && linear_image();
}

enum { RETRY_SITES = 256 };
static struct site_retry { u64 site, until; } failed_offers[RETRY_SITES];

static void shared_start(void) {
    memset(failed_offers, 0, sizeof failed_offers);
    if (!choosing_pool) linear_enabled = pipeline_enabled();
    choosing_pool = 0;
    shared_mode = 1;
    heap = current;
#ifdef PINE_NATIVE_REDUCTIONS
    native_chunks = native_help = native_calls = 0;
#endif
    rounds = fan_rounds = 0;
    claims = waits = scalars = structures = 0;
    constructors = fields = deliveries = 0;
    promotions = suspensions = steals = resumes = 0;
    modal_distributions = 0;
    pipelines = transfers = pipe_collections = pipe_fallbacks = 0;
    pipe_width = pipe_work = 0;
    const char *gc = getenv("PINE_LOCAL_GC");
    local_gc = pine_cap / 2 <= REGION_MARK && (!gc || strcmp(gc, "0"));
    region_collections = region_reclaimed = region_traced = 0;
    packed_free = refills = batched = parallel_sweeps = 0;
    widest = active = 0;
    capacity = async_fans ? workers * 2 : workers;
    if (capacity > MAX_WORKERS) capacity = MAX_WORKERS;
    memset(runnable, 0, sizeof runnable);
    memset(lanes, 0, sizeof lanes);
    for (unsigned index = 0; index < capacity; index++) {
        lane *job = &lanes[index];
        struct reducer *state = &job->state;
        state->mem = heap->mem;
        state->links = heap->links;
        state->identity = heap->identity;
        state->waiting = malloc(pine_cap / 2 * sizeof(port));
        state->loc = malloc(max_nodes * sizeof(u64));
        state->expansions = calloc(definitions, sizeof(u64));
        if (!state->waiting || (max_nodes && !state->loc) || !state->expansions) die("lane allocation failed");
        state->lane = 1;
        state->labels = (u64)(index + 1) << 56;
        if (index && index < workers && pthread_create(&job->thread, NULL, shared_worker, job)) die("cannot start shared worker");
    }
}

static void shared_stop(void) {
    pthread_mutex_lock(&lock);
    stopping = 1;
    pthread_cond_broadcast(&ready);
    pthread_mutex_unlock(&lock);
    for (unsigned index = 1; index < workers; index++) pthread_join(lanes[index].thread, NULL);
    for (unsigned index = 0; index < capacity; index++) {
        struct reducer *state = &lanes[index].state;
        if (profiling) {
            local.direct_calls += state->direct_calls;
            local.packed_calls += state->packed_calls;
            local.skipped_binders += state->skipped_binders;
            local.tail_reuses += state->tail_reuses;
            for (u64 key = 0; key < definitions; key++) local.expansions[key] += state->expansions[key];
            for (unsigned site = 0; site < 4096; site++) {
                local.instances[site] += state->instances[site];
                for (unsigned kind = 0; kind < 3; kind++) local.crossings[site][kind] += state->crossings[site][kind];
            }
        }
        free(state->waiting);
        free(state->loc);
        free(state->expansions);
    }
    if (profiling) fprintf(stderr, "workers=%u tasks=%llu total_slots=%llu rounds=%llu fan_rounds=%llu widest=%u claims=%llu waits=%llu scalars=%llu structures=%llu constructors=%llu fields=%llu deliveries=%llu promotions=%llu suspensions=%llu resumes=%llu steals=%llu refills=%llu batched=%llu parallel_sweeps=%llu serial_slices=%llu scheduler=2\n",
        workers, (unsigned long long)pine_tasks, (unsigned long long)local.top,
        (unsigned long long)rounds, (unsigned long long)fan_rounds, widest,
        (unsigned long long)claims, (unsigned long long)waits,
        (unsigned long long)scalars, (unsigned long long)structures,
        (unsigned long long)constructors, (unsigned long long)fields, (unsigned long long)deliveries,
        (unsigned long long)promotions, (unsigned long long)suspensions,
        (unsigned long long)resumes, (unsigned long long)steals,
        (unsigned long long)refills, (unsigned long long)batched, (unsigned long long)parallel_sweeps,
        (unsigned long long)serial_slices);
#ifdef PINE_NATIVE_REDUCTIONS
    if (profiling && modal_admission)
        fprintf(stderr, "modal_distributions=%llu\n", (unsigned long long)modal_distributions);
    if (profiling && native_chunks) fprintf(stderr, "native_calls=%llu native_chunks=%llu native_help=%llu\n",
        (unsigned long long)native_calls, (unsigned long long)native_chunks, (unsigned long long)native_help);
#endif
    if (profiling && pipelines) fprintf(stderr, "pipelines=%llu transfers=%llu pipe_collections=%llu pipe_fallbacks=%llu stages=%u sample_work=%llu region_collections=%llu region_reclaimed=%llu region_traced=%llu\n",
        (unsigned long long)pipelines, (unsigned long long)transfers,
        (unsigned long long)pipe_collections, (unsigned long long)pipe_fallbacks,
        pipe_width, (unsigned long long)pipe_work, (unsigned long long)region_collections,
        (unsigned long long)region_reclaimed, (unsigned long long)region_traced);
}

static int pure_producer(pair fan) {
    if (TAG(fan.b) == NUM || TAG(fan.b) == BUF) return 1;
    if (TAG(fan.b) == REF) return !impure[fan.b >> 4];
    cut producer;
    return isolate(&producer, fan.b, fan.a);
}

static int region_edge(cut *part, port edge, port boundary) {
    if (TAG(edge) == VAR && RAW(local.links[edge >> 17].a) == DUP) {
        u64 node = edge >> 17;
        if (!frozen(node)) {
            if (barrier_count == CUT_LIMIT) return 0;
            if (impure[0] && !pure_producer(local.links[node]) && !modal_ready(local.links[node].b)) return 0;
            barriers[barrier_count++] = node;
        }
        return 1;
    }
    if (RAW(edge) == DUP) return 0;
    return include_peer(part, edge, boundary);
}

static int region(port start, port boundary) {
    cut part = {0};
    if (!region_edge(&part, start, boundary)) return 0;
    for (u64 index = 0; index < part.count; index++) {
        u64 node = part.source[index];
        if (!region_edge(&part, local.links[node].b, boundary) ||
            !region_edge(&part, local.mem[2 * node], boundary) ||
            !region_edge(&part, local.mem[2 * node + 1], boundary)) return 0;
    }
    return part.first_ref != 0;
}

static u64 detach_left(port agent) {
    u64 node = agent >> 17;
    port left = local.links[node].b;
    u64 root = mk();
    local.mem[root + 1] = ERA;
    local.links[root / 2] = (pair){0, 0};
    local.links[node].b = ERA;
    wire(root << 16, left);
    return root;
}

static int linear_region(port outer, port inner, unsigned char *seen, u64 *stack) {
    u64 count = 0;
    port start = local.links[outer >> 17].b;
    if (TAG(start) != VAR || seen[start >> 17]) return 0;
    stack[count++] = start >> 17;
    seen[start >> 17] = 1;
    while (count) {
        u64 node = stack[--count];
        pair link = local.links[node];
        if (!link.a) return 0;
        port ref = packed_ref(link);
        if (ref && impure[ref >> 4]) return 0;
        port edges[] = {link.b, local.mem[2 * node], local.mem[2 * node + 1]};
        for (unsigned pin = link.a == inner; pin < 3; pin++) {
            port edge = edges[pin];
            if (edge == outer) continue;
            if (TAG(edge) == TOK || (TAG(edge) == REF && impure[edge >> 4])) return 0;
            if (TAG(edge) != VAR && TAG(edge) < CON) continue;
            u64 next = edge >> 17;
            if (!next) return 0;
            if (!seen[next]) {
                seen[next] = 1;
                stack[count++] = next;
            }
        }
    }
    return !inner || seen[inner >> 17];
}

static void release_credit(struct reducer *state) {
    local.interactions += state->interactions;
    if (state->fl) {
        local.mem[state->tail] = local.fl;
        local.fl = state->fl;
    }
    local.allocated -= state->credit;
    state->fl = state->credit = 0;
}

static void pipeline_sweep(const unsigned char *seen) {
    parallel_sweeps++;
    pthread_mutex_lock(&lock);
    sweep_marks = seen;
    remaining = active;
    for (unsigned index = 0; index < active; index++) schedule(index, index);
    work_loop(0);
    current = heap;
    sweep_marks = NULL;
    pthread_mutex_unlock(&lock);
    packed_free = 0;
    for (unsigned index = 0; index < active; index++) {
        struct reducer *state = &lanes[index].state;
        packed_free += state->credit;
        state->interactions = 0;
        release_credit(state);
    }
}

static void begin_regions(unsigned width) {
    positions = calloc(pine_cap / 2, sizeof *positions);
    if (!positions) die("region index allocation failed");
    for (unsigned index = 0; index < width; index++) {
        struct region *area = &regions[index];
        *area = (struct region){.root = lanes[index].root,
            .input = index + 1 < width ? channels[index + 1].input : 0};
        region_roots(area, ADOPT);
        struct reducer *state = &lanes[index].state;
        for (u64 pos = 0; pos < state->depth; pos++) region_walk(area, state->waiting[pos], ADOPT);
        area->limit = area->count + REGION_MIN;
        lanes[index].state.region = area;
    }
}

static void end_regions(unsigned width) {
    for (unsigned index = 0; index < width; index++) {
        struct region *area = &regions[index];
        region_collections += area->collections;
        region_reclaimed += area->reclaimed;
        region_traced += area->traced;
        free(area->nodes);
        free(area->stack);
        lanes[index].state.region = NULL;
    }
    free(positions);
    positions = NULL;
}

static int pipeline(u64 root, u64 work) {
    u64 prefix = 0;
    while (prefix < local.depth && RAW(local.waiting[prefix]) == OPR) prefix++;
    port *chain = local.waiting + prefix;
    u64 length = 0;
    int tagged = prefix < local.depth && RAW(chain[0]) == CASE;
    u64 kind = tagged ? (CASE | 2 << 4) : APP;
    while (prefix + length < local.depth && KIND(chain[length]) == kind) length++;
    unsigned width = workers;
    u64 stage_work = tagged ? 3584 : 4096;
    if (width > 1 + work / stage_work) width = 1 + work / stage_work;
    u64 span = tagged ? 128 : 256;
    if (width > length / span) width = length / span;
    if (width < 2 || local.allocated + width * (max_nodes + 262) >= pine_cap / 2) return 0;
    u64 stride = (length / width) & ~1ull;
    unsigned char *seen = calloc(local.top / 2, 1);
    u64 *stack = malloc(local.top / 2 * sizeof *stack);
    if (!seen || !stack) die("pipeline walk allocation failed");
    int valid = 1;
    for (unsigned index = 1; valid && index < width; index++) {
        port outer = chain[index * stride + 1];
        port inner = index + 1 < width ? chain[(index + 1) * stride + 1] : 0;
        valid = linear_region(outer, inner, seen, stack);
    }
    free(stack);
    free(seen);
    if (!valid) return 0;
    if (choosing_pool) {
        if (local.sample_slot || local.stream_width) return 0;
        shared_start();
    }
    lanes[0].root = root;
    for (unsigned index = 1; index < width; index++) {
        port agent = chain[index * stride + 1];
        channel *edge = &channels[index];
        *edge = (channel){.input = mk(), .output = detach_left(agent)};
        local.links[edge->input / 2] = (pair){0, 0};
        local.mem[edge->input + 1] = ERA;
        wire(agent, edge->input << 16);
        lanes[index].root = edge->output;
    }
    local.depth = 0;
    pipelines++;
    pipe_width = width;
    pipe_work = work;
    pine_tasks += width - 1;
    if (width > widest) widest = width;
    barrier_count = 0;
    piping = 1;
    pipe_done = 0;
    active = width;
    for (unsigned index = 0; index < width; index++) lanes[index].state.depth = 0;
    u64 normal_threshold = local.threshold;
    for (;;) {
        if (local_gc) begin_regions(width);
        u64 target = local.allocated + 262144;
        if (target > local.threshold && target + width * (max_nodes + 262) < pine_cap / 2)
            local.threshold = target;
        atomic_store_explicit(&collect_requested, 0, memory_order_relaxed);
        pthread_mutex_lock(&lock);
        remaining = 0;
        for (unsigned index = 0; index < width; index++) {
            lanes[index].state.interactions = 0;
            if (index && channels[index].sent) continue;
            remaining++;
            schedule(index, index);
        }
        work_loop(0);
        current = heap;
        packed_free = 0;
        pthread_mutex_unlock(&lock);
        if (local_gc) end_regions(width);
        for (unsigned index = 0; index < width; index++) release_credit(&lanes[index].state);
        if (pipe_done) break;
        sweep(1);
        normal_threshold = local.threshold;
        pipe_collections++;
        if (local.allocated + width * (max_nodes + 262) >= pine_cap / 2) break;
    }
    local.threshold = normal_threshold;
    packed_free = 0;
    active = piping = 0;
    if (pipe_fallbacks) linear_enabled = 0;
    for (unsigned index = width - 1; index; index--) {
        channel *edge = &channels[index];
        port tail = local.mem[edge->output];
        while (edge->last > edge->first) {
            pair cell = edge->cells[--edge->last % WINDOW];
            if (cell.b) wire(cell.b << 16, tail);
            tail = cell.a;
        }
        if (!edge->closed) wire(local.mem[edge->input], tail);
        rm(edge->input);
        rm(edge->output);
    }
    return 1;
}

static u64 single_boundary(port start, port boundary) {
    int valid = region(start, boundary);
    u64 node = valid && barrier_count == 1 ? barriers[0] : 0;
    barrier_count = 0;
    return node;
}

static void try_shared_fan(port agent) {
    if (!async_fans || impure[0] || local.allocated + workers * (max_nodes + 261) >= pine_cap / 2) return;
    u64 slot = agent >> 16;
    barrier_count = 0;
    u64 node = single_boundary(local.links[slot / 2].b, agent);
    if (!node || single_boundary(local.mem[slot], slot << 16) != node) return;
    pair fan = local.links[node];
    cut producer;
    if (!isolate(&producer, fan.b, fan.a) || !producer.first_ref) return;
    shared_start();
    shared_offer(agent);
}

static void shared_offer(port agent) {
#ifdef PINE_TRANSITIONS
    if (modal_gated && modal_state.depth) return;
#endif
    u64 slot = agent >> 16, code = KIND(agent) >> 4;
    if (code >= SWI || TAG(local.mem[slot]) != VAR || local.epoch < local.retry_epoch[code]) return;
    if (local.allocated + workers * (max_nodes + 261) >= pine_cap / 2) return;
    u64 site = local.identity[slot / 2];
    struct site_retry *retry = &failed_offers[(site >> 3) % RETRY_SITES];
    if (shared_mode && site && retry->site == site && local.epoch < retry->until) return;
    barrier_count = 0;
    if (!region(local.links[slot / 2].b, agent) || !region(local.mem[slot], slot << 16)) {
        if (shared_mode && site) *retry = (struct site_retry){site, local.epoch + RETRY_EXPANSIONS};
        barrier_count = 0;
        return;
    }
    if (choosing_pool) shared_start();
    u64 roots[MAX_WORKERS] = {detach_left(agent), slot};
    detached[0] = (pair){agent, roots[0]};
    unsigned width = 2;
    for (unsigned index = 0; index < width && width < workers;) {
        port edge = local.mem[roots[index]];
        if (TAG(edge) != VAR || !(edge >> 16 & 1)) { index++; continue; }
        pair link = local.links[edge >> 17];
        u64 child = link.a >> 16;
        if (RAW(link.a) != OPR || KIND(link.a) >> 4 >= SWI ||
            !region(link.b, link.a) || !region(local.mem[child], child << 16)) {
            index++;
            continue;
        }
        roots[index] = detach_left(link.a);
        detached[width - 1] = (pair){link.a, roots[index]};
        roots[width++] = child;
    }
    if (width > widest) widest = width;
    pine_tasks += width - 1;
    for (unsigned index = 0; index < width; index++) {
        lanes[index].root = roots[index];
        lanes[index].parked = 0;
        lanes[index].state.depth = 0;
    }
    u64 started = rounds;
    for (;;) {
        prepare_fans();
        atomic_store_explicit(&collect_requested, 0, memory_order_relaxed);
        pthread_mutex_lock(&lock);
        active = occupied = width;
        for (unsigned index = 0; index < capacity; index++) lanes[index].state.interactions = 0;
        remaining = active;
        for (unsigned index = 0; index < active; index++) {
            lanes[index].draining = 0;
            lanes[index].state.round_full = 0;
            schedule(index, index);
        }
        work_loop(0);
        current = heap;
        pthread_mutex_unlock(&lock);
        rounds++;
        fan_rounds += barrier_count != 0;
        unsigned unfinished = 0, substantial = 0;
        for (unsigned index = 0; index < capacity; index++) {
            struct reducer *state = &lanes[index].state;
            release_credit(state);
            if (state->interactions >= 2048) substantial++;
            if (index < active && state->round_full) unfinished++;
            else lanes[index].parked = 1;
        }
        if (rounds == started + 1 && substantial < 2)
            local.retry_epoch[code] = local.epoch + RETRY_EXPANSIONS;
        if (finish_fans()) break;
        if (async_fans) {
            if (!atomic_load_explicit(&collect_requested, memory_order_relaxed)) break;
            for (unsigned index = 0; index < width; index++) {
                lanes[index].parked = 0;
                lanes[index].state.depth = 0;
            }
            sweep(1);
        } else {
            if (unfinished < 2) break;
            if (local.allocated >= local.threshold) sweep(1);
        }
        if (local.allocated + width * (max_nodes + 260) >= pine_cap / 2) break;
    }
    pthread_mutex_lock(&lock);
    active = 0;
    barrier_count = 0;
    pthread_mutex_unlock(&lock);
    for (unsigned index = width - 1; index > 0; index--) {
        pair entry = detached[index - 1];
        wire(entry.a, local.mem[entry.b]);
        rm(entry.b);
    }
}