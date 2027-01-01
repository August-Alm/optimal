typedef struct task {
    port root, result, traversal;
    port published;
    int remote, parked, child;
    u64 slot, count, fan[CUT_LIMIT];
    pair principal[CUT_LIMIT], aux[CUT_LIMIT];
    unsigned workers;
    int done;
    struct task *next, *waiter;
    struct reducer *state;
    u64 slots, calls_before;
} task;

typedef struct {
    pthread_t thread;
    task *queue;
} worker;

static worker pool[MAX_WORKERS];
static u64 suspensions, futures, serial_slices;
static u64 subtrees, subtree_calls, subtree_splits;
static unsigned busy_workers, peak_workers;
static task tasks[MAX_WORKERS], *available;
static unsigned workers;
u64 pine_tasks;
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

static int receive(unsigned *position, int release) {
    pthread_mutex_lock(&lock);
    task *work = local.outstanding[*position];
    if (!work->done && local.worker_id) {
        local.blocked = work;
        pthread_mutex_unlock(&lock);
        return 0;
    }
    while (!work->done) {
        if (!release) {
            for (unsigned index = *position + 1; index < local.pending; index++) {
                if (!local.outstanding[index]->done) continue;
                *position = index;
                work = local.outstanding[index];
                break;
            }
        }
        if (!work->done) pthread_cond_wait(&completed, &lock);
    }
    local.mem[work->slot] = work->result;
    drop(work->published);
    work->published = 0;
    if (release) {
        work->next = available;
        available = work;
    }
    pthread_mutex_unlock(&lock);
    return 1;
}

static task *reserve_task(void) {
    task *work;
    if (local.stream_width && local.pending == local.stream_base + local.stream_width) {
        unsigned pos = local.stream_base;
        if (!receive(&pos, 0)) return NULL;
        work = local.outstanding[pos];
        local.pending--;
        memmove(local.outstanding + pos, local.outstanding + pos + 1,
            (local.pending - pos) * sizeof work);
        if (local.nested_stream) local.stream_width += work->workers - 1;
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
static int quadratic;

static void reset_offers(void) {
    local.nested_epoch = local.nested_stream = local.split_branch = 0;
    local.first = local.last = local.bypasses = 0;
    memset(local.attempts, 0, sizeof local.attempts);
    memset(local.retry_epoch, 0, sizeof local.retry_epoch);
}

static void swap_operands(port agent, port left) {
    u64 slot = agent >> 16;
    port right = local.mem[slot];
    wire(slot << 16, left);
    wire(agent ^ (FLIP << 4), right);
}

static void enqueue(task *work) {
    work->next = pool[local.worker_id].queue;
    pool[local.worker_id].queue = work;
    pthread_cond_signal(&ready);
}

static void private_start(void);

static int can_split_branch(void) {
    return local.budget >= 8 && local.stream_width == local.budget - 1 &&
           local.pending + 1 < local.stream_width;
}

static void dispatch(task *work, cut *part, u64 slot, port traversal) {
    if (choosing_pool) private_start();
    work->child = local.split_branch != 0;
    work->traversal = work->child ? local.split_branch : traversal;
    work->remote = part->reached;
    work->done = 0;
    work->workers = local.stream_width ? 1 : local.budget / 2;
    if (traversal && can_split_branch()) {
        local.stream_width--;
        work->workers++;
    }
    if (!local.stream_width) local.budget -= work->workers;
    work->slot = slot;
    work->count = part->count;
    part->copy_left = 1u << 20;
    work->root = pack_peer(part, local.mem[slot], slot);
    for (u64 index = 0; index < part->count; index++) {
        u64 node = part->source[index];
        work->principal[index] = (pair){pack_peer(part, local.links[node].a, slot),
                                        pack_peer(part, local.links[node].b, slot)};
        work->aux[index] = (pair){pack_peer(part, local.mem[2 * node], slot),
                                  pack_peer(part, local.mem[2 * node + 1], slot)};
        work->fan[index] = TAG(local.links[node].a) == DUP ? local.identity[node] : 0;
        rm(2 * node);
    }
    local.mem[slot] = ERA;
    local.outstanding[local.pending++] = work;
    pthread_mutex_lock(&lock);
    pine_tasks++;
    futures += work->remote;
    enqueue(work);
    pthread_mutex_unlock(&lock);
}

static int has_pending_input(const cut *part) {
    for (unsigned job = 0; job < local.pending; job++)
        for (u64 index = 0; index < part->count; index++)
            if (part->source[index] == local.outstanding[job]->slot / 2) return 1;
    return 0;
}

enum { STRICT_PAIR = FRESULT + 1, PUBLISH, STRICT_HINT = ERA | 16, UNARY_HINT = ERA | 32 };

static port demand_hint(port ref) {
    port *def = defs[ref >> 4];
    return TAG(def[2]) == CON ? def[3 + (def[2] >> 16)] : ERA;
}

static void publish(port handle, port value) {
    task *work = &tasks[handle >> 4];
    if (TAG(value) == BUF) retain(BUFP(value));
    pthread_mutex_lock(&lock);
    work->published = value;
    if (work->parked) {
        work->parked = 0;
        enqueue(work);
    }
    pthread_mutex_unlock(&lock);
}

static int resolve_future(port demand, port handle) {
    task *work = &tasks[handle >> 4];
    pthread_mutex_lock(&lock);
    port value = work->published;
    if (!value) local.blocked = work;
    else if (TAG(value) == BUF) retain(BUFP(value));
    pthread_mutex_unlock(&lock);
    if (value) wire(demand, value);
    return value != 0;
}

static int share_operand(port agent) {
    if (quadratic || local.stream_width || local.sample_slot) return 0;
    u64 slot = agent >> 16;
    port path[32] = { local.links[slot / 2].b };
    unsigned count = 1;
    for (unsigned index = 0; index < count; index++) {
        port edge = path[index];
        if (TAG(edge) != VAR || !(edge >> 17)) continue;
        pair link = local.links[edge >> 17];
        if (TAG(link.a) == OPR && ((KIND(link.a) >> 4) & 0x7ff) < SWI &&
            (edge >> 16 & 1) && count + 2 <= 32) {
            path[count++] = link.b;
            path[count++] = local.mem[link.a >> 16];
        }
        if (packed_ref(link) && RAW(link.b) == REF && (edge >> 16 & 1) &&
            demand_hint(link.b) == UNARY_HINT && count < 32)
            path[count++] = local.mem[link.a >> 16];
        if (TAG(link.a) == CON && (edge >> 16 & 1) && TAG(link.b) == VAR &&
            (link.b >> 16 & 1) && count < 32) {
            pair wrapper = local.links[link.b >> 17];
            if (TAG(wrapper.a) == CON && TAG(wrapper.b) == REF &&
                local.mem[wrapper.a >> 16] == ERA && demand_hint(wrapper.b) == UNARY_HINT)
                path[count++] = local.mem[link.a >> 16];
        }
        if (TAG(link.a) != DUP || TAG(link.b) != VAR) continue;
        u64 output = edge >> 16, other = output ^ 1;
        cut part;
        if (!isolate_until(&part, local.mem[slot], slot << 16, other << 16) ||
            !part.reached || !part.first_ref || has_pending_input(&part)) continue;
        task *work = reserve_task();
        port handle = ((port)(work - tasks) << 4) | FUTURE;
        port consumer = local.mem[output];
        wire(handle, local.mem[other]);
        u64 base = output & ~1ull;
        local.mem[base] = handle;
        wire((base + 1) << 16, consumer);
        wire((base << 16) | (PUBLISH << 4) | OPR, link.b);
        dispatch(work, &part, slot, 0);
        return 1;
    }
    return 0;
}

static int strict_call(port agent, port ref, int parallel, int packed) {
    port *entry = entries[ref >> 4];
    if (!entry || RAW(agent) != APP || (!packed && local.depth < entry[0] - 1) || entry[0] > 17) return 0;
    port hint = demand_hint(ref);
    unsigned mask = hint == STRICT_HINT ? 3 : hint == UNARY_HINT ? 1 :
                    (hint & 255) == (ERA | 64) ? (hint >> 8) & 65535 : 0;
    int reduction = 0;
#ifdef PINE_NATIVE_REDUCTIONS
    const struct reduction *plan = &reductions[ref >> 4];
    if (plan->mapper) {
        reduction = 1;
        mask = entry[0] == 4 ? 6 : 3;
        if (entry[0] == 4) {
            port counter = local.waiting[local.depth - 2];
            if (RAW(counter) == APP && RAW(local.mem[counter >> 16]) == NUM &&
                INT(local.mem[counter >> 16]) > INT(plan->limit)) mask |= 1;
        }
    }
#endif
    if (!(mask & (mask - 1))) return 0;
    if ((local.stream_width || local.sample_slot) && !loops[ref >> 4] && !reduction) return 0;
    u64 wrapper = agent >> 16;
    call_view call;
    if (packed) call = inspect_app(local.links[wrapper / 2]);
    else if (local.mem[wrapper] != ERA) return 0;
    u64 slot = wrapper, left = 0, right = 0;
    unsigned first = 0, second = 0;
    for (unsigned pos = 1; pos < entry[0]; pos++, mask >>= 1) {
        if (packed) slot = call.slots[pos - 1];
        else {
            port outer = local.waiting[local.depth - pos];
            if (RAW(outer) != APP || local.mem[slot + 1] != outer) return 0;
            slot = outer >> 16;
        }
        if (!(mask & 1) || RAW(local.mem[slot]) != VAR) continue;
        if (!first) first = pos, left = slot;
        else if (!second) second = pos, right = slot;
    }
    if (!first) return 0;
    unsigned job = 0;
    cut part;
    if (second && parallel == 1 && !shared_mode && local.budget > 1 && !local.stream_width &&
        !local.sample_slot && !local.split_branch && !quadratic) {
        if (isolate(&part, local.mem[left], left << 16) && part.first_ref && !has_pending_input(&part) &&
            isolate(&part, local.mem[right], right << 16) && part.first_ref && !has_pending_input(&part))
            job = second;
    }
    if (!job && entry[0] == 3 && local.budget > 1 && !reduction) return 0;
    if (packed) {
        wrapper = unpack_call(call) >> 16;
        left = local.waiting[local.depth - first] >> 16;
        if (job) right = local.waiting[local.depth - job] >> 16;
    }
    if (job) dispatch(reserve_task(), &part, right, 0);
    local.mem[wrapper] = ((ref >> 4) << 14) | (job << 9) | (first << 4) | NUM;
    wire(OPR | (STRICT_PAIR << 4) | (wrapper << 16), local.mem[left]);
    local.mem[left] = ERA;
    return 1;
}

static int split_scalar(port agent, port input, u64 output) {
    u64 slot = agent >> 16, source = input >> 16;
    port number = local.mem[slot];
    if (RAW(input) != SUP || RAW(number) != NUM || RAW(local.mem[slot + 1]) != DUP ||
        local.mem[slot + 1] >> 16 != output || local.identity[source / 2] != local.identity[output / 2]) return 0;
    port first = local.mem[source], second = local.mem[source + 1];
    if ((RAW(first) == VAR && first >> 17 == output / 2) ||
        (RAW(second) == VAR && second >> 17 == output / 2)) return 0;
    port before = local.mem[output], after = local.mem[output + 1];
    if (profiling) profile_fan(input, agent);
    local.mem[source] = local.mem[output] = number;
    wire((source + 1) << 16, before);
    wire((output + 1) << 16, after);
    wire((source << 16) | KIND(agent), first);
    wire((output << 16) | KIND(agent), second);
    rm(slot);
    local.interactions += 3;
    return 1;
}

static void expose_product(u64 input) {
    if (local.allocated + 2 * CUT_LIMIT + max_nodes + 4 >= pine_cap / 2) return;
    for (unsigned step = 0; step < CUT_LIMIT; step++) {
        port cursor = local.mem[input];
        if (RAW(cursor) != VAR || RAW(local.links[cursor >> 17].a) != SELECT) return;
        pair link = {0};
        for (unsigned depth = 0; depth < CUT_LIMIT && RAW(cursor) == VAR; depth++) {
            link = local.links[cursor >> 17];
            if (RAW(link.a) != SELECT && RAW(link.a) != DUP) return;
            cursor = link.b;
        }
        if (KIND(cursor) != PAIR) return;
        u64 source = cursor >> 16, dest = link.a >> 16;
        if (RAW(link.a) == SELECT) {
            unpack_fields(source, dest, 0);
        } else {
            u64 first = mk(), second = mk();
            for (unsigned side = 0; side < 2; side++) {
                u64 fan = mk();
                wire(relocate_agent(link.a, fan, 0), local.mem[source + side]);
                wire(fan << 16, (first + side) << 16);
                wire((fan + 1) << 16, (second + side) << 16);
            }
            wire(PAIR | first << 16, local.mem[dest]);
            wire(PAIR | second << 16, local.mem[dest + 1]);
            rm(source);
            rm(dest);
        }
        local.interactions++;
    }
}

static void separate_argument(port edge) {
    u64 chain[2 * CUT_LIMIT];
    unsigned count = 0;
    while (TAG(edge) == VAR && count < 2 * CUT_LIMIT) {
        u64 node = edge >> 17;
        if (!node) return;
        port agent = local.links[node].a;
        if (RAW(agent) != DUP) {
            if (!count || !(edge >> 16 & 1) || RAW(agent) != OPR || KIND(agent) >> 4 > MUL) return;
            if (split_scalar(agent, local.links[node].b, chain[count - 1])) {
                if (!--count) return;
                edge = local.links[chain[count - 1] / 2].b;
                continue;
            }
            cut producer = {.source = {node}, .count = 1};
            if (!separate(&producer)) return;
            edge = local.links[chain[count - 1] / 2].b;
            break;
        }
        chain[count++] = 2 * node;
        edge = local.links[node].b;
    }
    if (!count || TAG(edge) != NUM) return;
    local.interactions += count;
    while (count) {
        u64 slot = chain[--count];
        wire(edge, local.mem[slot]);
        wire(edge, local.mem[slot + 1]);
        rm(slot);
    }
}

static u64 branch_node(cut *copy) {
    u64 slot = mk();
    copy->source[copy->count++] = slot / 2;
    return slot;
}

enum { BRANCH_LIMIT = CUT_LIMIT / 4 };

static port projected_value(port value) {
    u64 path[2 * CUT_LIMIT];
    unsigned depth = 0;
    while (RAW(value) == VAR && RAW(local.links[value >> 17].a) == DUP) {
        if (depth == 2 * CUT_LIMIT) return 0;
        path[depth++] = value >> 16;
        value = local.links[value >> 17].b;
    }
    if (!depth || RAW(value) != VAR || !(value >> 16 & 1)) return value;
    pair producer = local.links[value >> 17];
    if (RAW(producer.a) != OPR || KIND(producer.a) >> 4 > MUL) return 0;
    port arg = producer.b, number = local.mem[producer.a >> 16];
    if (RAW(number) != NUM) return 0;
    while (depth && RAW(arg) == SUP) {
        u64 side = path[--depth];
        if (local.identity[arg >> 17] != local.identity[side >> 1]) return 0;
        arg = local.mem[(arg >> 16) + (side & 1)];
    }
    return RAW(arg) == NUM ? op(KIND(producer.a) >> 4, arg, number) : 0;
}

static port copy_data(cut *copy, port value, unsigned *constructors, unsigned limit) {
    value = projected_value(value);
    if (RAW(value) == NUM || value == ERA) return value;
    if (RAW(value) == PAIR && copy->count < limit) {
        u64 source = value >> 16, slot = branch_node(copy);
        if (KIND(value) != PAIR && local.mem[source] != ERA) (*constructors)++;
        for (unsigned side = 0; side < 2; side++) {
            port field = copy_data(copy, local.mem[source + side], constructors, limit);
            if (!field) return 0;
            wire((slot + side) << 16, field);
        }
        return KIND(value) | slot << 16;
    }
    if (RAW(value) != LAM || copy->count + 2 > limit) return 0;
    u64 first = value >> 16;
    port inner = local.mem[first + 1];
    if (RAW(inner) != LAM) return 0;
    u64 second = inner >> 16;
    int selected = RAW(local.mem[first]) == ERA;
    if (RAW(local.mem[selected ? first : second]) != ERA) return 0;
    port body = local.mem[selected ? second : first];
    if (RAW(body) == APP) (*constructors)++;
    u64 outer = branch_node(copy), binder = branch_node(copy);
    wire((outer + 1) << 16, LAM | (binder << 16));
    local.mem[selected ? outer : binder] = ERA;
    port link = (selected ? binder : outer) << 16;
    while (RAW(body) == APP) {
        if (copy->count == limit) return 0;
        u64 arg = branch_node(copy);
        wire(link, APP | (arg << 16));
        port field = copy_data(copy, local.mem[body >> 16], constructors, limit);
        if (!field) return 0;
        wire(arg << 16, field);
        link = (arg + 1) << 16;
        body = local.mem[(body >> 16) + 1];
    }
    if (body != (second + 1) << 16) return 0;
    wire(link, (binder + 1) << 16);
    return LAM | (outer << 16);
}

static port branch_cut(cut *part, port right, u64 parent) {
    if (local.allocated + CUT_LIMIT + max_nodes >= pine_cap / 2) return 0;
    u64 input = (right >> 16) - 1;
    call_view call = inspect_app(local.links[input / 2]);
    for (unsigned pos = 1; pos < call.count; pos++)
        separate_argument(local.mem[call.slots[call.count - 1 - pos]]);
    port callee = call.callee;
    for (unsigned depth = 0; depth < 16 && RAW(callee) == VAR && (callee >> 16 & 1); depth++) {
        pair link = local.links[callee >> 17];
        if (RAW(link.a) != APP) return 0;
        call = inspect_app(link);
        for (unsigned pos = call.count; pos; pos--)
            separate_argument(local.mem[call.slots[pos - 1]]);
        callee = call.callee;
    }
    if (RAW(callee) != REF || impure[callee >> 4]) return 0;
    expose_product(input);
    port old = local.mem[input];
    cut copy = {0};
    unsigned constructors = 0;
    port data = copy_data(&copy, old, &constructors, can_split_branch() ? CUT_LIMIT : BRANCH_LIMIT);
    if (data && constructors > 1) {
        wire(input << 16, data);
        if (isolate(part, local.mem[parent], parent << 16) && part->first_ref && !has_pending_input(part)) {
            wire(ERA, old);
            return callee;
        }
        wire(input << 16, old);
    }
    while (copy.count) rm(2 * copy.source[--copy.count]);
    return 0;
}

static int stream_nested(port agent, u64 parent) {
    u64 slot = agent >> 16;
    port left = local.links[slot / 2].b, right = local.mem[slot];
    if (TAG(left) != VAR || !(left >> 16 & 1) || RAW(local.links[left >> 17].a) != APP ||
        TAG(right) != VAR || !(right >> 16 & 1) || RAW(local.links[right >> 17].a) != APP) return 0;
    if (local.nested_epoch != UINT64_MAX) {
        u64 previous = local.nested_epoch;
        local.nested_epoch = local.epoch;
        if (!previous || local.epoch - previous < SAMPLE_EXPANSIONS) return 0;
        local.nested_epoch = UINT64_MAX;
    }
    port edge = left;
    for (unsigned depth = 0; depth < 16 && TAG(edge) == VAR && (edge >> 16 & 1); depth++) {
        pair link = local.links[edge >> 17];
        if (RAW(link.a) != APP) break;
        call_view call = inspect_app(link);
        for (unsigned pos = call.count; pos; pos--) {
            u64 input = call.slots[pos - 1];
            expose_product(input);
            separate_argument(local.mem[input]);
        }
        edge = call.callee;
    }
    cut head;
    if (!isolate(&head, left, agent) || !head.first_ref || has_pending_input(&head)) return 0;
    if (!local.stream_width) {
        local.stream_base = local.pending;
        local.stream_width = local.budget - 1;
        local.stream_code = KIND(agent);
        local.nested_stream = 1;
    }
    task *work = reserve_task();
    if (!work) return 1;
    cut branch;
    port traversal = branch_cut(&branch, right, parent);
    if (traversal) {
        dispatch(work, &branch, parent, traversal);
    } else {
        swap_operands(agent, left);
        dispatch(work, &head, slot, 0);
    }
    return 1;
}

static int buffered_recursion(port edge) {
    int buffered = 0;
    for (unsigned depth = 0; depth < 17 && RAW(edge) == VAR && (edge >> 16 & 1); depth++) {
        pair link = local.links[edge >> 17];
        if (RAW(link.a) != APP) return 0;
        call_view call = inspect_app(link);
        for (unsigned pos = 0; pos < call.count; pos++)
            if (RAW(local.mem[call.slots[pos]]) == BUF) buffered = 1;
        edge = call.callee;
    }
    if (!buffered || RAW(edge) != REF || impure[edge >> 4]) return 0;
    port *def = defs[edge >> 4];
    for (u64 index = 2; index < 3 + 2 * (def[0] + def[1]); index++)
        if (def[index] == edge) return 1;
    return 0;
}

static void offer(port agent) {
    u64 slot = agent >> 16, code = KIND(agent) >> 4;
    if (code >= SWI || TAG(local.mem[slot]) != VAR) return;
    if (local.split_branch) {
        port right = local.mem[slot];
        if (!(right >> 16 & 1) || KIND(local.links[right >> 17].a) != KIND(agent)) return;
        port callee = local.mem[(right >> 16) - 1];
        for (unsigned depth = 0; depth < 16 && RAW(callee) == VAR && (callee >> 16 & 1); depth++) {
            pair link = local.links[callee >> 17];
            if (RAW(link.a) != APP) return;
            callee = inspect_app(link).callee;
        }
        if (callee != local.split_branch) return;
    }
    if (quadratic) {
        while (local.last > local.first && local.deferred[local.last - 1] >= local.depth) local.last--;
        if (local.last == local.first) local.last = local.first = 0;
        if (local.last == local.capacity) {
            local.capacity = local.capacity ? 2 * local.capacity : 64;
            local.deferred = realloc(local.deferred, local.capacity * sizeof *local.deferred);
            if (!local.deferred) die("deferred operand allocation failed");
        }
        local.deferred[local.last++] = local.depth;
        u64 count = local.last - local.first;
        if (local.bypasses < count * count) return;
        local.bypasses = 0;
        u64 depth = local.deferred[local.first++];
        if (depth != local.depth) agent = local.waiting[depth];
        slot = agent >> 16;
        code = KIND(agent) >> 4;
        if (TAG(agent) != OPR || code >= SWI || TAG(local.mem[slot]) != VAR) return;
    }
    if ((local.stream_width || local.sample_slot) && local.stream_code != KIND(agent)) return;
    if (local.sample_slot && (local.stream_right || slot == local.sample_slot ||
                              local.epoch - local.sample_epoch >= SAMPLE_EXPANSIONS)) return;
    if (local.epoch < local.retry_epoch[code]) return;
    if (choosing_pool && async_fans && impure[0] && !local.sample_slot && !local.stream_width &&
        !buffered_recursion(local.mem[slot])) {
        shared_offer(agent);
        if (shared_mode) return;
    }
    if (!quadratic && local.budget >= 3 && !local.sample_slot &&
        ((!local.stream_width && !local.pending) || local.nested_stream)) {
        port right = local.mem[slot];
        port nested = local.links[right >> 17].a;
        if ((right >> 16 & 1) && KIND(nested) == KIND(agent) && stream_nested(nested, slot)) {
            local.attempts[code] = local.retry_epoch[code] = 0;
            return;
        }
        if (local.nested_stream) return;
    }
    if (++local.attempts[code] >= OFFER_LIMIT)
        local.retry_epoch[code] = local.epoch + RETRY_EXPANSIONS;
    cut part;
    for (int pass = 0; pass < 16; pass++) {
        if (TAG(local.mem[slot]) != VAR) return;
        if (isolate(&part, local.mem[slot], slot << 16)) {
            if (!part.first_ref) return;
            port left = local.links[slot / 2].b;
            cut head;
            if (!local.split_branch && !quadratic && TAG(left) == VAR && isolate(&head, left, agent) &&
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
            if (has_pending_input(&part)) return;
            task *work = reserve_task();
            if (!work) return;
            local.attempts[code] = local.retry_epoch[code] = 0;
            if (local.stream_width && !local.stream_right) swap_operands(agent, left);
            dispatch(work, &part, slot, 0);
            return;
        }
        if (!separate(&part)) {
            if (local.split_branch) return;
            if (share_operand(agent)) local.attempts[code] = local.retry_epoch[code] = 0;
            else if (choosing_pool && !local.sample_slot && !local.stream_width) try_shared_fan(agent);
            return;
        }
    }
}

static int join_operand(u64 slot) {
    if (quadratic && local.last > local.first && local.deferred[local.last - 1] == local.depth) {
        local.last--;
        local.bypasses += local.last - local.first;
    }
    if (local.sample_slot == slot) {
        local.sample_slot = 0;
        u64 code = local.stream_code >> 4;
        if (local.epoch - local.sample_epoch >= SAMPLE_EXPANSIONS) {
            local.attempts[code] = local.retry_epoch[code] = 0;
            local.stream_base = local.pending;
            local.stream_width = local.budget - 1;
        } else local.retry_epoch[code] = local.epoch + RETRY_EXPANSIONS;
        return 1;
    }
    if (!local.pending) return 1;
    unsigned pos = local.pending - 1;
    if (local.nested_stream) {
        while (pos > local.stream_base && local.outstanding[pos]->slot != slot) pos--;
    }
    task *work = local.outstanding[pos];
    if (work->slot != slot) return 1;
    unsigned returned = work->workers;
    if (!receive(&pos, 1)) return 0;
    local.pending--;
    if (pos < local.pending) memmove(local.outstanding + pos, local.outstanding + pos + 1,
                                     (local.pending - pos) * sizeof work);
    if (local.nested_stream) {
        local.stream_width += returned - 1;
        if (!local.pending) local.nested_stream = local.stream_width = 0;
    } else if (local.stream_width && local.pending >= local.stream_base) {
        local.budget = 1;
        if (local.pending == local.stream_base) {
            local.budget += local.stream_width;
            local.stream_width = 0;
        }
    } else {
        local.stream_width = 0;
        local.budget += returned;
    }
    return 1;
}

static task *steal(unsigned id) {
    for (unsigned offset = 1; offset <= workers; offset++) {
        worker *victim = &pool[(id + offset) % workers];
        task *work = victim->queue;
        if (work) {
            victim->queue = work->next;
            return work;
        }
    }
    return NULL;
}

static void begin_task(task *work) {
    if (!local.mem) {
        prepare_demand(definitions);
        local.mem = calloc(pine_cap, sizeof *local.mem);
        local.loc = malloc(max_nodes * sizeof *local.loc);
        if (!local.mem || (max_nodes && !local.loc)) die("worker allocation failed");
    }
    local.budget = work->workers;
    local.remote = work->remote;
    local.stream_width = local.sample_slot = 0;
    reset_offers();
    local.split_branch = work->workers > 1 ? work->traversal : 0;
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
}

static void *worker_loop(void *context) {
    worker *self = context;
    unsigned id = self - pool;
    pthread_mutex_lock(&lock);
    while (!stopping) {
        task *work = steal(id);
        if (!work) {
            pthread_cond_wait(&ready, &lock);
            continue;
        }
        if (profiling && ++busy_workers > peak_workers) peak_workers = busy_workers;
        pthread_mutex_unlock(&lock);
        if (!work->state) work->state = calloc(1, sizeof *work->state);
        if (!work->state) die("reducer allocation failed");
        current = work->state;
        local.worker_id = id;
        if (!local.blocked) begin_task(work);
        u64 *calls = profiling && work->traversal ? &local.expansions[work->traversal >> 4] : NULL;
        if (calls && !local.blocked) work->calls_before = *calls;
        local.blocked = NULL;
        run(0);
        if (local.blocked) {
            pthread_mutex_lock(&lock);
            if (profiling) busy_workers--;
            suspensions++;
            if (local.blocked == work) {
                if (work->published) enqueue(work);
                else work->parked = 1;
            } else if (local.blocked->done) enqueue(work);
            else local.blocked->waiter = work;
            continue;
        }
        if (TAG(local.mem[0]) != NUM && TAG(local.mem[0]) != BUF) die("non-scalar worker result");
        work->result = local.mem[0];
        if (local.top > work->slots) work->slots = local.top;
        sweep(0);
        pthread_mutex_lock(&lock);
        if (profiling) busy_workers--;
        if (calls && *calls > work->calls_before) {
            if (work->child) subtree_splits++;
            else subtrees++;
            subtree_calls += *calls - work->calls_before - !work->child;
        }
        work->done = 1;
        if (work->waiter) {
            enqueue(work->waiter);
            work->waiter = NULL;
        } else pthread_cond_signal(&completed);
    }
    pthread_mutex_unlock(&lock);
    return NULL;
}

static void finish_task(struct reducer *state) {
    struct reducer *coordinator = current;
    current = state;
    coordinator->interactions += local.interactions;
    if (profiling && local.mem) {
        coordinator->direct_calls += local.direct_calls;
        coordinator->packed_calls += local.packed_calls;
        coordinator->skipped_binders += local.skipped_binders;
        coordinator->tail_reuses += local.tail_reuses;
        coordinator->collections += local.collections;
        coordinator->reclaimed += local.reclaimed;
        for (u64 key = 0; key < definitions; key++) coordinator->expansions[key] += local.expansions[key];
        for (unsigned site = 0; site < 4096; site++) {
            coordinator->instances[site] += local.instances[site];
            for (unsigned kind = 0; kind < 3; kind++)
                coordinator->crossings[site][kind] += local.crossings[site][kind];
        }
    }
    free(local.mem);
    free(local.loc);
    free(local.links);
    free(local.identity);
    free(local.waiting);
    free(local.deferred);
    free(local.expansions);
    free(state);
    current = coordinator;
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

static void start_workers(const char *modal) {
    linear_enabled = 0;
    const char *setting = getenv("PINE_WORKERS");
    char *end;
    long requested = setting ? strtol(setting, &end, 10) : 1;
    if ((setting && *end) || requested < 1 || requested > MAX_WORKERS)
        die("PINE_WORKERS must be between 1 and 32");
    workers = (unsigned)requested;
    const char *policy = getenv("PINE_QUADRATIC");
    quadratic = policy && !strcmp(policy, "1");
    const char *shared = getenv("PINE_SHARED");
    shared_mode = workers > 1 && shared && !strcmp(shared, "1");
    choosing_pool = workers > 1 && !shared && !quadratic;
    start_tracking(shared_mode || choosing_pool ? modal : NULL);
    local.budget = workers;
    reset_offers();
    local.stream_width = local.sample_slot = 0;
    serial_slices = futures = suspensions = pine_tasks = stopping = 0;
    busy_workers = peak_workers = 0;
    subtrees = subtree_calls = subtree_splits = 0;
    available = NULL;
    for (unsigned index = 1; index < workers; index++) {
        tasks[index].next = available;
        tasks[index].slots = 0;
        available = &tasks[index];
    }
    if (workers == 1) return;
    classify_definitions();
    if (shared_mode) { shared_start(); return; }
    if (choosing_pool) {
        linear_enabled = pipeline_enabled();
        return;
    }
    private_start();
}

static void private_start(void) {
    choosing_pool = linear_enabled = 0;
    modal_advance = 0;
#ifdef PINE_TRANSITIONS
    observed_heap = NULL;
#endif
    memset(pool, 0, sizeof pool);
    for (unsigned index = 1; index < workers; index++)
        if (pthread_create(&pool[index].thread, NULL, worker_loop, &pool[index]))
            die("cannot start worker");
}

static void stop_workers(void) {
    if (workers == 1) return;
    if (shared_mode) { shared_stop(); free(impure); shared_mode = 0; return; }
    pthread_mutex_lock(&lock);
    stopping = 1;
    pthread_cond_broadcast(&ready);
    pthread_mutex_unlock(&lock);
    u64 slots = local.top;
    if (!choosing_pool) for (unsigned index = 1; index < workers; index++)
        pthread_join(pool[index].thread, NULL);
    for (unsigned index = 1; index < workers; index++) {
        if (tasks[index].state) finish_task(tasks[index].state);
        tasks[index].state = NULL;
        slots += tasks[index].slots;
    }
    if (profiling) fprintf(stderr, "workers=%u tasks=%llu total_slots=%llu suspensions=%llu futures=%llu serial_slices=%llu peak_workers=%u subtrees=%llu subtree_calls=%llu subtree_splits=%llu scheduler=%d\n",
                           workers, (unsigned long long)pine_tasks, (unsigned long long)slots,
                           (unsigned long long)suspensions, (unsigned long long)futures,
                           (unsigned long long)serial_slices, peak_workers, (unsigned long long)subtrees,
                           (unsigned long long)subtree_calls, (unsigned long long)subtree_splits, !choosing_pool);
    free(impure);
}