enum { MODAL_CELLS = 1 << 20, MODAL_WATCHES = 1 << 14, MODAL_STRIDE = 48 };
typedef struct { port kind, fields[2]; } modal_cell;
typedef struct { u64 node, ticket; pair link; port left, right; } modal_producer;
typedef struct { u64 node, ticket; } modal_wait;
typedef struct {
    unsigned fuel;
    u64 blocker;
    port request;
#ifdef PINE_TRANSITIONS
    unsigned length, sides[2], tags[2];
    unsigned char route[512];
#endif
} modal_scan;
static struct {
    unsigned char *arena;
    u64 used, floor, generation, depth, advances, conversions, deferred, snapshots;
    modal_producer producers[MODAL_WATCHES];
    modal_wait waits[MODAL_WATCHES];
} modal_state;

_Static_assert(sizeof(buf) + sizeof(modal_cell) <= MODAL_STRIDE, "modal cell size");

static void modal_start(const char *mode) {
    modal_advance = mode && !strcmp(mode, "advance");
#ifdef PINE_TRANSITIONS
    modal_gated = mode && !strcmp(mode, "gated");
    if (modal_gated) modal_advance = 1;
#else
    if (mode && !strcmp(mode, "gated")) mode = "snapshot";
#endif
    if (!modal_advance && !(mode && !strcmp(mode, "snapshot"))) return;
    modal_state.arena = aligned_alloc(16, MODAL_CELLS * MODAL_STRIDE);
    if (!modal_state.arena) modal_advance = 0;
    else modal_admission = 1;
}

static void modal_reset(void) {
    if (!modal_state.arena) return;
    free(modal_state.arena);
    memset(&modal_state, 0, sizeof modal_state);
    modal_advance = 0;
}

static inline int modal_handle(port value) {
    return RAW(value) == BUF && modal_state.arena &&
        value - (uintptr_t)modal_state.arena < MODAL_CELLS * MODAL_STRIDE;
}

static port modal_open(port value, int shared) {
    modal_cell cell;
    memcpy(&cell, BUFP(value)->d, sizeof cell);
    u64 slot = allocate_node(shared);
    local.mem[slot] = cell.fields[0];
    local.mem[slot + 1] = cell.fields[1];
    return cell.kind | slot << 16;
}

static port modal_read(port value, modal_scan *scan, unsigned depth, int save) {
    port request = 0;
    while (RAW(value) == VAR) {
        u64 node = value >> 17;
        if (!node || !scan->fuel) return 0;
        scan->fuel--;
        pair link = local.links[node];
        if (link.a >> 17 != node) return 0;
        if (RAW(link.a) != DUP) {
            scan->blocker = node;
#ifdef PINE_TRANSITIONS
            scan->length = 512 - depth;
#endif
            scan->request = request ? request : link.a;
            return 0;
        }
        if (!request) request = link.a;
        value = link.b;
    }
    if (value == ERA || RAW(value) == NUM || modal_handle(value)) return value;
    if (!depth || !scan->fuel || RAW(value) != PAIR || !(value >> 17)) return 0;
    pair link = local.links[value >> 17];
    if (link.a != value || KIND(link.b) == PACKED_APP) return 0;
    scan->fuel--;
    modal_cell cell = {.kind = KIND(value)};
    for (unsigned side = 0; side < 2; side++) {
        cell.fields[side] = modal_read(local.mem[(value >> 16) + side], scan, depth - 1, save);
        if (!cell.fields[side]) {
#ifdef PINE_TRANSITIONS
            unsigned tag = KIND(value) >> 4;
            if (save && depth <= 512) scan->route[512 - depth] = tag <= 2 ? 2 * tag + side : 0;
            if (depth == 512 || depth == 511) {
                scan->sides[512 - depth] = side;
                scan->tags[512 - depth] = KIND(value) >> 4;
            }
#endif
            return 0;
        }
    }
    if (!save) return value;
    if (modal_state.used == MODAL_CELLS) return 0;
    buf *handle = (buf *)(modal_state.arena + MODAL_STRIDE * modal_state.used++);
    atomic_init(&handle->rc, UINT64_MAX);
    handle->len = 0;
    memcpy(handle->d, &cell, sizeof cell);
    return (port)handle | BUF;
}

static int modal_ready(port value) {
    modal_scan scan = {.fuel = 32768};
    return modal_state.arena && RAW(value) == PAIR && MODAL_CELLS - modal_state.used > 65537 &&
        modal_read(value, &scan, 512, 0) != 0;
}

static void modal_prepare(const u64 *nodes, u64 count) {
    if (modal_state.generation) {
        memset(modal_state.producers, 0, sizeof modal_state.producers);
        memset(modal_state.waits, 0, sizeof modal_state.waits);
        modal_state.generation = 0;
    }
    for (u64 index = 0; index < count; index++) {
        pair link = local.links[nodes[index]];
        if (RAW(link.b) != PAIR) continue;
        u64 mark = modal_state.used;
        modal_scan scan = {.fuel = 32768};
        port handle = modal_read(link.b, &scan, 512, 1);
        if (!handle) { modal_state.used = mark; continue; }
        wire(ERA, link.b);
        wire(link.a, handle);
        modal_state.snapshots++;
    }
    u64 floor = 8 * modal_state.used;
    if (floor > MODAL_CELLS) floor = MODAL_CELLS;
    modal_state.floor = floor < pine_cap / 4 ? floor : pine_cap / 4;
}

static void modal_forget(u64 node) {
    if (local.lane || local.worker_id) return;
    unsigned index = node % MODAL_WATCHES;
    if (modal_state.producers[index].node == node) modal_state.producers[index].node = 0;
    if (modal_state.waits[index].node == node) modal_state.waits[index].node = 0;
}

static int modal_unchanged(const modal_producer *entry, u64 node) {
    return node && entry->node == node && entry->link.a == local.links[node].a &&
        entry->link.b == local.links[node].b && entry->left == local.mem[2 * node] &&
        entry->right == local.mem[2 * node + 1];
}

static void modal_inherit(u64 ticket, u64 slot) {
    u64 node = slot / 2;
    modal_state.waits[node % MODAL_WATCHES] = (modal_wait){node, ticket};
}

#ifdef PINE_TRANSITIONS
static int request_route(port fan, port value, const modal_scan *scan) {
    unsigned fuel = 65536;
    port source = fan;
    if (!scan->length || scan->length > sizeof scan->route) return 0;
    for (unsigned index = 0; index < scan->length; index++) {
        unsigned edge = scan->route[index];
        if (!fuel || !(value >> 17) || KIND(value) != (port)(PAIR | (edge >> 1) << 4)) return 0;
        --fuel;
        pair parent = local.links[value >> 17];
        if (parent.a != value || parent.b != source) return 0;
        source = ((value >> 16) + (edge & 1)) << 16;
        value = local.mem[source >> 16];
        port first = 0;
        while (RAW(value) == VAR) {
            u64 node = value >> 17;
            if (!fuel || !node || local.mem[value >> 16] != source) return 0;
            --fuel;
            pair link = local.links[node];
            if ((link.a >> 17) != node) return 0;
            if (!first) first = link.a;
            if (RAW(link.a) != DUP)
                return index + 1 == scan->length && node == scan->blocker &&
                    ((value >> 16) & 1) && first == scan->request;
            source = link.a;
            value = link.b;
        }
    }
    return 0;
}

static int demand_input(port value, unsigned *fuel) {
    if (!*fuel) return 0;
    --*fuel;
    if (RAW(value) == NUM || RAW(value) == BUF || value == ERA) return 1;
    if (RAW(value) == LAM && (value >> 17)) {
        pair link = local.links[value >> 17];
        if (link.a != value || RAW(link.b) != VAR || !(link.b >> 17) || local.mem[link.b >> 16] != value) return 0;
        return demand_input(local.mem[(value >> 16) + 1], fuel);
    }
    if ((RAW(value) == PAIR || RAW(value) == SUP) && (value >> 17)) {
        pair link = local.links[value >> 17];
        return link.a == value && KIND(link.b) != PACKED_APP &&
            demand_input(local.mem[value >> 16], fuel) && demand_input(local.mem[(value >> 16) + 1], fuel);
    }
    if (RAW(value) != VAR || !(value >> 17)) return 0;
    pair link = local.links[value >> 17];
    if ((link.a >> 17) != (value >> 17)) return 0;
    if (RAW(link.a) == DUP) return demand_input(link.b, fuel);
    if (RAW(link.a) == LAM) return (value >> 16) == (link.a >> 16) && RAW(link.b) == VAR &&
        (link.b >> 17) && local.mem[link.b >> 16] == link.a;
    if (!((value >> 16) & 1)) return 0;
    if (RAW(link.a) == OPR && KIND(link.a) >> 4 <= SWI)
        return demand_input(link.b, fuel) && demand_input(local.mem[link.a >> 16], fuel);
    if (RAW(link.a) != APP || !packed_ref(link)) return 0;
    call_view call = inspect_app(link);
    if (!impure || impure[call.callee >> 4]) return 0;
    for (unsigned pos = 0; pos < call.count; pos++)
        if (!demand_input(local.mem[call.slots[pos]], fuel)) return 0;
    return 1;
}

static unsigned case_state(port consumer) {
    if (KIND(consumer) != (CASE | 2 << 4)) return 0;
    u64 node = consumer >> 17;
    u64 site = atomic_load_explicit(&case_sites[node % CASE_SITES], memory_order_acquire);
    return (site >> 32) == node ? (unsigned)site : 0;
}

static const unsigned char *case_transfer(unsigned state, unsigned tag) {
    if (!state || tag < 1 || tag > 2) return NULL;
    const unsigned char *rule = demand_transfer[state - 1][tag - 1];
    return rule[0] ? rule : NULL;
}

static int recursive_projection(unsigned producer, unsigned consumer, const modal_scan *scan) {
    for (unsigned index = 0; index < scan->length; index++) {
        unsigned tag = scan->route[index] >> 1, side = scan->route[index] & 1;
        const unsigned char *rule = case_transfer(producer, tag);
        if (!rule) return 0;
        if (index + 1 == scan->length && (rule[1] & (1u << side))) return 1;
        struct demand_step step = demand_steps[producer - 1][tag - 1][side];
        if (step.consume) {
            producer = step.consume;
            consumer = 0;
        } else {
            const unsigned char *use = case_transfer(consumer, step.tag);
            if (!use || !(use[1] & (1u << step.side))) return 0;
            if (index + 1 == scan->length) return 1;
            unsigned next = demand_steps[consumer - 1][step.tag - 1][step.side].consume;
            if (!next) return 0;
            if (step.recurse) consumer = next;
            else { producer = next; consumer = 0; }
        }
    }
    return 0;
}

static int guarded_field(port split, port output, unsigned side, const modal_scan *scan) {
    if (RAW(split) != SELECT) return 0;
    u64 input = (split >> 16) + scan->sides[0], result = (output >> 16) + side;
    port arg = local.mem[input];
    if (RAW(arg) != VAR || !(arg >> 17) || ((arg >> 16) & 1) || local.mem[arg >> 16] != input << 16) return 0;
    pair call = local.links[arg >> 17];
    if (KIND(call.a) != PACKED_APP || (call.a >> 17) != (arg >> 17) || RAW(call.b) != PAIR ||
        local.mem[result] != arg + 65536 || local.mem[(arg >> 16) + 1] != result << 16) return 0;
    unsigned key = KIND(call.b) >> 4;
    if (key >= sizeof demand_forward / sizeof *demand_forward) return 0;
    const unsigned char *rule = demand_forward[key];
    if (rule[0] != 2 || !rule[1] || rule[3] != scan->tags[1] || !(rule[4] & (1u << scan->sides[1]))) return 0;
    port other = local.mem[call.b >> 16];
    for (unsigned fuel = 256; fuel && RAW(other) == VAR && (other >> 17); fuel--) {
        pair link = local.links[other >> 17];
        if (RAW(link.a) != DUP || (link.a >> 17) != (other >> 17)) return 0;
        other = link.b;
    }
    return RAW(other) == PAIR && (KIND(other) >> 4) == rule[1];
}

static port exposed_pair(port value, unsigned *fuel) {
    while (*fuel && RAW(value) == VAR && (value >> 17)) {
        --*fuel;
        pair link = local.links[value >> 17];
        if (RAW(link.a) != DUP || (link.a >> 17) != (value >> 17)) return 0;
        value = link.b;
    }
    if (!*fuel || RAW(value) != PAIR || !(value >> 17)) return 0;
    --*fuel;
    pair link = local.links[value >> 17];
    return link.a == value && KIND(link.b) != PACKED_APP ? value : 0;
}

static int common_prefix(port rows, struct distribution rule, unsigned width) {
    unsigned fuel = 65536;
    port previous = 0;
    while ((rows = exposed_pair(rows, &fuel))) {
        if ((KIND(rows) >> 4) != rule.outer) return (KIND(rows) >> 4) == 3 - rule.outer;
        port item = exposed_pair(local.mem[rows >> 16], &fuel);
        if (!item) return 0;
        if (item != previous) {
            previous = item;
            for (unsigned index = 0; index < width; index++) {
                if ((KIND(item) >> 4) != rule.inner) return 0;
                if (index + 1 < width) item = exposed_pair(local.mem[(item >> 16) + 1], &fuel);
            }
        }
        rows = local.mem[(rows >> 16) + 1];
    }
    return 0;
}

static port mapped_call(port split, port output, unsigned side) {
    u64 source = (split >> 16) + side, dest = (output >> 16) + side;
    port arg = local.mem[source];
    if (RAW(arg) != VAR || !(arg >> 17) || ((arg >> 16) & 1) || local.mem[arg >> 16] != source << 16) return 0;
    pair call = local.links[arg >> 17];
    if (KIND(call.a) != PACKED_APP || (call.a >> 17) != (arg >> 17) || RAW(call.b) != PAIR ||
        local.mem[dest] != arg + 65536 || local.mem[(arg >> 16) + 1] != dest << 16) return 0;
    return call.b;
}

static int distribution_projection(unsigned state, port fan, port consumer, const modal_scan *scan) {
    struct distribution rule = distributions[state - 1];
    if (!rule.outer || local.depth < 4 || scan->length < 2 || scan->sides[0] || scan->tags[0] != rule.outer) return 0;
    unsigned last = scan->length - 1;
    for (unsigned index = 1; index <= last; index++) {
        if ((scan->route[index] >> 1) != rule.inner || (index < last && !(scan->route[index] & 1))) return 0;
    }
    u64 socket = (fan >> 16) + (local.mem[fan >> 16] == consumer);
    port sibling = local.mem[socket];
    if (RAW(sibling) != VAR || !(sibling >> 17) || ((sibling >> 16) & 1) ||
        local.mem[sibling >> 16] != socket << 16) return 0;
    pair call = local.links[sibling >> 17];
    if (KIND(call.a) != PACKED_APP || (call.a >> 17) != (sibling >> 17) || call.b != PINE_REF(rule.splitter)) return 0;
    port bridge = local.waiting[local.depth - 2], mapper = local.waiting[local.depth - 3];
    port renderer = local.waiting[local.depth - 4];
    unsigned map = case_state(mapper), render = case_state(renderer);
    if (!map || !render || !entries[map - 1] || entries[map - 1][0] != 3 ||
        demand_transfer[map - 1][rule.output - 1][0] != 2) return 0;
    if (RAW(bridge) != DUP || local.mem[(consumer >> 16) + 1] != bridge ||
        local.links[bridge >> 17].a != bridge || local.links[bridge >> 17].b != PINE_VAR(consumer >> 17, 1) ||
        (local.mem[bridge >> 16] != mapper && local.mem[(bridge >> 16) + 1] != mapper) ||
        local.mem[(mapper >> 16) + 1] != renderer) return 0;
    port arms = local.mem[mapper >> 16];
    if (KIND(arms) != PAIR) return 0;
    port handler = local.mem[(arms >> 16) + rule.output - 1];
    if (RAW(handler) != LAM) return 0;
    port split = local.mem[handler >> 16], output = local.mem[(handler >> 16) + 1];
    if (RAW(split) != SELECT || RAW(output) != PAIR) return 0;
    unsigned tag = KIND(output) >> 4;
    const unsigned char *use = case_transfer(render, tag);
    if (!use || !(use[1] & 2) || demand_steps[render - 1][tag - 1][1].consume != render) return 0;
    port recurse = mapped_call(split, output, 1);
    if (!recurse || (KIND(recurse) >> 4) + 1 != map) return 0;
    if (!(scan->route[last] & 1)) {
        if (!(use[1] & 1)) return 0;
        port head = mapped_call(split, output, 0);
        if (!head || (KIND(head) >> 4) >= sizeof demand_forward / sizeof *demand_forward) return 0;
        const unsigned char *guard = demand_forward[KIND(head) >> 4];
        if (guard[0] != 2 || !guard[1] || guard[3] != rule.outer || !(guard[4] & 1)) return 0;
        port opposite = local.mem[head >> 16];
        if (RAW(opposite) != VAR || !(opposite >> 17) || local.mem[recurse >> 16] != (opposite ^ 65536)) return 0;
        pair capture = local.links[opposite >> 17];
        if (RAW(capture.a) != DUP || (capture.a >> 17) != (opposite >> 17) || !modal_handle(capture.b)) return 0;
        modal_cell cell;
        memcpy(&cell, BUFP(capture.b)->d, sizeof cell);
        if (cell.kind != (port)(PAIR | guard[1] << 4)) return 0;
    }
    return common_prefix(local.links[fan >> 17].b, rule, last);
}

static unsigned project_request(port fan, const modal_scan *scan) {
    if (!local.depth || !scan->length || scan->length > sizeof scan->route) return 0;
    port consumer = local.waiting[local.depth - 1];
    if (local.mem[fan >> 16] != consumer && local.mem[(fan >> 16) + 1] != consumer) return 0;
    unsigned state = case_state(consumer);
    const unsigned char *producer = case_transfer(state, scan->tags[0]);
    if (!producer) return 0;
    unsigned bit = 1u << scan->sides[0];
    if (scan->length == 1 && (producer[1] & bit)) return 1;
    if (distribution_projection(state, fan, consumer, scan)) return 4;
    if (scan->length > 1 && recursive_projection(state, 0, scan)) return 4;
    if (local.depth < 2) return 0;
    port next = local.waiting[local.depth - 2], arms = local.mem[consumer >> 16];
    if (local.mem[(consumer >> 16) + 1] != next || KIND(arms) != PAIR) return 0;
    port handler = local.mem[(arms >> 16) + scan->tags[0] - 1];
    if (RAW(handler) != LAM) return 0;
    port output = local.mem[(handler >> 16) + 1];
    if (RAW(output) != PAIR) return 0;
    unsigned tag = KIND(output) >> 4;
    unsigned use = case_state(next);
    const unsigned char *downstream = case_transfer(use, tag);
    if (!downstream) return 0;
    if (scan->length > 1 && recursive_projection(state, use, scan)) return 4;
    for (unsigned side = 0; side < 2; side++) {
        if (!(downstream[1] & (1u << side))) continue;
        if (scan->length == 1 && (producer[2 + 2 * tag + side] & bit)) return 2;
        if (scan->length == 2 && guarded_field(local.mem[handler >> 16], output, side, scan)) return 3;
    }
    return 0;
}
#endif

static int modal_retry(port fan, port *value, u64 *ticket) {
    if (local.depth < modal_state.depth) modal_state.depth = 0;
    if (modal_state.used == MODAL_CELLS) return 0;
    u64 node = *value >> 17;
    modal_wait wait = modal_state.waits[node % MODAL_WATCHES];
    modal_producer *entry = &modal_state.producers[wait.ticket % MODAL_WATCHES];
    if (wait.node == node && wait.ticket && wait.ticket == entry->ticket && modal_unchanged(entry, entry->node)) {
        *ticket = wait.ticket;
        modal_state.deferred++;
        return 0;
    }
    u64 mark = modal_state.used;
    modal_scan scan = {.fuel = 65536};
    port handle = modal_read(*value, &scan, 512, 1);
    if (handle) {
        wire(ERA, *value);
        *value = handle;
        modal_state.conversions++;
        return 0;
    }
    modal_state.used = mark;
    node = scan.blocker;
    if (!node) return 0;
    unsigned index = node % MODAL_WATCHES;
    entry = &modal_state.producers[index];
    if (!modal_unchanged(entry, node)) {
        u64 id = ++modal_state.generation * MODAL_WATCHES + index;
        *entry = (modal_producer){node, id, local.links[node], local.mem[2 * node], local.mem[2 * node + 1]};
    }
    *ticket = entry->ticket;
    port agent = entry->link.a;
    if (modal_state.depth || modal_state.advances >= 65536 || local.depth + 2 >= pine_cap / 2 ||
        !(RAW(agent) == APP || (RAW(agent) == OPR && KIND(agent) >> 4 < SWI))) return 0;
#ifdef PINE_TRANSITIONS
    unsigned projection = observed_heap == local.mem ? project_request(fan, &scan) : 0;
    if (observed_heap) projections[projection]++;
    if (modal_gated && projection) {
        unsigned fuel = 512;
        if (!request_route(fan, *value, &scan) || !demand_input(PINE_VAR(node, 1), &fuel)) {
            producer_vetoes++;
            return 0;
        }
    }
    if (modal_gated && !projection) return 0;
#endif
    local.waiting[local.depth++] = fan;
    modal_state.depth = local.depth;
    local.waiting[local.depth++] = scan.request;
    modal_state.advances++;
    return 1;
}