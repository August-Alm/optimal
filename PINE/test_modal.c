#define PINE_TRANSITIONS 1
static const struct distribution { unsigned splitter, outer, inner, output; } distributions[3] = {{0}};
static const unsigned char demand_forward[3][7] = {{0}};
static const unsigned char demand_transfer[3][2][8] = {
    [0][1] = {1, 3}, [1][1] = {1, 2}, [2][1] = {1, 0}
};
static const struct demand_step { unsigned consume, tag, side, recurse; } demand_steps[3][2][2] = {
    [0][1][1] = {.consume = 1}, [1][1][1] = {.consume = 2},
    [2][1][1] = {0, 2, 1, 1}, [2][1][0] = {0, 2, 0, 0}
};
#include "pine.c"
#include <assert.h>

static void check_admission(port value) {
    port mem[10] = {0};
    pair links[5] = {0};
    unsigned char effects[2] = {0};
    current = &primary;
    local.mem = mem;
    local.links = links;
    local.lane = 1;
    local.allocated = 4;
    local.credit = local.fl = local.interactions = 0;
    impure = effects;
    port agent = PINE_NOD(OPR, ADD, 1);
    wire(agent, PINE_VAR(2, 1));
    wire(PINE_VAR(1, 0), PINE_VAR(3, 1));
    for (unsigned side = 0; side < 2; side++) {
        wire(PINE_NOD(APP, 0, 2 + side), PINE_REF(1));
        wire(PINE_VAR(4, side), PINE_VAR(2 + side, 0));
    }
    wire(PINE_NOD(DUP, 3, 4), value);
    cut first, second;
    barriers[0] = 4;
    index_boundary(4);
    barrier_count = 1;
    assert(!isolate_operands(&first, &second, agent, PINE_VAR(2, 1)));
    assert(!local.interactions);
    barrier_count = 0;
    if (value == TOK) {
        assert(!isolate_operands(&first, &second, agent, PINE_VAR(2, 1)));
        assert(!local.interactions);
        return;
    }
    assert(isolate_operands(&first, &second, agent, PINE_VAR(2, 1)));
    assert(first.count == 1 && first.source[0] == 2);
    assert(second.count == 1 && second.source[0] == 3);
    assert(local.interactions == 1 && local.credit == 1 && local.fl == 8);
    assert(mem[4] == value && mem[6] == value);
    if (RAW(value) == BUF) {
        assert(BUFP(value)->rc == 2);
        drop(mem[4]);
        assert(BUFP(value)->rc == 1);
        drop(mem[6]);
    }
}

static void check_snapshots(void) {
    port mem[20] = {0};
    pair links[10] = {0};
    current = &primary;
    local = (struct reducer){.mem = mem, .links = links, .top = 8};
    port fan = PINE_NOD(DUP, 3, 1), outer = PINE_NOD(PAIR, 7, 2);
    port inner = PINE_NOD(PAIR, 0, 3);
    wire(fan, outer);
    wire(PINE_VAR(2, 0), inner);
    mem[6] = PINE_NUM(42);
    mem[7] = ERA;
    mem[5] = TOK;
    u64 boundary = 1;
    modal_start();
    assert(modal_state.arena);
    modal_prepare(&boundary, 1);
    assert(!modal_state.used && links[1].b == outer);
    mem[5] = PINE_NUM(4);
    links[2].b = PACKED_APP;
    assert(!modal_ready(outer));
    links[2].b = fan;
    assert(modal_ready(outer));
    modal_state.used = MODAL_CELLS - 1;
    modal_prepare(&boundary, 1);
    assert(modal_state.used == MODAL_CELLS - 1 && links[1].b == outer);
    modal_state.used = 0;
    modal_prepare(&boundary, 1);
    assert(modal_state.used == 2 && modal_state.floor == 16);
    port handle = links[1].b;
    assert(modal_handle(handle) && BUFP(handle)->rc == UINT64_MAX);
    assert(modal_open(handle, 0) == PINE_NOD(PAIR, 7, 4));
    assert(mem[9] == PINE_NUM(4) && modal_handle(mem[8]));
    assert(modal_open(mem[8], 0) == PINE_NOD(PAIR, 0, 5));
    assert(mem[10] == PINE_NUM(42) && mem[11] == ERA);
    modal_reset();
    assert(!modal_state.arena && !modal_state.used && !modal_state.floor);
}

static void check_advance(void) {
    port mem[16] = {0}, waiting[8] = {0};
    pair links[8] = {0};
    local = (struct reducer){.mem = mem, .links = links, .waiting = waiting, .top = 14};
    port fan = PINE_NOD(DUP, 3, 1), value = PINE_NOD(PAIR, 2, 2);
    port forward = PINE_NOD(DUP, 4, 3), producer = PINE_NOD(OPR, ADD, 4);
    wire(fan, value);
    wire(PINE_VAR(2, 0), PINE_VAR(3, 0));
    mem[5] = ERA;
    wire(forward, PINE_VAR(4, 1));
    wire(producer, PINE_NUM(17));
    mem[8] = PINE_NUM(25);
    start_tracking();
    u64 ticket = 0;
    assert(!modal_retry(fan, &value, &ticket));
    waiting[local.depth++] = PINE_NOD(CASE, 2, 5);
    wire(PINE_VAR(1, 0), waiting[0]);
    case_sites[5] = (5ull << 32) | 1;
    assert(modal_advance && modal_retry(fan, &value, &ticket));
    assert(ticket && local.depth == 3 && waiting[1] == fan && waiting[2] == forward);
    assert(!modal_retry(fan, &value, &ticket));
    modal_inherit(ticket, 4);
    assert(!modal_retry(fan, &value, &ticket) && modal_state.deferred == 1);
    mem[8] = PINE_NUM(26);
    u64 changed = 0;
    assert(!modal_retry(fan, &value, &changed) && changed && changed != ticket);
    modal_forget(4);
    assert(!modal_state.producers[4].node);
    local.depth = 0;
    wire(forward, PINE_NUM(43));
    assert(!modal_retry(fan, &value, &changed));
    assert(modal_handle(value) && modal_state.conversions == 1);
    assert(!modal_state.depth && modal_state.advances == 1);
    modal_prepare(NULL, 0);
    assert(!modal_state.generation && !modal_state.waits[2].node);
    modal_reset();
}

static void check_gated(void) {
    port mem[16] = {0}, waiting[8] = {0};
    pair links[8] = {0};
    local = (struct reducer){.mem = mem, .links = links, .waiting = waiting, .depth = 1, .top = 14};
    port fan = PINE_NOD(DUP, 3, 1), value = PINE_NOD(PAIR, 2, 2);
    port inner = PINE_NOD(PAIR, 2, 3), producer = PINE_NOD(OPR, ADD, 4);
    waiting[0] = PINE_NOD(CASE, 2, 5);
    wire(fan, value);
    wire(PINE_VAR(1, 0), waiting[0]);
    mem[4] = mem[7] = ERA;
    wire(PINE_VAR(2, 1), inner);
    wire(PINE_VAR(3, 0), PINE_VAR(4, 1));
    wire(producer, PINE_NUM(17));
    mem[8] = PINE_NUM(25);
    start_tracking();
    u64 ticket = 0;
    case_sites[5] = (5ull << 32) | 2;
    assert(!modal_retry(fan, &value, &ticket));
    case_sites[5] = (5ull << 32) | 1;
    forget_guard(10);
    assert(!modal_retry(fan, &value, &ticket));
    assert(local.depth == 1 && !modal_state.advances);
    case_sites[5] = (5ull << 32) | 1;
    mem[9] = ERA;
    assert(!modal_retry(fan, &value, &ticket));
    wire(PINE_VAR(3, 0), PINE_VAR(4, 0));
    mem[9] = PINE_NUM(25);
    assert(!modal_retry(fan, &value, &ticket));
    wire(PINE_VAR(3, 0), PINE_VAR(4, 1));
    mem[8] = TOK;
    assert(!modal_retry(fan, &value, &ticket));
    assert(local.depth == 1 && !modal_state.advances);
    mem[8] = PINE_NUM(25);
    assert(modal_retry(fan, &value, &ticket));
    assert(local.depth == 3 && waiting[2] == producer && modal_state.advances == 1);
    modal_scan route = {.length = 3, .route = {5, 5, 4}};
    assert(recursive_projection(3, 1, &route));
    assert(!recursive_projection(3, 2, &route));
    route.route[1] = 3;
    assert(!recursive_projection(3, 1, &route));
    port closure = PINE_NOD(LAM, 0, 6);
    wire(PINE_VAR(7, 0), closure);
    unsigned fuel = 8;
    mem[13] = TOK;
    assert(!demand_input(closure, &fuel));
    mem[13] = PINE_NUM(1);
    assert(demand_input(closure, &fuel));
    fuel = 1;
    assert(!demand_input(closure, &fuel));
    wire(PINE_NOD(OPR, SWI, 4), PINE_NUM(0));
    wire(PINE_VAR(4, 0), PINE_NOD(PAIR, 0, 3));
    mem[6] = PINE_NUM(1);
    mem[7] = TOK;
    fuel = 16;
    assert(!demand_input(PINE_VAR(4, 1), &fuel));
    mem[7] = PINE_NUM(2);
    assert(demand_input(PINE_VAR(4, 1), &fuel));
    observed_heap = NULL;
    modal_reset();
}

static void check_forwarding_route(void) {
    port mem[16] = {0};
    pair links[8] = {0};
    local = (struct reducer){.mem = mem, .links = links, .top = 16};
    port fan = PINE_NOD(DUP, 1, 1), outer = PINE_NOD(PAIR, 2, 2);
    port first = PINE_NOD(DUP, 3, 3), inner = PINE_NOD(PAIR, 1, 4);
    port request = PINE_NOD(DUP, 5, 5), next = PINE_NOD(DUP, 7, 6);
    port producer = PINE_NOD(OPR, ADD, 7);
    wire(fan, outer);
    wire(PINE_VAR(2, 0), PINE_VAR(3, 1));
    wire(first, inner);
    wire(PINE_VAR(4, 1), PINE_VAR(5, 0));
    wire(request, PINE_VAR(6, 1));
    wire(next, PINE_VAR(7, 1));
    wire(producer, PINE_NUM(42));
    modal_scan scan = {.length = 2, .route = {4, 3}, .request = request, .blocker = 7};
    assert(request_route(fan, outer, &scan));
    scan.request = producer;
    assert(!request_route(fan, outer, &scan));
    scan.request = next;
    assert(!request_route(fan, outer, &scan));
    scan.request = request;
    scan.route[1] = 5;
    assert(!request_route(fan, outer, &scan));
    scan.route[1] = 3;
    mem[13] = first;
    assert(!request_route(fan, outer, &scan));
}

static void check_prefix(void) {
    port mem[24] = {0};
    pair links[12] = {0};
    local = (struct reducer){.mem = mem, .links = links, .top = 24};
    struct distribution rule = {.outer = 1, .inner = 2};
    port rows = PINE_NOD(PAIR, 1, 2);
    wire(PINE_NOD(DUP, 3, 1), rows);
    wire(PINE_VAR(2, 0), PINE_NOD(PAIR, 2, 3));
    wire(PINE_VAR(3, 1), PINE_NOD(PAIR, 2, 4));
    wire(PINE_VAR(2, 1), PINE_NOD(PAIR, 1, 5));
    wire(PINE_VAR(5, 0), PINE_NOD(PAIR, 2, 6));
    wire(PINE_VAR(5, 1), PINE_NOD(PAIR, 2, 7));
    mem[6] = mem[8] = mem[12] = TOK;
    wire(PINE_VAR(6, 1), PINE_NOD(PAIR, 1, 8));
    assert(common_prefix(rows, rule, 1));
    assert(!common_prefix(rows, rule, 2));
    wire(PINE_VAR(6, 1), PINE_NOD(PAIR, 2, 9));
    assert(common_prefix(rows, rule, 2));
    assert(!common_prefix(rows, rule, 3));
    mem[11] = ERA;
    assert(!common_prefix(rows, rule, 1));
}

static void check_labelled_fans(unsigned side, int equal) {
    port mem[24] = {PINE_NUM(0)}, waiting[8] = {0};
    pair links[12] = {0};
    u64 identity[12] = {0};
    local = (struct reducer){.mem = mem, .links = links, .waiting = waiting,
        .identity = identity, .top = 12, .threshold = 1024};
    port fan = PINE_NOD(DUP, 3, 1), sup = PINE_NOD(SUP, equal ? 7 : 3, 2);
    port outer = PINE_NOD(DUP, 9, 3);
    identity[1] = 101;
    identity[2] = identity[3] = equal ? 101 : 202;
    wire(fan, sup);
    wire(PINE_VAR(1, side), outer);
    wire(PINE_VAR(1, !side), PINE_VAR(4, 0));
    for (unsigned branch = 0; branch < 2; branch++) {
        wire(PINE_VAR(3, branch), PINE_VAR(5, branch));
        mem[4 + branch] = PINE_NUM(41 + branch);
    }
    waiting[local.depth++] = fan;
    reduce_loop(0, 0, 0);
    assert(local.interactions == 1 && !local.depth);
    if (equal) {
        assert(local.top == 12 && links[3].b == PINE_NUM(41 + side));
        assert(mem[8] == PINE_NUM(41 + !side));
        return;
    }
    port selected = links[3].b, sibling = mem[8];
    assert(selected != sibling && RAW(selected) == SUP && RAW(sibling) == SUP);
    assert(identity[selected >> 17] == 202 && identity[sibling >> 17] == 202);
    waiting[local.depth++] = outer;
    reduce_loop(0, 0, 0);
    assert(local.interactions == 2 && !local.depth);
    for (unsigned branch = 0; branch < 2; branch++) {
        port socket = mem[10 + branch];
        assert(RAW(socket) == VAR && (socket >> 17) && ((socket >> 16) & 1) == side);
        pair row = links[socket >> 17];
        assert(RAW(row.a) == DUP && identity[socket >> 17] == 101);
        assert(row.b == PINE_NUM(41 + branch));
        assert(mem[socket >> 16] == PINE_VAR(5, branch));
        assert(mem[(sibling >> 16) + branch] == (socket ^ 65536));
    }
}

static void check_copied_case(unsigned side) {
    port mem[24] = {PINE_NUM(0)}, waiting[8] = {0};
    pair links[12] = {0};
    u64 identity[12] = {0};
    local = (struct reducer){.mem = mem, .links = links, .waiting = waiting,
        .identity = identity, .top = 14, .allocated = 6, .threshold = 1024};
    port fan = PINE_NOD(DUP, 3, 1), closure = PINE_NOD(LAM, 0, 2);
    port call = PINE_NOD(APP, 0, 3), test = PINE_NOD(CASE, 2, 4);
    port argument = PINE_NOD(PAIR, 2, 6);
    identity[1] = 100003;
    wire(fan, closure);
    wire(PINE_VAR(1, side), call);
    wire(PINE_VAR(1, !side), PINE_VAR(5, 0));
    wire(PINE_VAR(2, 0), test);
    wire(PINE_VAR(2, 1), PINE_VAR(4, 1));
    wire(PINE_VAR(3, 0), argument);
    wire(PINE_VAR(3, 1), PINE_VAR(5, 1));
    mem[12] = PINE_NUM(41);
    mem[13] = ERA;
    waiting[local.depth++] = fan;
    reduce_loop(0, 0, 0);
    port sibling = mem[10], join = links[4].b, split = mem[9];
    assert(local.interactions == 1 && !local.depth);
    assert(RAW(sibling) == LAM && RAW(links[3].b) == LAM && sibling != links[3].b);
    assert(RAW(join) == SUP && RAW(split) == DUP);
    assert(identity[join >> 17] == 100003 && identity[split >> 17] == 100003);
    waiting[local.depth++] = call;
    reduce_loop(0, 0, 0);
    assert(local.interactions == 2 && !local.depth);
    assert(links[4].a == test && links[4].b == join && links[join >> 17].b == test);
    assert(mem[9] == split && links[split >> 17].b == PINE_VAR(4, 1));
    assert(mem[11] == PINE_VAR(split >> 17, side) && mem[(split >> 16) + side] == PINE_VAR(5, 1));
    assert(mem[(join >> 16) + side] == argument && links[6].b == PINE_VAR(join >> 17, side));
    assert(mem[10] == sibling && mem[sibling >> 16] == PINE_VAR(join >> 17, !side));
    assert(mem[(sibling >> 16) + 1] == PINE_VAR(split >> 17, !side));
}

static void check_operator_sup(unsigned side, unsigned flip) {
    port mem[24] = {PINE_NUM(0)}, waiting[8] = {0};
    pair links[12] = {0};
    u64 identity[12] = {0};
    local = (struct reducer){.mem = mem, .links = links, .waiting = waiting,
        .identity = identity, .top = 10, .allocated = 4, .threshold = 1024};
    port action = PINE_NOD(OPR, SUB | flip, 1), sup = PINE_NOD(SUP, 3, 2);
    port outer = PINE_NOD(DUP, 7, 3);
    identity[1] = 101;
    identity[2] = identity[3] = 202;
    wire(action, sup);
    mem[2] = PINE_NUM(5);
    wire(PINE_VAR(1, 1), outer);
    for (unsigned branch = 0; branch < 2; branch++) {
        mem[4 + branch] = PINE_NUM(17 + branch);
        wire(PINE_VAR(3, branch), PINE_VAR(4, branch));
    }
    waiting[local.depth++] = action;
    reduce_loop(0, 0, 0);
    assert(local.interactions == 1 && !local.depth);
    port result = links[3].b, rows[2], operand = 0;
    assert(RAW(result) == SUP && identity[result >> 17] == 202);
    for (unsigned branch = 0; branch < 2; branch++) {
        port socket = mem[(result >> 16) + branch];
        assert(RAW(socket) == VAR && ((socket >> 16) & 1));
        pair row = links[socket >> 17];
        assert(KIND(row.a) == KIND(action) && identity[row.a >> 17] == 101);
        assert(row.b == PINE_NUM(17 + branch));
        rows[branch] = row.a;
        port input = mem[row.a >> 16];
        assert(RAW(input) == VAR && ((input >> 16) & 1) == branch);
        pair copy = links[input >> 17];
        assert(RAW(copy.a) == DUP && identity[input >> 17] == 202 && copy.b == PINE_NUM(5));
        if (branch) assert(copy.a == operand);
        operand = copy.a;
    }
    waiting[local.depth++] = outer;
    reduce_loop(0, 0, 0);
    assert(local.interactions == 2 && !local.depth);
    waiting[local.depth++] = rows[side];
    reduce_loop(0, 0, 0);
    port resumed = rows[side] ^ (FLIP << 4);
    assert(links[resumed >> 17].a == resumed);
    assert(mem[resumed >> 16] == PINE_NUM(17 + side));
    waiting[local.depth++] = resumed;
    reduce_loop(0, 0, 0);
    assert(mem[8 + side] == PINE_NUM(flip ? -12 - (int)side : 12 + (int)side));
    assert(mem[8 + !side] == PINE_VAR(rows[!side] >> 17, 1));
    assert(links[rows[!side] >> 17].a == rows[!side]);
    assert(mem[rows[!side] >> 16] == PINE_NUM(5));
    waiting[local.depth++] = rows[!side];
    reduce_loop(0, 0, 0);
    assert(mem[8 + !side] == PINE_NUM(flip ? -12 - !side : 12 + !side));
}

static void check_switch_sup(unsigned side, unsigned arm, int delayed) {
    port mem[40] = {PINE_NUM(0)}, waiting[12] = {0};
    pair links[20] = {0};
    u64 identity[20] = {0};
    local = (struct reducer){.mem = mem, .links = links, .waiting = waiting,
        .identity = identity, .top = 14, .allocated = 6, .threshold = 1024};
    port action = PINE_NOD(OPR, SWI, 1), outer = PINE_NOD(DUP, 7, 3);
    port unused = PINE_NOD(OPR, SUB, 6);
    identity[1] = 101;
    identity[2] = identity[3] = 202;
    wire(action, PINE_NOD(SUP, 3, 2));
    wire(PINE_VAR(1, 0), PINE_NOD(PAIR, 0, 5));
    wire(PINE_VAR(1, 1), outer);
    for (unsigned branch = 0; branch < 2; branch++) {
        mem[4 + branch] = PINE_NUM(branch == side ? 42 * arm : 42 * !arm);
        wire(PINE_VAR(3, branch), PINE_VAR(4, branch));
    }
    mem[10 + arm] = PINE_NUM(71 + arm);
    wire(PINE_VAR(5, !arm), PINE_VAR(6, 1));
    wire(unused, PINE_NUM(19));
    mem[12] = PINE_NUM(2);
    waiting[local.depth++] = action;
    reduce_loop(0, 0, 0);
    waiting[local.depth++] = outer;
    reduce_loop(0, 0, 0);
    port row = links[mem[8 + side] >> 17].a;
    assert(KIND(row) == KIND(action) && identity[row >> 17] == 101);
    port copy = links[mem[row >> 16] >> 17].a;
    assert(RAW(copy) == DUP && identity[copy >> 17] == 202);
    port selector = 0;
    if (delayed) {
        waiting[local.depth++] = row;
        reduce_loop(0, 0, 0);
        port socket = mem[8 + side];
        assert(RAW(socket) == VAR && ((socket >> 16) & 1) == arm);
        selector = links[socket >> 17].a;
        assert(RAW(selector) == SELECT && mem[(socket >> 16) ^ 1] == ERA);
        assert(links[selector >> 17].b == PINE_VAR(copy >> 17, side));
        assert(mem[(copy >> 16) + side] == selector);
    }
    waiting[local.depth++] = copy;
    reduce_loop(0, 0, 0);
    if (delayed) {
        pair supplied = links[selector >> 17];
        assert(supplied.a == selector && KIND(supplied.b) == PAIR);
        assert(links[supplied.b >> 17].b == selector);
        assert(mem[(selector >> 16) + arm] == PINE_VAR(4, side));
        port chosen = mem[(supplied.b >> 16) + arm];
        port skipped = mem[(supplied.b >> 16) + !arm];
        assert(RAW(chosen) == VAR && ((chosen >> 16) & 1) == side);
        assert(RAW(skipped) == VAR && ((skipped >> 16) & 1) == side);
        waiting[local.depth++] = selector;
        reduce_loop(0, 0, 0);
        assert(mem[8 + side] == chosen && mem[chosen >> 16] == PINE_VAR(4, side));
        assert(mem[skipped >> 16] == ERA);
        pair field = links[chosen >> 17];
        assert(RAW(field.a) == DUP && identity[chosen >> 17] == 202);
        assert(field.b == PINE_NUM(71 + arm));
    } else assert(KIND(mem[row >> 16]) == PAIR);
    reduce_loop(8 + side, 0, 0);
    assert(mem[8 + side] == PINE_NUM(71 + arm));
    assert(local.interactions == 5 + (unsigned)delayed && !local.depth);
    assert(links[6].a == unused && links[6].b == PINE_NUM(19) && mem[12] == PINE_NUM(2));
    assert(RAW(mem[13]) == DUP && mem[(mem[13] >> 16) + side] == ERA);
    assert(KIND(links[mem[8 + !side] >> 17].a) == KIND(action));
}

static void check_serial_tracking(void) {
    port mem[4] = {0};
    local = (struct reducer){.mem = mem};
    setenv("PINE_WORKERS", "1", 1);
    case_sites[1] = 42;
    start_workers();
    assert(!shared_mode && !choosing_pool && !observed_heap);
    assert(!modal_advance && !modal_state.arena);
    forget_guard(2);
    assert(case_sites[1] == 42);
    stop_workers();
}

int main(void) {
    check_admission(TOK);
    check_admission(PINE_NUM(17));
    check_admission((port)bnew(3) | BUF);
    check_snapshots();
    check_advance();
    check_gated();
    check_forwarding_route();
    check_prefix();
    for (unsigned side = 0; side < 2; side++) {
        check_labelled_fans(side, 1);
        check_labelled_fans(side, 0);
        check_copied_case(side);
        check_operator_sup(side, 0);
        check_operator_sup(side, FLIP);
        for (unsigned arm = 0; arm < 2; arm++) {
            check_switch_sup(side, arm, 0);
            check_switch_sup(side, arm, 1);
        }
    }
    check_serial_tracking();
    return 0;
}