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
    modal_admission = 0;
    assert(!isolate_operands(&first, &second, agent, PINE_VAR(2, 1)));
    modal_admission = 1;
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
    modal_start("snapshot");
    assert(modal_admission && !modal_advance && modal_state.arena);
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
    modal_start("advance");
    u64 ticket = 0;
    assert(modal_advance && modal_retry(fan, &value, &ticket));
    assert(ticket && local.depth == 2 && waiting[0] == fan && waiting[1] == forward);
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

int main(void) {
    check_admission(TOK);
    check_admission(PINE_NUM(17));
    check_admission((port)bnew(3) | BUF);
    check_snapshots();
    check_advance();
    return 0;
}