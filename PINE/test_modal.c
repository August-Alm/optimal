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

int main(void) {
    check_admission(TOK);
    check_admission(PINE_NUM(17));
    check_admission((port)bnew(3) | BUF);
    return 0;
}