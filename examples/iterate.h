#include "../runtime/operators.h"

static inline port native_iterate(port count, port value) {
    i64 remaining = INT(count);
    i64 current = INT(value);
    if (remaining <= 0) return value;
    current = INT(NUMP(current * 3 + 1)) % 100003;
    while (--remaining > 0) current = (current * 3 + 1) % 100003;
    return NUMP(current);
}