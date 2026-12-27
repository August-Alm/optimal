#ifndef OPTIMAL_OPERATORS_H
#define OPTIMAL_OPERATORS_H

#include "../SINE/sine_ops.h"
#include <string.h>

static inline port string_compare(port left, port right) {
    buf *a = BUFP(left), *b = BUFP(right);
    int result = memcmp(a->d, b->d, a->len < b->len ? a->len : b->len);
    if (!result) result = (a->len > b->len) - (a->len < b->len);
    drop(left);
    drop(right);
    return NUMP((result > 0) - (result < 0));
}

static inline port string_part(port value, port count, int suffix) {
    buf *source = BUFP(value);
    u64 split = INT(count) < 0 ? 0 : (u64)INT(count);
    if (split > source->len) split = source->len;
    u64 size = suffix ? source->len - split : split;
    if (size == source->len) return value;
    buf *result = bnew(size);
    memcpy(result->d, source->d + (suffix ? split : 0), size);
    drop(value);
    return (port)result | BUF;
}

static inline port string_take(port value, port count) { return string_part(value, count, 0); }
static inline port string_drop(port value, port count) { return string_part(value, count, 1); }

#define SINE_OPERATOR_LIST "operators.def"

#include "io.h"

#endif