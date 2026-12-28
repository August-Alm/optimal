#ifndef OPTIMAL_OPERATORS_H
#define OPTIMAL_OPERATORS_H

#include "../SINE/sine_ops.h"
#include <math.h>
#include <string.h>

static inline port float_rem(port left, port right) { return fnum(fmod(flt(left), flt(right))); }
static inline port float_eq(port left, port right) { return NUMP(flt(left) == flt(right)); }
static inline port float_ne(port left, port right) { return NUMP(flt(left) != flt(right)); }
static inline port float_le(port left, port right) { return NUMP(flt(left) <= flt(right)); }
static inline port float_gt(port left, port right) { return NUMP(flt(left) > flt(right)); }
static inline port float_ge(port left, port right) { return NUMP(flt(left) >= flt(right)); }
static inline port float_pow(port base, port exponent) {
    double value = flt(base);
    i64 power = INT(exponent);
    double magnitude = pow(fabs(value), (double)power);
    return fnum(signbit(value) && (power & 1) ? -magnitude : magnitude);
}
static inline port float_pown(port base, port exponent) { return fnum(pow(flt(base), flt(exponent))); }
static inline port float_exp(port value, port ignored) { (void)ignored; return fnum(exp(flt(value))); }
static inline port float_log(port value, port ignored) { (void)ignored; return fnum(log(flt(value))); }
static inline port float_floor(port value, port ignored) { (void)ignored; return fnum(floor(flt(value))); }
static inline port float_ceiling(port value, port ignored) { (void)ignored; return fnum(ceil(flt(value))); }
static inline port float_round(port value, port ignored) { (void)ignored; return fnum(round(flt(value))); }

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