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

static inline port number_string(const char *text, size_t length) {
    buf *result = bnew(length);
    memcpy(result->d, text, length);
    return (port)result | BUF;
}

static inline u64 gcd_magnitude(u64 left, u64 right) {
    while (right) {
        u64 remainder = left % right;
        left = right;
        right = remainder;
    }
    return left;
}

static inline port int_gcd(port left, port right) {
    return NUMP(gcd_magnitude(llabs(INT(left)), llabs(INT(right))));
}

static inline port int_lcm(port left, port right) {
    u64 first = llabs(INT(left)), second = llabs(INT(right));
    if (!first || !second) return NUMP(0);
    return NUMP((first / gcd_magnitude(first, second)) * second);
}

static inline port int_max(port left, port right) {
    return INT(left) > INT(right) ? left : right;
}

static inline port int_min(port left, port right) {
    return INT(left) < INT(right) ? left : right;
}

static inline port int_string(port value, port ignored) {
    (void)ignored;
    char text[32];
    int length = snprintf(text, sizeof text, "%lld", (long long)INT(value));
    return number_string(text, length);
}

static inline port float_parse(port text, port ignored) {
    (void)ignored;
    buf *source = BUFP(text);
    char *decimal = malloc(source->len + 1);
    if (!decimal) abort();
    int separator = 0, digits = 0;
    double value = NAN;
    for (u64 index = 0; index < source->len; index++) {
        unsigned char byte = source->d[index];
        if (byte >= '0' && byte <= '9') digits = 1;
        else if ((byte == '.' || byte == ',') && !separator) {
            separator = 1;
            byte = '.';
        } else if (index || (byte != '+' && byte != '-')) goto done;
        decimal[index] = byte;
    }
    decimal[source->len] = 0;
    if (digits) value = strtod(decimal, NULL);
done:
    free(decimal);
    drop(text);
    return fnum(isfinite(value) ? value : NAN);
}

static inline port float_string(port number, port ignored) {
    (void)ignored;
    double value = flt(number);
    if (isnan(value)) return number_string("nan", 3);
    if (isinf(value)) return value < 0 ? number_string("-inf", 4) : number_string("inf", 3);
    char text[384];
    int places = value != 0 && fabs(value) < 1 ? (int)-log10(fabs(value)) : 0;
    for (;;) {
        int length = snprintf(text, sizeof text, "%.*f", places, value);
        if (length < 0 || (size_t)length >= sizeof text) abort();
        if (fnum(strtod(text, NULL)) == number) return number_string(text, length);
        places++;
    }
}

static inline port string_compare(port left, port right) {
    buf *a = BUFP(left), *b = BUFP(right);
    int result = memcmp(a->d, b->d, a->len < b->len ? a->len : b->len);
    if (!result) result = (a->len > b->len) - (a->len < b->len);
    drop(left);
    drop(right);
    return NUMP((result > 0) - (result < 0));
}

static inline port string_index_byte(port byte, port text) {
    buf *source = BUFP(text);
    i64 value = INT(byte);
    const unsigned char *start = (const unsigned char *)source->d;
    const unsigned char *found = value >= 0 && value <= 255 ? memchr(start, value, source->len) : NULL;
    i64 index = found ? found - start : -1;
    drop(text);
    return NUMP(index);
}

static inline port string_index_slice(port slice, port text) {
    buf *needle = BUFP(slice), *source = BUFP(text);
    const unsigned char *start = (const unsigned char *)source->d;
    i64 index = needle->len ? -1 : 0;
    if (needle->len && needle->len <= source->len) {
        const unsigned char *cursor = start, *end = start + (source->len - needle->len) + 1;
        while ((cursor = memchr(cursor, needle->d[0], end - cursor))) {
            if (!memcmp(cursor, needle->d, needle->len)) {
                index = cursor - start;
                break;
            }
            cursor++;
        }
    }
    drop(slice);
    drop(text);
    return NUMP(index);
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