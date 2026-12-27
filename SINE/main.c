#include "sine.h"
#include <stdlib.h>
#include <time.h>

int main(int argc, char **argv) {
    FILE *f = argc > 1 ? fopen(argv[1], "rb") : 0;
    if (!f) return fprintf(stderr, "usage: sine image [-s]\n"), 1;
    fseek(f, 0, SEEK_END);
    size_t n = ftell(f);
    rewind(f);
    port *im = malloc(n);
    if (fread(im, 1, n, f) != n) return 1;
    sine_load(im);
    free(im);
    struct timespec start, finish;
    clock_gettime(CLOCK_MONOTONIC, &start);
    port result = sine_run();
    clock_gettime(CLOCK_MONOTONIC, &finish);
    if (result != TOK) {
        sine_show(stdout, result);
        putchar('\n');
    }
    double s = finish.tv_sec - start.tv_sec + (finish.tv_nsec - start.tv_nsec) / 1e9;
    if (argc > 2)
        fprintf(stderr, "%llu interactions, %.3f s, %.0f M/s\n",
                (long long)sine_itrs, s, s > 0 ? sine_itrs / s / 1e6 : 0.0);
}
