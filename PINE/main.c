#include "pine.h"
#include <stdlib.h>
#include <time.h>

int main(int argc, char **argv) {
    FILE *f = argc > 1 ? fopen(argv[1], "rb") : 0;
    if (!f) return fprintf(stderr, "usage: pine image [-s] [--] [args...]\n"), 1;
    fseek(f, 0, SEEK_END);
    size_t n = ftell(f);
    rewind(f);
    port *im = malloc(n);
    if (fread(im, 1, n, f) != n) return 1;
    pine_load(im);
    free(im);
    int timing = pine_options(argc - 2, argv + 2);
    struct timespec start, finish;
    clock_gettime(CLOCK_MONOTONIC, &start);
    port result = pine_run();
    clock_gettime(CLOCK_MONOTONIC, &finish);
    if (result != TOK) {
        pine_show(stdout, result);
        putchar('\n');
    }
    double s = finish.tv_sec - start.tv_sec + (finish.tv_nsec - start.tv_nsec) / 1e9;
    if (timing)
        fprintf(stderr, "%llu interactions, %.3f s, %.0f M/s\n",
                (long long)pine_itrs, s, s > 0 ? pine_itrs / s / 1e6 : 0.0);
}
