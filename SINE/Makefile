CFLAGS = -O3 -std=gnu11 -Wall -Wextra -pthread
EXTENSIONS ?= ../runtime/operators.h ../runtime/operators.def ../runtime/io.h
ifneq ($(EXTENSIONS),)
CPPFLAGS += -I$(dir $(firstword $(EXTENSIONS))) -DSINE_EXTENSIONS='"$(notdir $(firstword $(EXTENSIONS)))"'
endif

all: sine test

sine: main.c sine.c sine.h sine_ops.h scheduler.h parallel.h $(EXTENSIONS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ main.c sine.c -lm

test: test.c sine.c sine.h sine_ops.h scheduler.h parallel.h $(EXTENSIONS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ test.c sine.c -lm

clean:
	rm -f sine test
