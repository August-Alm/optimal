static u64 definitions;
static int profiling;

static void prepare_demand(u64 count) {
    free(local.links);
    free(local.identity);
    free(local.waiting);
    local.links = calloc(pine_cap / 2, sizeof *local.links);
    local.identity = calloc(pine_cap / 2, sizeof *local.identity);
    local.waiting = malloc(pine_cap / 2 * sizeof *local.waiting);
    free(local.expansions);
    local.expansions = calloc(count, sizeof *local.expansions);
    if (!local.links || !local.identity || !local.waiting || !local.expansions) die("demand allocation failed");
    local.depth = local.labels = 0;
    local.direct_calls = local.skipped_binders = local.tail_reuses = local.packed_calls = 0;
    local.epoch = 0;
    memset(local.class_epoch, 0, sizeof local.class_epoch);
    memset(local.instances, 0, sizeof local.instances);
    memset(local.crossings, 0, sizeof local.crossings);
}

static inline void record(port agent, port other) {
    if (RAW(agent) >= CON) local.links[agent >> 17] = (pair){agent, other};
}

static inline void push(port left, port right) {
    if (TAG(left) == ERA) drop(right);
    if (TAG(right) == ERA) drop(left);
    record(left, right);
    record(right, left);
}

static inline int positive_aux(port agent, int second) {
    switch (RAW(agent)) {
    case LAM: return !second;
    case APP: case OPR: case CASE: return second;
    case DUP: case SELECT: return 1;
    default: return 0;
    }
}

static inline port relocate_agent(port agent, u64 slot, int positive) {
    if (TAG(agent) == DUP || RAW(agent) == OPR)
        local.identity[slot >> 1] = local.identity[agent >> 17];
    u64 tag = RAW(agent);
    if (tag == DUP || tag == SUP) tag = positive ? SUP : DUP;
    else if (tag == APP || tag == LAM) tag = positive ? LAM : APP;
    else if (tag == PAIR || tag == SELECT) tag = positive ? PAIR : SELECT;
    return (KIND(agent) & ~15ull) | tag | slot << 16;
}

static inline __attribute__((always_inline)) pair demand(u64 root, int parallel) {
    port agent = local.depth ? local.waiting[--local.depth] : 0;
    port other = agent ? local.links[agent >> 17].b : local.mem[root];
    while (TAG(other) == VAR) {
        if (parallel == 1 && local.budget > 1 && TAG(agent) == OPR) {
            if (shared_mode) shared_offer(agent);
            else offer(agent);
            if (local.blocked) {
                if (local.depth == pine_cap / 2) die("demand: path overflow");
                local.waiting[local.depth++] = agent;
                return (pair){0, 0};
            }
            agent = local.links[agent >> 17].a;
            other = local.links[agent >> 17].b;
            if (TAG(other) != VAR) break;
        }
        if (parallel == 2 && !piping && TAG(agent) == OPR && KIND(agent) >> 4 < SWI &&
            TAG(local.mem[agent >> 16]) == VAR && lane_offer(agent, other)) {
            if (local.await_child) {
                local.waiting[local.depth++] = agent;
                return (pair){0, 0};
            }
            agent = local.links[agent >> 17].a;
            other = local.links[agent >> 17].b;
        }
        int key = parallel == 2 ? frozen(other >> 17) : 0;
        if (key) {
            int result = demand_fan(other, key);
            if (!result) {
                if (local.await_fan && agent) local.waiting[local.depth++] = agent;
                return (pair){0, 0};
            }
            if (result == 2) {
                other = agent ? local.links[agent >> 17].b : local.mem[root];
                continue;
            }
        }
        if (local.depth == pine_cap / 2) die("demand: path overflow");
        if (agent) local.waiting[local.depth++] = agent;
        pair link = local.links[other >> 17];
        if (!link.a) {
            if (parallel != 2 || !piping) local.depth = 0;
            return (pair){0, 0};
        }
        agent = link.a;
        other = link.b;
    }
    return (pair){agent ? agent : root << 16, other};
}

static void profile_fan(port fan, port other) {
    if (TAG(fan) == DUP) local.crossings[KIND(fan) >> 4][TAG(other) - CON]++;
}

static void report_demand(void) {
    if (!profiling) return;
    u64 fresh = 0;
    for (unsigned site = 0; site < 4096; site++) fresh += local.instances[site];
    fprintf(stderr, "slots=%llu fresh=%llu\n", (unsigned long long)local.top, (unsigned long long)fresh);
    fprintf(stderr, "collections=%llu reclaimed=%llu nodes\n",
            (unsigned long long)local.collections, (unsigned long long)local.reclaimed);
    fprintf(stderr, "direct_calls=%llu skipped_binders=%llu tail_reuses=%llu packed_calls=%llu\n",
            (unsigned long long)local.direct_calls, (unsigned long long)local.skipped_binders,
            (unsigned long long)local.tail_reuses, (unsigned long long)local.packed_calls);
    for (u64 key = 0; key < definitions; key++)
        fprintf(stderr, "def %u: %llu expansions\n", (unsigned)key, (unsigned long long)local.expansions[key]);
    for (unsigned site = 0; site < 4096; site++) {
        if (!local.instances[site]) continue;
        fprintf(stderr, "fan %u: %llu fresh, CON=%llu DUP=%llu OPR=%llu\n", site,
                (unsigned long long)local.instances[site], (unsigned long long)local.crossings[site][0],
                (unsigned long long)local.crossings[site][1], (unsigned long long)local.crossings[site][2]);
    }
}