static u64 definitions;
static int profiling;

static void prepare_demand(u64 count) {
    free(local.links);
    free(local.identity);
    free(local.waiting);
    local.links = calloc(sine_cap / 2, sizeof *local.links);
    local.identity = calloc(sine_cap / 2, sizeof *local.identity);
    local.waiting = malloc(sine_cap / 2 * sizeof *local.waiting);
    free(local.expansions);
    local.expansions = calloc(count, sizeof *local.expansions);
    if (!local.links || !local.identity || !local.waiting || !local.expansions) die("demand allocation failed");
    local.depth = local.labels = 0;
    local.epoch = 0;
    memset(local.class_epoch, 0, sizeof local.class_epoch);
    memset(local.instances, 0, sizeof local.instances);
    memset(local.crossings, 0, sizeof local.crossings);
}

static inline void record(port agent, port other) {
    if (TAG(agent) >= CON) local.links[agent >> 17] = (pair){agent, other};
}

static inline void push(port left, port right) {
    if (TAG(left) == ERA) drop(right);
    if (TAG(right) == ERA) drop(left);
    record(left, right);
    record(right, left);
}

static inline port relocate_agent(port agent, u64 slot) {
    if (TAG(agent) == DUP) local.identity[slot >> 1] = local.identity[agent >> 17];
    return KIND(agent) | slot << 16;
}

static inline __attribute__((always_inline)) pair demand(u64 root, int parallel) {
    port agent = local.depth ? local.waiting[--local.depth] : 0;
    port other = agent ? local.links[agent >> 17].b : local.mem[root];
    while (TAG(other) == VAR) {
        if (parallel && local.budget > 1 && TAG(agent) == OPR) {
            offer(agent);
            if (local.blocked) {
                if (local.depth == sine_cap / 2) die("demand: path overflow");
                local.waiting[local.depth++] = agent;
                return (pair){0, 0};
            }
            agent = local.links[agent >> 17].a;
            other = local.links[agent >> 17].b;
            if (TAG(other) != VAR) break;
        }
        if (local.depth == sine_cap / 2) die("demand: path overflow");
        if (agent) local.waiting[local.depth++] = agent;
        pair link = local.links[other >> 17];
        if (!link.a) {
            local.depth = 0;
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
    for (u64 key = 0; key < definitions; key++)
        fprintf(stderr, "def %u: %llu expansions\n", (unsigned)key, (unsigned long long)local.expansions[key]);
    for (unsigned site = 0; site < 4096; site++) {
        if (!local.instances[site]) continue;
        fprintf(stderr, "fan %u: %llu fresh, CON=%llu DUP=%llu OPR=%llu\n", site,
                (unsigned long long)local.instances[site], (unsigned long long)local.crossings[site][0],
                (unsigned long long)local.crossings[site][1], (unsigned long long)local.crossings[site][2]);
    }
}