static pair *links;
static port *waiting;
static u64 *identity, depth, labels, instances[4096], crossings[4096][3];
static u64 class_id[4096], class_epoch[4096], epoch;
static u64 *expansions, definitions;
static int profiling;

static void prepare_demand(u64 count) {
    profiling = getenv("SINE_PROFILE") != NULL;
    free(links);
    free(identity);
    free(waiting);
    links = calloc(sine_cap / 2, sizeof *links);
    identity = calloc(sine_cap / 2, sizeof *identity);
    waiting = malloc(sine_cap / 2 * sizeof *waiting);
    definitions = count;
    free(expansions);
    expansions = calloc(count, sizeof *expansions);
    if (!links || !identity || !waiting || !expansions) die("demand allocation failed");
    depth = labels = 0;
    epoch = 0;
    memset(class_epoch, 0, sizeof class_epoch);
    memset(instances, 0, sizeof instances);
    memset(crossings, 0, sizeof crossings);
}

static inline void record(port agent, port other) {
    if (TAG(agent) >= CON) links[agent >> 17] = (pair){agent, other};
}

static inline void push(port left, port right) {
    if (TAG(left) == ERA) drop(right);
    if (TAG(right) == ERA) drop(left);
    record(left, right);
    record(right, left);
}

static inline port relocate_agent(port agent, u64 slot) {
    if (TAG(agent) == DUP) identity[slot >> 1] = identity[agent >> 17];
    return KIND(agent) | slot << 16;
}

static pair demand(u64 root) {
    port agent = depth ? waiting[--depth] : 0;
    port other = agent ? links[agent >> 17].b : mem[root];
    while (TAG(other) == VAR) {
        if (depth == sine_cap / 2) die("demand: path overflow");
        if (agent) waiting[depth++] = agent;
        pair link = links[other >> 17];
        if (!link.a) {
            depth = 0;
            return (pair){0, 0};
        }
        agent = link.a;
        other = link.b;
    }
    return (pair){agent ? agent : root << 16, other};
}

static void profile_fan(port fan, port other) {
    if (TAG(fan) == DUP) crossings[KIND(fan) >> 4][TAG(other) - CON]++;
}

static void report_demand(void) {
    if (!profiling) return;
    fprintf(stderr, "slots=%llu fresh=%llu\n", (unsigned long long)top, (unsigned long long)labels);
        fprintf(stderr, "collections=%llu reclaimed=%llu nodes\n",
            (unsigned long long)collections, (unsigned long long)reclaimed);
    for (u64 key = 0; key < definitions; key++)
        fprintf(stderr, "def %u: %llu expansions\n", (unsigned)key, (unsigned long long)expansions[key]);
    for (unsigned site = 0; site < 4096; site++) {
        if (!instances[site]) continue;
        fprintf(stderr, "fan %u: %llu fresh, CON=%llu DUP=%llu OPR=%llu\n", site,
                (unsigned long long)instances[site], (unsigned long long)crossings[site][0],
                (unsigned long long)crossings[site][1], (unsigned long long)crossings[site][2]);
    }
}