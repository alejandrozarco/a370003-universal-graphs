/* Weighted variant (ls_w): uncovered classes gain weight when the search stalls.
 * Simulated annealing for induced-universal graphs: find a graph on N vertices containing every
 * connected k-vertex graph (k <= 7) as an induced subgraph.
 * usage: ./ls k N seed seconds [outfile]
 * Score = number of connected classes present. Moves are single edge flips; only the C(N-2,k-2)
 * subsets containing both endpoints are recomputed. Exits 0 and writes the graph when complete.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>

static int K, N;
static int P;                  /* pairs in a k-set */
static int pidx[8][8];         /* bit position of pair (a,b) within a k-subset code */
static int16_t *cls;           /* class id of each labelled k-vertex graph code, -1 if disconnected */
static int ncls;

static uint64_t rng = 88172645463325252ULL;
static inline uint64_t xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline double ur(void) { return (xr() >> 11) * (1.0 / 9007199254740992.0); }

static int connected_code(int code) {
    int seen = 1, changed = 1;
    while (changed) {
        changed = 0;
        for (int a = 0; a < K; a++) if (seen >> a & 1)
            for (int b = 0; b < K; b++) if (!(seen >> b & 1) && a != b) {
                int x = a < b ? a : b, y = a < b ? b : a;
                if (code >> pidx[x][y] & 1) { seen |= 1 << b; changed = 1; }
            }
    }
    return seen == (1 << K) - 1;
}

static void build_classes(void) {
    int total = 1 << P;
    cls = malloc(sizeof(int16_t) * total);
    for (int c = 0; c < total; c++) cls[c] = -2;
    int perm[8];
    int nperm = 1; for (int i = 2; i <= K; i++) nperm *= i;
    int (*perms)[8] = malloc(sizeof(int[8]) * nperm);
    for (int i = 0; i < K; i++) perm[i] = i;
    for (int p = 0; p < nperm; p++) {          /* next_permutation */
        memcpy(perms[p], perm, sizeof perm);
        int i = K - 2; while (i >= 0 && perm[i] > perm[i + 1]) i--;
        if (i < 0) break;
        int j = K - 1; while (perm[j] < perm[i]) j--;
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        for (int a = i + 1, b = K - 1; a < b; a++, b--) { t = perm[a]; perm[a] = perm[b]; perm[b] = t; }
    }
    ncls = 0;
    for (int c = 0; c < total; c++) {
        if (cls[c] != -2) continue;
        int id = connected_code(c) ? ncls++ : -1;
        for (int p = 0; p < nperm; p++) {
            int d = 0;
            for (int a = 0; a < K; a++) for (int b = a + 1; b < K; b++) if (c >> pidx[a][b] & 1) {
                int x = perms[p][a], y = perms[p][b];
                if (x > y) { int t = x; x = y; y = t; }
                d |= 1 << pidx[x][y];
            }
            cls[d] = (int16_t)id;
        }
    }
    free(perms);
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: ls k N seed seconds [out]\n"); return 2; }
    K = atoi(argv[1]); N = atoi(argv[2]); rng ^= (uint64_t)atoll(argv[3]) * 0x9E3779B97F4A7C15ULL;
    double limit = atof(argv[4]);
    const char *out = argc > 5 ? argv[5] : NULL;
    P = K * (K - 1) / 2;
    { int q = 0; for (int a = 0; a < K; a++) for (int b = a + 1; b < K; b++) pidx[a][b] = q++; }
    build_classes();

    /* enumerate k-subsets */
    int nsub = 0, cap = 1 << 20;
    uint8_t (*sub)[8] = malloc(sizeof(uint8_t[8]) * cap);
    int idx[8];
    for (int i = 0; i < K; i++) idx[i] = i;
    for (;;) {
        for (int i = 0; i < K; i++) sub[nsub][i] = (uint8_t)idx[i];
        nsub++;
        int i = K - 1; while (i >= 0 && idx[i] == N - K + i) i--;
        if (i < 0) break;
        idx[i]++; for (int j = i + 1; j < K; j++) idx[j] = idx[j - 1] + 1;
    }
    /* per edge: list of (subset, bit) */
    int ne = N * (N - 1) / 2;
    int eid[32][32]; { int q = 0; for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) eid[u][v] = eid[v][u] = q++; }
    int per = 0; { /* C(N-2,K-2) */ double c = 1; for (int i = 0; i < K - 2; i++) c = c * (N - 2 - i) / (i + 1); per = (int)(c + 0.5); }
    int *esub = malloc(sizeof(int) * ne * per), *ebit = malloc(sizeof(int) * ne * per), *efill = calloc(ne, sizeof(int));
    for (int s = 0; s < nsub; s++)
        for (int a = 0; a < K; a++) for (int b = a + 1; b < K; b++) {
            int e = eid[sub[s][a]][sub[s][b]];
            esub[e * per + efill[e]] = s; ebit[e * per + efill[e]] = pidx[a][b]; efill[e]++;
        }
    int *code = calloc(nsub, sizeof(int));
    int *cnt = calloc(ncls, sizeof(int));
    long *w = malloc(sizeof(long) * ncls); for (int c = 0; c < ncls; c++) w[c] = 1;
    unsigned char adj[32][32]; memset(adj, 0, sizeof adj);

    /* random start, density 1/2 */
    for (int u = 0; u < N; u++) for (int v = u + 1; v < N; v++) if (xr() & 1) {
        adj[u][v] = adj[v][u] = 1; int e = eid[u][v];
        for (int q = 0; q < per; q++) code[esub[e * per + q]] |= 1 << ebit[e * per + q];
    }
    int score = 0;
    for (int s = 0; s < nsub; s++) { int c = cls[code[s]]; if (c >= 0 && cnt[c]++ == 0) score++; }

    int best = score; clock_t t0 = clock(); long it = 0, lastimp = 0;
    double T = argc > 6 ? atof(argv[6]) : 0.6;
    long stall = argc > 7 ? atol(argv[7]) : 20000;
    while (score < ncls) {
        double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
        if (el > limit) break;
        if (it - lastimp > stall) {                       /* bump weights of uncovered classes */
            for (int c = 0; c < ncls; c++) if (cnt[c] == 0) w[c]++;
            lastimp = it;
        }
        int u = xr() % N, v = xr() % N; if (u == v) { it++; continue; }
        int e = eid[u][v], d = 0; long wd = 0;
        for (int q = 0; q < per; q++) {
            int s = esub[e * per + q];
            int c = cls[code[s]]; if (c >= 0 && --cnt[c] == 0) { d--; wd -= w[c]; }
            code[s] ^= 1 << ebit[e * per + q];
            c = cls[code[s]]; if (c >= 0 && cnt[c]++ == 0) { d++; wd += w[c]; }
        }
        if (wd >= 0 || ur() < exp(wd / T)) {
            score += d; adj[u][v] ^= 1; adj[v][u] ^= 1;
            if (score > best) lastimp = it;
            if (score > best) { best = score; fprintf(stderr, "N=%d t=%.0fs it=%ld best=%d/%d\n", N, el, it, best, ncls); }
        } else {
            for (int q = 0; q < per; q++) {
                int s = esub[e * per + q];
                int c = cls[code[s]]; if (c >= 0) --cnt[c];
                code[s] ^= 1 << ebit[e * per + q];
                c = cls[code[s]]; if (c >= 0) cnt[c]++;
            }
        }
        it++;
    }
    printf("k=%d N=%d classes=%d best=%d iterations=%ld\n", K, N, ncls, best, it);
    if (score == ncls && out) {
        FILE *f = fopen(out, "w");
        int m = 0; for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) m += adj[a][b];
        fprintf(f, "%d %d\n", N, m);
        for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (adj[a][b]) fprintf(f, "%d %d\n", a, b);
        fclose(f);
        printf("FOUND -> %s\n", out);
        return 0;
    }
    return 1;
}
