#!/usr/bin/env python3
"""selftest.py [all7] - tests of the encoder enc15.py (not part of the proof; the Lean proof does not use this program).

Python only:
 1. Chain pairs. For the 15 targets of the proof and for every connected graph on 5 and 6 vertices (with 'all7': also all 853
    on 7 vertices): every witness listed by enc15.chain is an automorphism of the target that fixes 0..i-1 and maps i to j; and
    for random injective maps F exactly one map of the orbit {F o a : a automorphism} satisfies all chain constraints
    F(i) < F(j), namely the lexicographically least one.
 2. Soundness on known universal graphs (witnesses/a6_universal_13.edges, n = 6, all 110 targets; witnesses/a7_universal_17.edges,
    n = 7, the 15 targets). Every (clique, induced star) pair of the host is relabelled into its placement; columns and rows
    are sorted until the lexicographic conditions hold; every target gets its lexicographically least embedding; then the
    assignment e(u,v) := adjacency, m(t,i,u) := (F_t(i) = u) must satisfy every clause, without flags and with lc lr sc.
With CADICAL=/path/to/cadical:
 3. Known terms a(5) = 9 and a(6) = 13 with the flags of the proof (A, C: none; B, D: lc lr sc) and all connected targets:
    n=5: N=8 UNSAT in every placement, N=9 SAT in some;  n=6: N=12 UNSAT, N=13 SAT. Every host found by the solver is checked
    by code/verify.py. A placement that does not fit into N vertices is printed as '-'."""
import sys, os, random, subprocess, tempfile, time
from itertools import combinations
import enc15
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..")
ALLF = ("lc", "lr", "sc")
fails = 0

def report(ok, msg):
    global fails
    fails += not ok
    print(("ok    " if ok else "FAIL  ") + msg, flush=True)

def anchored(t, n): return enc15.is_complete(t, n) or enc15.is_star(t, n)

# ---- 1. chain pairs
def chain_test(name, targets, n, N, rnd, samples=5):
    pairs = orbits = bad = 0
    for t in targets:
        A = enc15.auts(t, n); ch = enc15.chain(t, n)
        adj = lambda a, b: (min(a, b), max(a, b)) in t
        for i, j, w in ch:
            pairs += 1
            bad += not (sorted(w) == list(range(n)) and all(adj(w[a], w[b]) == adj(a, b) for a in range(n) for b in range(a))
                        and all(w[k] == k for k in range(i)) and w[i] == j)
        for _ in range(samples):
            F = rnd.sample(range(N), n); orb = {tuple(F[a[k]] for k in range(n)) for a in A}
            ok = [G for G in orb if all(G[i] < G[j] for i, j, _ in ch)]
            orbits += 1; bad += not (len(orb) == len(A) and len(ok) == 1 and ok[0] == min(orb))
    report(bad == 0, f"chain pairs, {name}: {len(targets)} targets, {pairs} witness automorphisms, {orbits} random orbits, {bad} failures")

# ---- 2. a known universal host satisfies the CNF
def load_host(path):
    with open(path) as f:
        N = int(f.readline().split()[0]); ed = {frozenset(map(int, l.split())) for l in f if l.strip()}
    return N, ed

def placements(n, N, adj):
    """all (clique, centre, leaves) of the host, by placement"""
    found = {}
    cliques = [S for S in combinations(range(N), n) if all(adj(a, b) for a, b in combinations(S, 2))]
    for c in range(N):
        for lv in combinations([v for v in range(N) if v != c and adj(c, v)], n - 1):
            if any(adj(a, b) for a, b in combinations(lv, 2)): continue
            for S in cliques:
                i = len(set(lv) & set(S)); assert i <= 1
                found.setdefault(("B" if i else "A") if c in S else ("D" if i else "C"), []).append((S, c, lv))
    return found

def least_embedding(t, n, N, adj):
    """lexicographically least induced embedding of t (depth-first, images tried in ascending order)"""
    tadj = [[(min(i, j), max(i, j)) in t for j in range(n)] for i in range(n)]; F = []
    def rec(i):
        if i == n: return True
        for u in range(N):
            if u not in F and all(adj(F[j], u) == tadj[j][i] for j in range(i)):
                F.append(u)
                if rec(i + 1): return True
                F.pop()
        return False
    return F if rec(0) else None

def host_test(name, n, path, targets, per_placement=3):
    N, ed = load_host(path); hadj = lambda a, b: frozenset((a, b)) in ed
    T = [t for t in targets if not anchored(t, n)]
    found = placements(n, N, hadj)
    report(bool(found), f"{name}: N={N}, (clique, star) pairs per placement {dict(sorted((k, len(v)) for k, v in found.items()))}")
    for case, items in sorted(found.items()):
        fixed, free, blocks, cc, ll = enc15.layout(n, N, case)
        for flags in ((), ALLF):
            nv, cl = enc15.encode(n, N, case, T, flags); good = 0
            for S, c, lv in items[:per_placement]:
                li = [v for v in lv if v in S]; lo = [v for v in lv if v not in S]
                fx = ([c] if c in S else []) + li; rows = [a for a in S if a not in fx]
                bl = [[v for v in range(N) if v not in S and v not in lo and v != c]] + ([[c]] if c not in S else []) + [lo]
                bl = [b for b in bl if b]                         # block order of enc15: others, centre, leaves
                while flags:                                      # sort columns inside blocks and free rows until nothing changes
                    b2 = [sorted(b, key=lambda v: [hadj(a, v) for a in fx + rows]) for b in bl]
                    r2 = sorted(rows, key=lambda a: [hadj(a, v) for b in b2 for v in b])
                    if b2 == bl and r2 == rows: break
                    bl, rows = b2, r2
                old = dict(zip(fixed + free, fx + rows)); old.update(zip([v for b in blocks for v in b], [v for b in bl for v in b]))
                assert sorted(old) == list(range(N)) and sorted(old.values()) == list(range(N))
                adj = lambda u, v: hadj(old[u], old[v])           # the relabelled host
                true = {N * u + v + 1 for u, v in combinations(range(N), 2) if adj(u, v)}
                for ti, t in enumerate(T):
                    F = least_embedding(t, n, N, adj)
                    if F is None: break
                    true |= {N * N + (n * ti + i) * N + F[i] + 1 for i in range(n)}
                else:
                    good += all(any((l > 0) == (abs(l) in true) for l in c2) for c2 in cl)
            k = min(per_placement, len(items))
            report(good == k, f"{name}: placement {case}, flags {' '.join(flags) or '(none)'}: {good} of {k} relabelled hosts satisfy all {len(cl)} clauses")

# ---- 3. known terms, with a SAT solver
def solve(cadical, nv, cl, tmp):
    enc15.write(nv, cl, tmp)
    r = subprocess.run([cadical, "-q", tmp], capture_output=True, text=True)
    return r.returncode, {int(x) for l in r.stdout.splitlines() if l[:1] == "v" for x in l[1:].split()}

def known_terms(cadical, tmpdir):
    tmp = os.path.join(tmpdir, "t.cnf"); gf = os.path.join(tmpdir, "host.graph")
    for n, N, want in ((5, 8, "UNSAT"), (5, 9, "SAT"), (6, 12, "UNSAT"), (6, 13, "SAT")):
        T = enc15.load_all(n); res = []; hosts_ok = True; t0 = time.time()
        for case in "ABCD":
            r = enc15.encode(n, N, case, T, enc15.PROOF_FLAGS[case])
            if r is None: res.append("-"); continue
            rc, tr = solve(cadical, r[0], r[1], tmp)
            res.append({10: "SAT", 20: "UNSAT"}.get(rc, f"UNKNOWN({rc})"))
            if rc == 10:
                ed = [(u, v) for u, v in combinations(range(N), 2) if N * u + v + 1 in tr]
                with open(gf, "w") as f: f.write(f"{N} {len(ed)}\n" + "".join(f"{u} {v}\n" for u, v in ed))
                v = subprocess.run([sys.executable, "-I", os.path.join(HERE, "..", "verify.py"), str(n), gf], capture_output=True, text=True)
                hosts_ok &= v.returncode == 0 and v.stdout.split()[-1] == "UNIVERSAL"
        got = "SAT" if "SAT" in res else "UNSAT" if all(x in ("UNSAT", "-") for x in res) else "UNKNOWN"
        report(got == want and hosts_ok, f"n={n} N={N}: A B C D = {' '.join(res)} -> {got}, expected {want}"
               + (", hosts found are universal (verify.py)" if got == "SAT" and hosts_ok else "") + f"  [{time.time() - t0:.0f} s]")

if __name__ == "__main__":
    rnd = random.Random(7)
    T15 = enc15.read_targets(enc15.TARGETS15)
    report(len(T15) == 17 and enc15.is_complete(T15[0], 7) and enc15.is_star(T15[1], 7) and not any(anchored(t, 7) for t in T15[2:])
           and len(set(T15)) == 17, "targets15.txt: K_7, K_{1,6} and 15 further graphs")
    print("-- chain pairs (Python only)")
    chain_test("the 15 targets of the proof", T15[2:], 7, 15, rnd)
    for n in (5, 6): chain_test(f"all connected graphs on {n} vertices", enc15.load_all(n), n, 2 * n + 1, rnd)
    if "all7" in sys.argv: chain_test("all connected graphs on 7 vertices", enc15.load_all(7), 7, 17, rnd)
    print("-- known universal graphs satisfy the encoding (Python only)")
    host_test("a6_universal_13", 6, os.path.join(ROOT, "witnesses", "a6_universal_13.edges"), enc15.load_all(6))
    host_test("a7_universal_17", 7, os.path.join(ROOT, "witnesses", "a7_universal_17.edges"), T15)
    cadical = os.environ.get("CADICAL")
    if cadical:
        print("-- known terms a(5) = 9, a(6) = 13 with the flags of the proof (CaDiCaL)")
        with tempfile.TemporaryDirectory() as d: known_terms(cadical, d)
    else:
        print("-- solver part skipped: set CADICAL to re-derive a(5) = 9 and a(6) = 13 with this encoder")
    print("selftest:", "all tests passed" if not fails else f"{fails} FAILED")
    sys.exit(1 if fails else 0)
