"""Counterexample-guided search for a(n) at a fixed host size N.

Start from a few targets (K_n anchor, star, path, cycle). Repeatedly: solve the CNF for the current
target subset; if UNSAT, no N-vertex graph contains even that subset, so none is universal (proof
written as LRAT); if SAT, check the host against all targets and add a few it misses.
usage: python3 cegar.py n N [add_per_round] [solver_timeout_s] [seed]
"""
import os, random, subprocess, sys, time
from itertools import combinations, permutations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from encode import encode, load_targets

CADICAL = os.environ.get("CADICAL", "cadical")


def canon(n, adj, verts):
    vs = set(verts)
    deg = {v: len(adj[v] & vs) for v in verts}
    blocks = {}
    for v in verts:
        blocks.setdefault(deg[v], []).append(v)
    keys = sorted(blocks)

    def rec(k):
        if k == len(keys):
            yield ()
            return
        for p in permutations(blocks[keys[k]]):
            for r in rec(k + 1):
                yield p + r
    best = -1
    for p in rec(0):
        code = 0
        for a in range(n):
            for b in range(a + 1, n):
                code = (code << 1) | (p[b] in adj[p[a]])
        best = max(best, code)
    return best


def graph_canon(n, edges):
    adj = {v: set() for v in range(n)}
    for i, j in edges:
        adj[i].add(j); adj[j].add(i)
    return canon(n, adj, tuple(range(n)))


def present(n, N, edges):
    adj = {v: set() for v in range(N)}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    return {canon(n, adj, S) for S in combinations(range(N), n)}


def main():
    n, N = int(sys.argv[1]), int(sys.argv[2])
    add = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    tlim = int(sys.argv[4]) if len(sys.argv) > 4 else 3600
    rnd = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
    allt = load_targets(n)
    key = {graph_canon(n, t): t for t in allt}
    assert len(key) == len(allt)
    full = frozenset(combinations(range(n), 2))
    star = frozenset((0, j) for j in range(1, n))
    path = frozenset((i, i + 1) for i in range(n - 1))
    cyc = path | {(0, n - 1)}
    sub = [t for t in allt if t in (full, star, path, cyc) or graph_canon(n, t) in
           {graph_canon(n, star), graph_canon(n, path), graph_canon(n, cyc)}]
    out = os.path.join(HERE, "cegar"); os.makedirs(out, exist_ok=True)
    base = os.path.join(out, f"c{n}_N{N}")
    log = open(base + ".log", "a")

    def say(msg):
        line = f"[{time.strftime('%H:%M:%S')}] n={n} N={N} {msg}"
        print(line, flush=True); log.write(line + "\n"); log.flush()

    rnd_i = 0
    while True:
        rnd_i += 1
        cnf, E = encode(n, N, True, True, targets=sub)
        with open(base + ".cnf", "w") as f:
            cnf.write(f)
        t0 = time.time()
        r = subprocess.run([CADICAL, "-q", "-t", str(tlim), base + ".cnf"], capture_output=True, text=True)
        dt = time.time() - t0
        if r.returncode == 20:
            say(f"round {rnd_i}: UNSAT with {len(sub)} targets in {dt:.1f}s")
            with open(base + ".targets", "w") as f:
                for t in sub:
                    f.write(" ".join(f"{i}-{j}" for i, j in sorted(t)) + "\n")
            say(f"a({n}) > {N}; target subset saved to {base}.targets")
            return 20
        if r.returncode != 10:
            say(f"round {rnd_i}: UNKNOWN (rc={r.returncode}) with {len(sub)} targets after {dt:.1f}s")
            return 0
        true = set()
        for line in r.stdout.splitlines():
            if line.startswith("v"):
                true |= {int(x) for x in line.split()[1:] if int(x) > 0}
        edges = [uv for uv, var in E.items() if var in true]
        have = present(n, N, edges)
        missing = [key[c] for c in key if c not in have]
        say(f"round {rnd_i}: SAT with {len(sub)} targets in {dt:.1f}s; host misses {len(missing)}")
        if not missing:
            with open(base + ".graph", "w") as f:
                f.write(f"{N} {len(edges)}\n" + "".join(f"{u} {v}\n" for u, v in edges))
            say(f"UNIVERSAL host found: {base}.graph")
            return 10
        sub += rnd.sample(missing, min(add, len(missing)))


if __name__ == "__main__":
    sys.exit(main())
