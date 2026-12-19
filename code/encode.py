"""CNF for: does a graph H on N vertices contain every connected n-vertex graph as an induced subgraph?

Variables
  e(u,v), u<v in [N]          : edge of H
  m(t,i,u)                    : vertex i of target t is mapped to vertex u of H
Constraints
  each target vertex maps to exactly one host vertex; the map is injective;
  for target pair i<j mapped to u,v: e(u,v) holds iff ij is an edge of the target.
Symmetry breaking (both sound: any universal H can be relabelled to satisfy them)
  1. K_n is a target, so relabel H so that one copy of K_n sits on vertices 0..n-1.
     Its edges are fixed true and it needs no embedding variables.
  2. Vertices n..N-1 can be permuted freely without disturbing (1). Sort them so that their
     adjacency vectors to the anchor 0..n-1 are lexicographically non-decreasing.
"""
import sys
from itertools import combinations
from graphs import connected_classes


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.clauses.append(c)

    def write(self, f):
        f.write(f"p cnf {self.nv} {len(self.clauses)}\n")
        for c in self.clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


def load_targets(n):
    import os
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"targets{n}.txt")
    if os.path.exists(path):
        with open(path) as f:
            return [frozenset(tuple(map(int, e.split("-"))) for e in line.split())
                    for line in f]
    return connected_classes(n)


def encode(n, N, lex=True, anchor=True, targets=None):
    targets = load_targets(n) if targets is None else list(targets)
    full = frozenset(combinations(range(n), 2))
    assert full in targets
    if not anchor:
        lex = False
        full = None
    cnf = CNF()
    E = {}
    for u, v in combinations(range(N), 2):
        E[u, v] = cnf.new()

    def e(u, v):
        return E[min(u, v), max(u, v)]

    # 1. anchor K_n on 0..n-1
    if anchor:
        for u, v in combinations(range(n), 2):
            cnf.add([e(u, v)])

    # embeddings of every other target
    for t in targets:
        if t == full:
            continue
        m = [[cnf.new() for _ in range(N)] for _ in range(n)]
        for i in range(n):
            cnf.add(m[i][:])                                   # at least one image
            for u, w in combinations(range(N), 2):
                cnf.add([-m[i][u], -m[i][w]])                  # at most one image
        for u in range(N):
            for i, j in combinations(range(n), 2):
                cnf.add([-m[i][u], -m[j][u]])                  # injective
        for i, j in combinations(range(n), 2):
            want = (i, j) in t
            for u in range(N):
                for v in range(N):
                    if u == v:
                        continue
                    cnf.add([-m[i][u], -m[j][v], e(u, v) if want else -e(u, v)])

    # 2. lex order of outside vertices by adjacency to the anchor
    if lex:
        for v in range(n, N - 1):
            x = [e(a, v) for a in range(n)]
            y = [e(a, v + 1) for a in range(n)]
            eq = None  # None means "true" (all previous positions equal)
            for k in range(n):
                g = [] if eq is None else [-eq]
                cnf.add(g + [-x[k], y[k]])                     # x_k <= y_k while equal so far
                if k < n - 1:
                    nxt = cnf.new()
                    cnf.add(g + [nxt, x[k], y[k]])
                    cnf.add(g + [nxt, -x[k], -y[k]])
                    eq = nxt
    return cnf, E


if __name__ == "__main__":
    n, N, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    lex = "--nolex" not in sys.argv
    anchor = "--plain" not in sys.argv
    targets = None
    if "--targets" in sys.argv:  # encode only the targets listed in a file (one "u-v u-v ..." line each)
        with open(sys.argv[sys.argv.index("--targets") + 1]) as f:
            targets = [frozenset(tuple(map(int, e.split("-"))) for e in line.split())
                       for line in f if line.strip()]
    cnf, E = encode(n, N, lex, anchor, targets=targets)
    with open(out, "w") as f:
        cnf.write(f)
    with open(out + ".edges", "w") as f:
        for (u, v), var in sorted(E.items()):
            f.write(f"{u} {v} {var}\n")
    print(f"n={n} N={N} targets={len(targets) if targets else 'all'} vars={cnf.nv} clauses={len(cnf.clauses)} lex={lex and anchor} anchor={anchor}")
