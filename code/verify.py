"""Independent checker: does graph H contain every connected n-vertex graph as an induced subgraph?

Shares no code with the encoder. Reads H as lines "u v" (one edge per line, vertices 0..N-1,
first line "N <count>"). Computes a canonical form for every connected induced n-subgraph and
counts distinct classes; compare against the known number of connected graphs
(OEIS A001349: 1, 1, 2, 6, 21, 112, 853).
"""
import sys
from itertools import combinations, permutations

A001349 = {1: 1, 2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853}


def orders(verts, adj):
    """Vertex orders sorted by induced degree, permuting freely within equal-degree blocks.

    Isomorphisms preserve degrees, so the maximum code over these orders is a canonical form.
    """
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
            for rest in rec(k + 1):
                yield p + rest
    return rec(0)


def canon(n, adj, verts):
    best = None
    for p in orders(verts, adj):
        code = 0
        for a in range(n):
            for b in range(a + 1, n):
                code = (code << 1) | (p[b] in adj[p[a]])
        if best is None or code > best:
            best = code
    return best


def is_connected(adj, verts):
    vs = set(verts)
    seen, stack = {verts[0]}, [verts[0]]
    while stack:
        x = stack.pop()
        for y in adj[x] & vs:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(vs)


def check(n, N, edges):
    adj = {v: set() for v in range(N)}
    for u, v in edges:
        assert u != v and 0 <= u < N and 0 <= v < N
        adj[u].add(v)
        adj[v].add(u)
    found = set()
    for S in combinations(range(N), n):
        if is_connected(adj, S):
            found.add(canon(n, adj, S))
    return len(found)


def load(path):
    with open(path) as f:
        N = int(f.readline().split()[0])
        edges = [tuple(map(int, l.split())) for l in f if l.strip()]
    return N, edges


if __name__ == "__main__":
    n = int(sys.argv[1])
    N, edges = load(sys.argv[2])
    k = check(n, N, edges)
    print(f"N={N} edges={len(edges)}: {k} distinct connected induced {n}-vertex graphs; need {A001349[n]}")
    print("UNIVERSAL" if k == A001349[n] else "NOT UNIVERSAL")
    sys.exit(0 if k == A001349[n] else 1)
