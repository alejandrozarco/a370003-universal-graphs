"""Small-graph utilities: enumerate connected n-vertex graphs up to isomorphism.

A graph on n vertices is a frozenset of edges (i, j) with i < j.
"""
from itertools import combinations, permutations


def pairs(n):
    return list(combinations(range(n), 2))


def connected(n, edges):
    adj = {v: set() for v in range(n)}
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    seen, stack = {0}, [0]
    while stack:
        v = stack.pop()
        for w in adj[v] - seen:
            seen.add(w)
            stack.append(w)
    return len(seen) == n


def relabel(edges, p):
    return frozenset(tuple(sorted((p[i], p[j]))) for i, j in edges)


def connected_classes(n):
    """One representative edge set per isomorphism class of connected n-vertex graphs.

    Orbit marking: each unseen labelled graph spawns its full orbit under S_n.
    """
    P = pairs(n)
    perms = list(permutations(range(n)))
    seen = set()
    reps = []
    for mask in range(1 << len(P)):
        g = frozenset(P[b] for b in range(len(P)) if mask >> b & 1)
        if g in seen:
            continue
        orbit = {relabel(g, p) for p in perms}
        seen |= orbit
        if n == 1 or connected(n, g):
            reps.append(g)
    return reps


if __name__ == "__main__":
    for n in range(1, 7):
        print(n, len(connected_classes(n)))
