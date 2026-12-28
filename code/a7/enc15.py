#!/usr/bin/env python3
"""enc15.py - reference encoder for the placement CNFs of the a(7) >= 16 proof (OEIS A370003). No auxiliary variables.

usage: enc15.py proof OUTDIR                                          (the four CNFs of the proof: OUTDIR/{A,B,C,D}.cnf)
       enc15.py n N CASE TARGETFILE|all OUT.cnf [lc] [lr] [sc]        (general form; the proof uses n=7, N=15, targets15.txt,
                                                                       A, C: no flag;  B, D: lc lr sc)
       enc15.py spec n N TARGETFILE|all OUT.json                      (targets, chain pairs with witness automorphisms, layouts)

This docstring is the specification of the CNFs. The Lean proof (lean7/Enc.lean) defines the same four CNFs independently
and does not trust this program; lean7/cnf.sha256 records that both produce the same bytes.

Host H on vertices 0..N-1, targets T_0..T_{k-1} = the lines of TARGETFILE except K_n and the star K_{1,n-1} (which are anchored).
Variables (0-based index x; DIMACS variable x+1), exactly the scheme of the a(6) Lean proof:
  eVar(u,v) = N*min(u,v) + max(u,v)                      edge uv of H (only u != v is used)
  mVar(t,i,u) = N*N + (n*t + i)*N + u                    vertex i of T_t is mapped to host vertex u
Layout of placement CASE. Outside vertices n..N-1 are labelled: "others" first, then the centre (if outside), then the outside leaves.
  o = number of others = N-n-(n-1) [A], N-n-(n-2) [B], N-n-n [C], N-n-(n-1) [D]
  A: centre 0;    leaves n+o..N-1;        fixed rows [0];   blocks [n..n+o-1], [n+o..N-1]
  B: centre 0;    leaves 1, n+o..N-1;     fixed rows [0,1]; blocks [n..n+o-1], [n+o..N-1]
  C: centre n+o;  leaves n+o+1..N-1;      fixed rows [];    blocks [n..n+o-1], [n+o], [n+o+1..N-1]
  D: centre n+o;  leaves 0, n+o+1..N-1;   fixed rows [0];   blocks [n..n+o-1], [n+o], [n+o+1..N-1]
  n=7, N=15:  A others 7,8   leaves 9..14 | B others 7,8,9 leaves 1,10..14 | C other 7, centre 8, leaves 9..14 | D others 7,8, centre 9, leaves 0,10..14
  free rows = anchor vertices that are not fixed (they are consecutive: 1..n-1, 2..n-1, 0..n-1, 1..n-1).
  Row keys read the columns n..N-1 in ascending order (others first; this order is part of the specification), column keys read rows 0..n-1.
Clause families, in this order:
  anchorCl   [e(u,v)]                         for u < v < n                                   (K_n on 0..n-1)
  starCl     [e(c,l)] for l in lv;  then [-e(lv[a],lv[b])] for a < b                           (induced star)
  for t = 0..k-1:  targetCl(t) = aloCl ++ amoCl ++ injCl ++ indCl (identical to the a(6) Lean definitions) ++ chainCl
     aloCl   [m(t,i,0..N-1)]                                  for i
     amoCl   [-m(t,i,u), -m(t,i,w)]                           for i, u, w with u < w
     injCl   [-m(t,i,u), -m(t,j,u)]                           for u, i, j with i < j
     indCl   [-m(t,i,u), -m(t,j,v), +-e(u,v)]                 for i, j, u, v with i < j, u != v (sign + iff ij is an edge of T_t)
     chainCl [-m(t,i,u), -m(t,j,w)]                           for (i,j) in chain(T_t) (sorted), u, w with w < u     ['sc' only]
             chain(T) = all (i,j), j != i, such that some automorphism of T fixes 0..i-1 pointwise and maps i to j.
  colLexCl   for every block, neighbouring columns v, v+1:    lexle([e(r,v) for r in 0..n-1], [e(r,v+1) for r in 0..n-1])   ['lc' only]
  rowLexCl   for neighbouring free rows a, a+1:               lexle([e(a,v) for v in n..N-1], [e(a+1,v) for v in n..N-1])   ['lr' only]
  lexle(x, y) = for k = 0..len-1, for p = 0..2^k-1:
                  [ (x_i, y_i both negative if bit i of p is 1, both positive if 0) for i < k ] ++ [-x_k, y_k]
                (if x and y agree with pattern p on the first k positions, then x_k <= y_k).

Soundness (what the Lean proof shows; S = set of graphs H on N vertices that contain all targets and satisfy anchorCl + starCl):
  placement  H universal => it has a clique K (image of K_n) and an induced star (centre c, leaf set L). L is independent and K is a
             clique, so |L & K| <= 1. Case A: c in K, L&K empty; B: c in K, |L&K|=1; C: c not in K, L&K empty; D: c not in K, |L&K|=1.
             Relabel by a bijection sending K, c, L to the layout positions: the result is in S (for that CASE). So some S is non-empty.
  lc, lr     Phi(H) = the n x (N-n) matrix (H.adj r v), r = 0..n-1, v = n..N-1, read row by row as a binary number (first bit most
             significant). Take H in S with Phi minimal. Swapping two neighbouring columns v, v+1 of one block, or two neighbouring free
             rows a, a+1, maps S to S (blocks = interchangeable vertices: others; outside leaves; free rows = clique vertices not in the star).
             If a colLex clause (k, p) were false, columns v, v+1 agree on rows < k and row k has 1 at v, 0 at v+1; after the swap the first
             changed bit in reading order is (k, v), going 1 -> 0, so Phi decreases: contradiction. Same for a rowLex clause with rows a, a+1
             (first changed bit (a, n+k)). Either family alone, or both together, follow from the same minimal H.
  sc         independent of the choice of H: for every target take the embedding F with (F(0),...,F(n-1)) lexicographically least. If an
             automorphism s of the target fixes 0..i-1 and s(i)=j, then F o s is an embedding that agrees with F before position i, so
             F(i) <= F(j), and F(i) != F(j) by injectivity. The witnesses s are listed by 'enc15.py spec' (checked by selftest.py).
  The encoding has no auxiliary variables: the assignment is e(u,v) := H.adj u v, m(t,i,u) := (F_t(i) = u), as in the a(6) proof."""
import sys, os, json
from itertools import combinations, permutations
HERE = os.path.dirname(os.path.abspath(__file__))
TARGETS15 = os.path.join(HERE, "targets15.txt")
PROOF_FLAGS = {"A": (), "B": ("lc", "lr", "sc"), "C": (), "D": ("lc", "lr", "sc")}      # the flags used by the a(7) >= 16 proof

def read_targets(f):
    return [frozenset(tuple(sorted(map(int, x.split("-")))) for x in l.split()) for l in open(f) if l.strip()]

def load_all(n):
    """all connected n-vertex graphs up to isomorphism (code/targets7.txt for n = 7, code/graphs.py otherwise)"""
    p = os.path.join(HERE, "..", f"targets{n}.txt")
    if os.path.exists(p): return read_targets(p)
    sys.path.insert(0, os.path.join(HERE, "..")); from graphs import connected_classes
    return connected_classes(n)

def layout(n, N, case):
    l = n - 1; out = N - n
    o = out - {"A": l, "B": l - 1, "C": l + 1, "D": l}[case]
    if o < 0: return None
    oth = list(range(n, n + o))
    if case == "A": c = 0; lv = list(range(n + o, N)); fixed = [0]; blocks = [oth, lv]
    if case == "B": c = 0; lv = [1] + list(range(n + o, N)); fixed = [0, 1]; blocks = [oth, lv[1:]]
    if case == "C": c = n + o; lv = list(range(n + o + 1, N)); fixed = []; blocks = [oth, [c], lv]
    if case == "D": c = n + o; lv = [0] + list(range(n + o + 1, N)); fixed = [0]; blocks = [oth, [c], lv[1:]]
    assert len(lv) == l and len(set(lv)) == l
    free = [a for a in range(n) if a not in fixed]
    return fixed, free, [b for b in blocks if b], c, lv

def is_complete(t, n): return len(t) == n * (n - 1) // 2
def is_star(t, n): return len(t) == n - 1 and any(all(v in e for e in t) for v in range(n))

def auts(t, n):
    adj = [[(min(i, j), max(i, j)) in t for j in range(n)] for i in range(n)]
    return [p for p in permutations(range(n)) if all(adj[p[i]][p[j]] == adj[i][j] for i in range(n) for j in range(i))]

def chain(t, n):
    """sorted list of (i, j, witness automorphism)"""
    A = auts(t, n); out = []
    for i in range(n):
        for j in range(n):
            if j != i:
                w = [p for p in A if p[i] == j]
                if w: out.append((i, j, list(w[0])))
        A = [p for p in A if p[i] == i]
    return out

def encode(n, N, case, targets, flags=()):
    L = layout(n, N, case)
    if L is None: return None
    fixed, free, blocks, c, lv = L; rows = list(range(n)); cols = list(range(n, N))
    e = lambda u, v: N * min(u, v) + max(u, v) + 1
    m = lambda t, i, u: N * N + (n * t + i) * N + u + 1
    cl = []
    for u in range(n):
        for v in range(u + 1, n): cl.append([e(u, v)])
    for v in lv: cl.append([e(c, v)])
    for a in range(len(lv)):
        for b in range(a + 1, len(lv)): cl.append([-e(lv[a], lv[b])])
    T = [t for t in targets if not is_complete(t, n) and not is_star(t, n)]
    for ti, t in enumerate(T):
        for i in range(n): cl.append([m(ti, i, u) for u in range(N)])
        for i in range(n):
            for u in range(N):
                for w in range(u + 1, N): cl.append([-m(ti, i, u), -m(ti, i, w)])
        for u in range(N):
            for i in range(n):
                for j in range(i + 1, n): cl.append([-m(ti, i, u), -m(ti, j, u)])
        for i in range(n):
            for j in range(i + 1, n):
                s = 1 if (i, j) in t else -1
                for u in range(N):
                    for v in range(N):
                        if u != v: cl.append([-m(ti, i, u), -m(ti, j, v), s * e(u, v)])
        if "sc" in flags:
            for i, j, _ in chain(t, n):
                for u in range(N):
                    for w in range(u): cl.append([-m(ti, i, u), -m(ti, j, w)])
    def lexle(x, y):
        for k in range(len(x)):
            for p in range(1 << k):
                c2 = []
                for i in range(k): c2 += [-x[i], -y[i]] if p >> i & 1 else [x[i], y[i]]
                cl.append(c2 + [-x[k], y[k]])
    if "lc" in flags:
        for b in blocks:
            for v, w in zip(b, b[1:]): lexle([e(r, v) for r in rows], [e(r, w) for r in rows])
    if "lr" in flags:
        for a, b in zip(free, free[1:]): lexle([e(a, v) for v in cols], [e(b, v) for v in cols])
    return N * N + n * len(T) * N, cl

def write(nv, cl, path):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n"); f.writelines(" ".join(map(str, c)) + " 0\n" for c in cl)

def write_proof_cnf(case, path):
    """the CNF of placement CASE used by the a(7) >= 16 proof; returns (variables, clauses)"""
    nv, cl = encode(7, 15, case, read_targets(TARGETS15), PROOF_FLAGS[case]); write(nv, cl, path)
    return nv, len(cl)

if __name__ == "__main__":
    if len(sys.argv) < 3: sys.exit(__doc__.split("\n\n")[1])
    if sys.argv[1] == "proof":
        os.makedirs(sys.argv[2], exist_ok=True)
        for case in "ABCD":
            nv, nc = write_proof_cnf(case, os.path.join(sys.argv[2], case + ".cnf"))
            print(case, "vars", nv, "clauses", nc, "flags", " ".join(PROOF_FLAGS[case]) or "(none)")
    elif sys.argv[1] == "spec":
        n, N = int(sys.argv[2]), int(sys.argv[3]); targets = read_targets(sys.argv[4]) if sys.argv[4] != "all" else load_all(n)
        T = [t for t in targets if not is_complete(t, n) and not is_star(t, n)]
        P = list(combinations(range(n), 2))
        spec = {"n": n, "N": N, "eVar": "N*min(u,v)+max(u,v) (0-based; DIMACS +1)", "mVar": "N*N+(n*t+i)*N+u (0-based; DIMACS +1)",
                "targets": [{"t": ti, "edges": sorted(map(list, t)), "code_bit_k_is_pair_k_of_combinations": sum(1 << k for k, p in enumerate(P) if p in t),
                             "aut_order": len(auts(t, n)), "chain": [{"i": i, "j": j, "aut": w} for i, j, w in chain(t, n)]} for ti, t in enumerate(T)],
                "layouts": {c: dict(zip(("fixed", "free", "blocks", "centre", "leaves"), layout(n, N, c))) for c in "ABCD" if layout(n, N, c)}}
        json.dump(spec, open(sys.argv[5], "w"), indent=1)
    else:
        n, N, case = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
        targets = read_targets(sys.argv[4]) if sys.argv[4] != "all" else load_all(n)
        nv, cl = encode(n, N, case, targets, sys.argv[6:]); write(nv, cl, sys.argv[5])
        print(case, "vars", nv, "clauses", len(cl), "flags", " ".join(sys.argv[6:]), file=sys.stderr)
