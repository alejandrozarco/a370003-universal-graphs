#!/usr/bin/env python3
"""gen.py CNF LRAT OUT: rewrite an LRAT proof for KRun.lean (untrusted). Lines: gaps / one mask per clause as literals / steps."""
import os, sys
def main(cnf, lrat, out):
    L = lambda d: 2 * (abs(d) - 1) + (d < 0)
    db = {}; n = 0
    for l in open(cnf):
        if l[0] in "pc\n": continue
        n += 1; db[n] = [L(int(x)) for x in l.split()[:-1]]
    steps = []; used = set()
    for l in open(lrat):
        t = l.split()
        if t[1] == "d": continue
        k = t.index("0", 1); i = int(t[0]); c = [L(int(x)) for x in t[1:k]]; F = set(c); hs = []
        for h in map(int, t[k + 1:-1]):
            cl = db[h]
            if any(q ^ 1 in F for q in cl): continue           # satisfied: not needed
            fr = [q for q in cl if q not in F]
            if len(fr) > 1: sys.exit(f"step {i}: hint {h} not unit")
            if not fr: hs.append((h, 0)); break
            hs.append((h, fr[0])); F.add(fr[0] ^ 1)
        else: sys.exit(f"step {i}: no conflict")
        db[i] = c; steps.append((i, hs)); used.update(h for h, _ in hs if h <= n)
        if not c: break
    ids = sorted(used); num = {h: k for k, h in enumerate(ids)}; m = len(ids); prev = 0; gaps = []
    for h in ids: gaps.append(h - 1 - prev); prev = h
    for k, (i, _) in enumerate(steps): num[i] = m + k
    with open(out, "w") as f:
        f.write(" ".join(map(str, gaps)) + "\n")
        for h in ids + [i for i, _ in steps]: f.write(" ".join(map(str, db[h])) + "\n")
        f.write("=\n")
        for i, hs in steps:
            j = num[i] - 1; x = 0
            for q, (h, l) in enumerate(hs): x |= (((j - num[h]) << 12) | l) << (32 * q)
            f.write(f"{len(hs)-1} {x:x}\n")
    print(os.path.basename(out), "inputs", m, "steps", len(steps), "hints", sum(len(h) for _, h in steps))
main(*sys.argv[1:])
