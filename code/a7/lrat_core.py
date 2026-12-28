#!/usr/bin/env python3
"""lrat_core.py - proof shrinking by core re-solving (used by prove.py).
round_(cnf, proof, out, tmp, cadical): take the input clauses that the trimmed proof uses (its core), solve that sub-formula
again with LRAT output, trim, and translate the ids back so that the result is a proof for the FULL formula (input clause k of
the core keeps its original id, derived ids are shifted). Returns (core clauses, steps, bytes) or None if the solver did not
answer UNSAT. The result is not trusted: it is checked afterwards against the full formula."""
import os, subprocess
import lrat_trim

def used_inputs(proof, n_orig):
    used = bytearray(n_orig + 1)
    with open(proof, 'rb') as f:
        for line in f:
            tok = line.split()
            if len(tok) < 2 or tok[1] == b'd': continue
            k = tok.index(b'0', 1)
            for h in tok[k + 1:-1]:
                h = int(h)
                if h <= n_orig: used[h] = 1
    return [i for i in range(1, n_orig + 1) if used[i]]

def read_cnf(cnf):
    cl = []; nv = 0
    with open(cnf) as f:
        for line in f:
            if line[0] == 'p': nv = int(line.split()[2])
            elif line[0] not in "c\n": cl.append(line)
    return nv, cl

def round_(cnf, proof, out, tmp, cadical):
    nv, cl = read_cnf(cnf); n_orig = len(cl); core = used_inputs(proof, n_orig); nc = len(core)
    with open(tmp + ".cnf", "w") as f:
        f.write(f"p cnf {nv} {nc}\n"); f.writelines(cl[i - 1] for i in core)
    r = subprocess.run([cadical, "-q", "--lrat", "--binary=false", tmp + ".cnf", tmp + ".lrat"], capture_output=True)
    if r.returncode != 20:
        for x in (".cnf", ".lrat"):
            if os.path.exists(tmp + x): os.remove(tmp + x)
        return None
    st = lrat_trim.trim(tmp + ".cnf", tmp + ".lrat", tmp + ".t.lrat")
    sh = n_orig - nc
    def m(h): return core[h - 1] if h <= nc else h + sh
    with open(tmp + ".t.lrat", 'rb') as f, open(out, "w") as g:
        for line in f:
            tok = line.split(); cid = m(int(tok[0]))
            if tok[1] == b'd':
                g.write(f"{cid} d {' '.join(str(m(int(h))) for h in tok[2:-1])} 0\n"); continue
            k = tok.index(b'0', 1); lits = b' '.join(tok[1:k]).decode()
            g.write(f"{cid} {lits + ' ' if lits else ''}0 {' '.join(str(m(int(h))) for h in tok[k + 1:-1])} 0\n")
    for x in (".cnf", ".lrat", ".t.lrat"): os.remove(tmp + x)
    return nc, st[1], os.path.getsize(out)
