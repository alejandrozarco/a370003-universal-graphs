#!/usr/bin/env python3
"""lrat_trim.py formula.cnf proof.lrat out.lrat
Backward trim of a text LRAT proof (cadical --lrat --binary=false): keep only the steps reachable from the empty clause through
hints. The kept steps are renumbered consecutively from (number of input clauses)+1, and every derived clause is deleted right
after its last use. Hint order is unchanged, so every kept step is the same RUP check as before.
Prints: steps_in steps_out bytes_in bytes_out.  Memory: one byte per clause id plus the kept-step index.
The output is not trusted: it is checked afterwards against the full formula (code/lrat_check.py, and Std's checker in Lean)."""
import sys, os
from array import array

def trim(cnf, lrat, out):
    n_orig = 0
    with open(cnf) as f:
        for line in f:
            if line[0] not in "pc\n": n_orig += 1
    offs = array('q'); pos = 0; maxid = n_orig; steps_in = 0
    with open(lrat, 'rb') as f:
        for line in f:
            offs.append(pos); pos += len(line)
            sp = line.find(b' ')
            if line[sp + 1:sp + 2] != b'd':
                steps_in += 1; cid = int(line[:sp])
                if cid > maxid: maxid = cid
    need = bytearray(maxid + 1); last = {}; kept = array('q'); started = False
    with open(lrat, 'rb') as f:
        for i in range(len(offs) - 1, -1, -1):
            f.seek(offs[i]); tok = f.readline().split()
            if not tok or tok[1] == b'd': continue
            cid = int(tok[0])
            if not started:
                if tok[1] != b'0': continue
                started = True; need[cid] = 1
            if not need[cid]: continue
            kept.append(offs[i])
            k = tok.index(b'0', 1)
            for h in tok[k + 1:-1]:
                h = int(h)
                assert 0 < h < cid, "hint must be an earlier clause (RAT hints unsupported)"
                if not need[h]: need[h] = 1; last[h] = cid
    if not started: sys.exit("no empty clause in proof")
    dels = {}
    for h, s in last.items(): dels.setdefault(s, []).append(h)
    new = {}; nxt = n_orig; steps_out = 0
    with open(lrat, 'rb') as f, open(out, 'w') as g:
        for o in reversed(kept):
            f.seek(o); tok = f.readline().split(); cid = int(tok[0]); k = tok.index(b'0', 1)
            nxt += 1; nid = nxt; new[cid] = nid
            lits = b' '.join(tok[1:k]).decode()
            hints = ' '.join(str(new.get(int(h), int(h))) for h in tok[k + 1:-1])
            g.write(f"{nid} {lits + ' ' if lits else ''}0 {hints} 0\n"); steps_out += 1
            d = [h for h in dels.get(cid, ()) if h > n_orig]      # input clauses are never deleted
            if d and k > 1:      # nothing to delete after the empty clause
                g.write(f"{nid} d {' '.join(str(new.pop(h, h)) for h in sorted(d))} 0\n")
    return steps_in, steps_out, os.path.getsize(lrat), os.path.getsize(out)

if __name__ == "__main__":
    print(*trim(sys.argv[1], sys.argv[2], sys.argv[3]))
