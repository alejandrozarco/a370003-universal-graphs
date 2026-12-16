"""Minimal independent LRAT checker (RUP steps only; RAT hints are rejected).

usage: python3 lrat_check.py formula.cnf proof.lrat
Each added clause must be derivable by unit propagation using exactly the hinted clauses, in order:
assign the negation of the new clause, then every hint must be unit (extend the assignment) or
falsified (conflict, step accepted). The proof must derive the empty clause.
"""
import sys


def main(cnf_path, proof_path):
    db = {}
    with open(cnf_path) as f:
        cid = 0
        for line in f:
            if line[0] in "pc\n":
                continue
            lits = list(map(int, line.split()))
            assert lits[-1] == 0
            cid += 1
            db[cid] = lits[:-1]
    n_orig = cid
    steps = 0
    with open(proof_path) as f:
        for line in f:
            tok = line.split()
            if not tok or tok[0] == "c":
                continue
            cid = int(tok[0])
            if tok[1] == "d":
                for x in tok[2:-1]:
                    db.pop(int(x), None)
                continue
            k = tok.index("0", 1)
            clause = list(map(int, tok[1:k]))
            hints = list(map(int, tok[k + 1:-1]))
            assert tok[-1] == "0", f"bad line {cid}"
            assert cid not in db, f"id {cid} reused"
            val = {}
            for l in clause:
                val[abs(l)] = l < 0          # literal l is assigned false
            ok = False
            for h in hints:
                if h < 0:
                    sys.exit(f"step {cid}: RAT hint not supported")
                unassigned = None
                sat = False
                for l in db[h]:
                    v = val.get(abs(l))
                    if v is None:
                        if unassigned is not None and unassigned != l:
                            sys.exit(f"step {cid}: hint {h} is not unit")
                        unassigned = l
                    elif v == (l > 0):
                        sat = True
                        break
                if sat:
                    sys.exit(f"step {cid}: hint {h} is satisfied")
                if unassigned is None:
                    ok = True
                    break
                val[abs(unassigned)] = unassigned > 0
            if not ok:
                sys.exit(f"step {cid}: no conflict")
            db[cid] = clause
            steps += 1
            if not clause:
                print(f"VERIFIED UNSAT: {n_orig} input clauses, {steps} RUP steps")
                return 0
    sys.exit("proof ended without the empty clause")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
