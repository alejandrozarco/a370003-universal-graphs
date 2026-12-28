#!/usr/bin/env python3
"""prove.py OUTDIR [CASE ...]   (CASE in A B C D; default: all four; needs CADICAL=/path/to/cadical, tested with 2.1.2)
How the proofs lean7/proofs/{A,B,C,D}.lrat were made. For every placement:
  1. write the CNF with enc15.py                                   -> OUTDIR/CASE.cnf
  2. cadical -q --lrat --binary=false CASE.cnf                     (text LRAT; exit status 20 = UNSAT)
  3. lrat_trim.py: drop the steps the empty clause does not depend on
  4. lrat_core.py, up to 4 rounds, while the proof gets smaller: solve only the input clauses the proof uses, trim, map the ids back
                                                                   -> OUTDIR/CASE.lrat
  5. check the final proof against the FULL CNF with code/lrat_check.py and print one summary line.
A re-run gives proofs of similar size; they are byte-identical to the shipped ones only if the solver makes the same run.
Nothing here is trusted by the Lean proof: Lean checks the shipped proof files against its own definition of the CNFs."""
import sys, os, subprocess, time
import enc15, lrat_trim, lrat_core
HERE = os.path.dirname(os.path.abspath(__file__))
CHECK = os.path.join(HERE, "..", "lrat_check.py")
ROUNDS = 4

def prove(out, case, cadical):
    p = os.path.join(out, case)
    cnf = p + ".cnf"; raw = p + ".raw.lrat"; cur = p + ".trim.lrat"; fin = p + ".lrat"
    nv, nc = enc15.write_proof_cnf(case, cnf)
    t0 = time.time()
    r = subprocess.run([cadical, "-q", "--lrat", "--binary=false", cnf, raw], capture_output=True)
    dt = time.time() - t0
    if r.returncode != 20: return f"{case}: NOT UNSAT (cadical exit status {r.returncode}, {dt:.1f} s)"
    st = lrat_trim.trim(cnf, raw, cur); os.remove(raw)
    best = st[3]; log = [f"trim {st[1]} steps {st[3]} bytes"]
    for k in range(ROUNDS):
        nxt = p + f".r{k}.lrat"
        res = lrat_core.round_(cnf, cur, nxt, p + ".tmp", cadical)
        if res is None or res[2] >= best:
            if os.path.exists(nxt): os.remove(nxt)
            break
        os.remove(cur); cur = nxt; best = res[2]; log.append(f"core{k} {res[0]} clauses {res[1]} steps {res[2]} bytes")
    os.replace(cur, fin)
    c = subprocess.run([sys.executable, "-I", CHECK, cnf, fin], capture_output=True, text=True)
    return (f"{case}: vars {nv} clauses {nc} solve {dt:.1f} s raw {st[0]} steps {st[2]} bytes | " + " | ".join(log)
            + f" | final {os.path.getsize(fin)} bytes | {c.stdout.strip() or c.stderr.strip()}")

if __name__ == "__main__":
    if len(sys.argv) < 2 or "CADICAL" not in os.environ: sys.exit(__doc__)
    os.makedirs(sys.argv[1], exist_ok=True); bad = 0
    for case in sys.argv[2:] or "ABCD":
        line = prove(sys.argv[1], case, os.environ["CADICAL"]); print(line, flush=True)
        bad += "VERIFIED UNSAT" not in line
    sys.exit(1 if bad else 0)
