#!/usr/bin/env python3
"""mutation_test.py BUILD LEAN: damage the proof data of placement C in five ways; the kernel must refuse every one.
BUILD = the directory made by build.sh, LEAN = path of the lean program. About a minute; writes to BUILD/mutations."""
import os, subprocess, sys
build, lean = map(os.path.abspath, sys.argv[1:3]); out = os.path.join(build, "mutations"); os.makedirs(out, exist_ok=True)
L = open(os.path.join(build, "data", "C.txt")).read().split("\n"); s = L.index("="); m = len(L[0].split())
def word(l, k, f): w = l.split(); w[k] = f(w[k]); return " ".join(w)
def change(i, f): M = L[:]; M[i] = f(M[i]); return M
tests = {
    "good": L,
    "input_literal_flipped": change(5, lambda l: word(l, 0, lambda x: str(int(x) ^ 1))),
    "derived_clause_strengthened": change(m + 201, lambda l: " ".join(l.split()[1:])),
    "hint_off_by_one": change(s + 300, lambda l: word(l, 1, lambda x: "%x" % (int(x, 16) + 4096))),
    "step_cut_short": change(s + 1, lambda l: word(l, 0, lambda x: "0")),
    "empty_clause_removed": L[:s - 1] + L[s:-2] + [""]}
bad = 0
for name, M in tests.items():
    open(os.path.join(out, name + ".txt"), "w").write("\n".join(M))
    src = os.path.join(out, name + ".lean")
    open(src, "w").write(f'import KRun\nset_option maxRecDepth 100000\nkernel_refute C "{name}.txt" 4000\n#check A370003.K.cnfC_unsat_kernel\n')
    r = subprocess.run([lean, name + ".lean"], cwd=out, capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=build, KDATA=out))
    refused = r.returncode != 0 and "kernel rejects" in r.stdout + r.stderr
    ok = (r.returncode == 0) if name == "good" else refused
    print(f"{name}: {'accepted' if r.returncode == 0 else 'refused by the kernel' if refused else 'failed for another reason'}{'' if ok else '   <-- NOT EXPECTED'}", flush=True); bad += not ok
sys.exit(bad != 0)
