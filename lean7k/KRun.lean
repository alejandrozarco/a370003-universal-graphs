import KCheck
import Lean
/-!
# `kernel_refute X "file" n`: turns a proof file into kernel-checked theorems (this code is not trusted)

The file is read from the directory named by the environment variable `KDATA` (default: `data`); `n` is the number of
hints per segment. It adds `treeX` (the clauses), `gX`, one theorem per segment of inputs and of proof steps (each proved by
`Eq.refl`, so the kernel itself runs the checker), and `cnfX_unsat_kernel : (cnf .X).Unsat`.
-/
open Lean Elab Command

namespace A370003.K

def nat (n : Nat) : Expr := .lit (.natVal n)
def natT : Expr := mkConst ``Nat
def fnT : Expr := .forallE `k natT natT .default

partial def tree (v : Array Nat) (lo hi : Nat) : Expr :=
  if hi - lo = 1 then mkApp2 (mkConst ``Lean.RArray.leaf [0]) natT (nat v[lo]!)
  else
    let p := (lo + hi) / 2
    mkApp4 (mkConst ``Lean.RArray.branch [0]) natT (nat p) (tree v lo p) (tree v p hi)

def listE (t : Expr) (l : Array Expr) : Expr :=
  l.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) t x r) (mkApp (mkConst ``List.nil [0]) t)

def natEq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) natT a b

def hex (s : String) : Nat := s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

/-- Give a declaration to the kernel. `addDeclCore` always checks it; the environment changes only if it is accepted. -/
def addChecked (n : Name) (d : Declaration) : CommandElabM Unit := do
  match (← getEnv).addDeclCore 0 0 d none with
  | .ok e => setEnv e
  | .error e => throwError "{n}: kernel rejects: {(e.toMessageData {})}"

def addThm (n : Name) (ty val : Expr) : CommandElabM Unit :=
  addChecked n (.thmDecl { name := n, levelParams := [], type := ty, value := val })

elab "kernel_refute " x:ident f:str c:num : command => do
  let X := x.getId.toString
  let lines := ((← IO.FS.readFile (System.FilePath.mk ((← IO.getEnv "KDATA").getD "data") / f.getString)).splitOn "\n").toArray
  let ws (s : String) := (s.splitOn " ").toArray.filter (· ≠ "")
  let gaps := (ws lines[0]!).map String.toNat!
  let sep := lines.findIdx (· == "=")
  let masks := (lines.extract 1 sep).map fun l => (ws l).foldl (fun m q => m ||| (1 <<< q.toNat!)) 0
  let steps := ((lines.extract (sep + 1) lines.size).filter (· ≠ "")).map fun l =>
    let w := ws l; (w[0]!.toNat!, hex w[1]!)
  let m := gaps.size
  unless masks.size = m + steps.size do throwError "bad file"
  let nm (s : String) : Name := `A370003.K ++ Name.mkSimple s
  let caseE := mkConst (`A370003.Case ++ Name.mkSimple X)
  let rT := mkApp (mkConst ``Lean.RArray [0]) natT
  let t0 ← IO.monoMsNow
  addChecked (nm s!"tree{X}") (.defnDecl { name := nm s!"tree{X}", levelParams := [], type := rT, value := tree masks 0 masks.size, hints := .regular 1, safety := .safe })
  addChecked (nm s!"g{X}") (.defnDecl { name := nm s!"g{X}", levelParams := [], type := fnT, value := mkApp2 (mkConst ``Lean.RArray.get [0]) natT (mkConst (nm s!"tree{X}")), hints := .abbrev, safety := .safe })
  let g := mkConst (nm s!"g{X}")
  let boolT := mkConst ``Bool
  let aT := Expr.forallE `a natT boolT .default
  let haT := mkApp3 (mkConst ``Eq [1]) boolT (mkApp3 (mkConst ``Std.Sat.CNF.eval [0]) natT (.bvar 0) (mkApp (mkConst ``A370003.cnf) caseE)) (mkConst ``Bool.true)
  -- inputs
  let mut pf := mkApp2 (mkConst ``below_zero) g (.bvar 1)
  let some Y := [("A", Case.A), ("B", Case.B), ("C", Case.C), ("D", Case.D)].lookup X | throwError "case?"
  let mut ids := #[]; let mut p := 0
  for q in gaps do ids := ids.push (p + q); p := p + q + 1
  let mut k : Nat := 0; let mut d : Nat := 0; let mut i : Nat := 0
  while i < 18 do
    let d' := d + (seg Y i).length
    let gs0 := (ids.extract k m).takeWhile (· < d')
    if gs0.size > 0 then
      let k' := k + gs0.size
      let mut gs := #[]; let mut b := d
      for q in gs0 do gs := gs.push (q - b); b := q + 1
      let ge := listE natT (gs.map nat)
      let n := nm s!"inp{X}_{i}"
      addThm n (natEq (mkAppN (mkConst ``inp) #[g, ge, mkApp2 (mkConst ``seg) caseE (nat i), nat k]) (nat k')) (mkApp2 (mkConst ``Eq.refl [1]) natT (nat k'))
      pf := mkAppN (mkConst ``below_inp) #[g, caseE, ge, nat i, nat k, nat k', mkConst n, .bvar 1, .bvar 0, pf]
      k := k'
    d := d'; i := i + 1
  unless k = m do throwError "inputs left over"
  let t1 ← IO.monoMsNow
  logInfo m!"{X}: {m} inputs in {i} segments, {t1 - t0} ms"
  pf := mkAppN (mkConst ``up_of_below) #[g, .bvar 1, nat (m - 1), pf]
  -- steps
  let pT := mkApp2 (mkConst ``Prod [0, 0]) natT natT
  let mk (p : Nat × Nat) := mkApp4 (mkConst ``Prod.mk [0, 0]) natT natT (nat p.1) (nat p.2)
  let mut j : Nat := m - 1; let mut s : Nat := 0; i := 0
  while s < steps.size do
    let mut e : Nat := s; let mut h : Nat := 0
    while e < steps.size && h < c.getNat && e - s < 1000 do h := h + steps[e]!.1 + 1; e := e + 1
    let se := listE pT ((steps.extract s e).map mk)
    let j' := j + (e - s)
    let n := nm s!"run{X}_{i}"
    addThm n (natEq (mkApp3 (mkConst ``run) g se (nat j)) (nat j')) (mkApp2 (mkConst ``Eq.refl [1]) natT (nat j'))
    pf := mkAppN (mkConst ``up_run) #[g, se, nat j, nat j', mkConst n, .bvar 1, pf]
    j := j'; s := e; i := i + 1
  let t2 ← IO.monoMsNow
  logInfo m!"{X}: {steps.size} steps in {i} segments, {t2 - t1} ms"
  let z := mkApp2 (mkConst ``Eq.refl [1]) natT (nat 0)
  let fin := mkAppN (mkConst ``up_end) #[g, nat j, z, .bvar 1, pf]
  let body := Expr.lam `a aT (.lam `h haT fin .default) .default
  addThm (nm s!"cnf{X}_unsat_kernel") (mkApp2 (mkConst ``Std.Sat.CNF.Unsat [0]) natT (mkApp (mkConst ``A370003.cnf) caseE))
    (mkApp2 (mkConst ``unsat_of) caseE body)
  logInfo m!"{X}: done, {(← IO.monoMsNow) - t0} ms"

end A370003.K
