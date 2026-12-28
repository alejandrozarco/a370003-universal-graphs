import Main
import Lean
/-!
# Environment-level audit of `a7_ge_16` (not part of the proof)

Source greps can be fooled (attributes on a different line, macros, ...). This file inspects the compiled
environment instead. It fails (the `#eval` throws, so `lean` exits with a non-zero status) unless all of the
following hold:

1. `A370003.a7_ge_16` exists and its type is exactly the constant `A370003.Claim7`.
2. The axioms in the transitive closure of `a7_ge_16` (through types and values of all constants) are exactly
   `propext`, `Classical.choice`, `Quot.sound` and four axioms `A370003.unsat_checkX._native.native_decide.ax_…`
   declared in the module `Unsat`, each of the form `decide (A370003.unsatCheckX = true) = true`. No `sorryAx`.
3. No constant declared in the project modules is `unsafe`, `partial`, `opaque`, or carries `@[implemented_by]`,
   `@[extern]`, `@[csimp]` (as theorem or as replaced constant), and there is no axiom in the project modules
   other than the four of item 2. This is checked for EVERY constant of the project modules, used or not,
   so that the code run by `native_decide` (`unsatCheckX`, i.e. `cnf`, `checkWith`, the embedded proof strings)
   is the code the kernel sees. One exception is listed explicitly: for a structurally recursive `def f` Lean's
   compiler adds by itself an auxiliary `f._unsafe_rec` (safety `partial`) carrying the same equations, which is
   what the code generator compiles; these are accepted only if `f` is a safe project `def` and the auxiliary
   does not occur in the kernel closure of `a7_ge_16`. (A user-written `partial def f` would instead make `f`
   itself `opaque` with `@[implemented_by]`, which is rejected.)

It also prints, for information, how many constants of the closure come from each module, and how many
core/Std constants in the closure of the four native checks have `@[extern]` / `@[implemented_by]` (these are
the standard runtime primitives every `native_decide` trusts: `Nat`, `Array`, `String`, `ByteArray`, ...).

The audit code itself uses meta-programming (`#eval`); nothing in the proof imports this file.
-/
open Lean

namespace A370003.Audit

def projectMods : List Name :=
  [`Basic, `Place, `Enc, `Sem, `Layout, `Unsat, `Faith, `HostSym, `TargetSym, `Main]

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `«(this file)»

/-- All constants reachable from `roots` through types and values. -/
def closure (env : Environment) (roots : Array Name) : CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => throwError "AUDIT FAILED: constant {n} not found in the environment"
    | some ci =>
      for m in ci.getUsedConstantsAsSet do
        unless seen.contains m do todo := todo.push m
  return seen

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Problems of one project constant (empty = fine). -/
def problems (env : Environment) (n : Name) (ci : ConstantInfo) : List String := Id.run do
  let mut ps : List String := []
  if ci.isUnsafe then ps := "unsafe" :: ps
  if ci.isPartial then ps := "partial" :: ps
  if ci matches .opaqueInfo _ then ps := "opaque" :: ps
  if (Compiler.getImplementedBy? env n).isSome then ps := "implemented_by" :: ps
  if isExtern env n then ps := "extern" :: ps
  if Compiler.hasCSimpAttribute env n then ps := "csimp (theorem)" :: ps
  if (Compiler.CSimp.ext.getState env).map.contains n then ps := "csimp (replaced)" :: ps
  return ps

#eval show CoreM Unit from do
  let env ← getEnv
  let root := `A370003.a7_ge_16
  -- 1. the statement
  let some rootInfo := env.find? root | throwError "AUDIT FAILED: {root} not found"
  unless rootInfo matches .thmInfo _ do throwError "AUDIT FAILED: {root} is not a theorem"
  unless rootInfo.type == mkConst `A370003.Claim7 do
    throwError "AUDIT FAILED: type of {root} is {rootInfo.type}, expected A370003.Claim7"
  unless modOf env `A370003.Claim7 == `Basic && modOf env `A370003.Universal == `Basic do
    throwError "AUDIT FAILED: Claim7 / Universal are not the ones of Basic.lean"
  IO.println s!"statement: {root} : {rootInfo.type}   (theorem, module {modOf env root})"
  -- 2. axioms of the closure
  let cl ← closure env #[root]
  IO.println s!"closure of {root}: {cl.size} constants"
  let mut perMod : Std.HashMap Name Nat := {}
  for n in cl do
    let m := modOf env n
    if projectMods.contains m then perMod := perMod.insert m (perMod.getD m 0 + 1)
  for m in projectMods do
    IO.println s!"  from {m}: {perMod.getD m 0}"
  if cl.contains ``sorryAx then throwError "AUDIT FAILED: the closure contains sorryAx"
  let mut natives : Array Name := #[]
  let mut axs : Array Name := #[]
  for n in cl do
    if let some (.axiomInfo _) := env.find? n then axs := axs.push n
  for n in axs.qsort (fun a b => a.toString < b.toString) do
    let some ci := env.find? n | unreachable!
    IO.println s!"axiom [{modOf env n}] {n} : {ci.type}"
    if n == ``propext || n == ``Classical.choice || n == ``Quot.sound then continue
    unless modOf env n == `Unsat do throwError "AUDIT FAILED: unexpected axiom {n}"
    let ok := [`A370003.unsatCheckA, `A370003.unsatCheckB, `A370003.unsatCheckC, `A370003.unsatCheckD].any fun c =>
      -- `decide (c = true) = true` with the `Bool` instance of decidable equality
      ci.type.isAppOfArity ``Eq 3 && ci.type.appArg! == mkConst ``Bool.true &&
      ci.type.appFn!.appArg!.isAppOfArity ``Decidable.decide 2 &&
      ci.type.appFn!.appArg!.appFn!.appArg! ==
        mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst c) (mkConst ``Bool.true)
    unless ok do throwError "AUDIT FAILED: axiom {n} is not of the form decide (unsatCheckX = true) = true"
    natives := natives.push n
  unless natives.size == 4 do throwError "AUDIT FAILED: expected 4 native_decide axioms, found {natives.size}"
  unless axs.size == 7 do throwError "AUDIT FAILED: expected 7 axioms in all, found {axs.size}"
  -- 3. every constant of the project modules
  let mut total := 0
  let mut bad := 0
  let mut kinds : Std.HashMap String Nat := {}
  let mut projAxioms : Array Name := #[]
  let mut compilerAux : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless projectMods.contains (modOf env n) do continue
    total := total + 1
    kinds := kinds.insert (kindOf ci) (kinds.getD (kindOf ci) 0 + 1)
    if ci matches .axiomInfo _ then projAxioms := projAxioms.push n
    let ps := problems env n ci
    unless ps.isEmpty do
      -- The only tolerated case: the auxiliary `f._unsafe_rec` that Lean's compiler generates by itself for a
      -- structurally recursive `def f` (safety `partial`, same equations as `f`; it is what the code generator
      -- compiles for `f`). It must belong to a safe project `def` and must not occur in the kernel closure.
      let tolerated : Bool := match n with
        | .str f "_unsafe_rec" =>
          ps == ["partial"] && !cl.contains n && projectMods.contains (modOf env f) &&
          (match env.find? f with
           | some (.defnInfo d) => d.safety == .safe && (problems env f (.defnInfo d)).isEmpty
           | _ => false)
        | _ => false
      if tolerated then
        compilerAux := compilerAux.push n
      else
        bad := bad + 1
        IO.println s!"PROBLEM [{modOf env n}] {n}: {ps}"
  IO.println s!"project modules: {total} constants ({kinds.toList.toArray.qsort (fun a b => a.1 < b.1)})"
  IO.println s!"compiler-generated auxiliaries of structurally recursive defs (not in the kernel closure): {compilerAux.qsort (fun a b => a.toString < b.toString)}"
  unless bad == 0 do throwError "AUDIT FAILED: {bad} project constants are unsafe/partial/opaque/implemented_by/extern/csimp"
  unless projAxioms.size == 4 && projAxioms.all natives.contains do
    throwError "AUDIT FAILED: axioms declared in the project modules: {projAxioms}"
  IO.println "project modules: apart from these auxiliaries, no unsafe / partial / opaque / implemented_by / extern / csimp constant; axioms = the 4 native checks"
  -- information: runtime primitives below the native checks
  let ncl ← closure env natives
  let mut ext := 0
  let mut impl := 0
  for n in ncl do
    if isExtern env n then ext := ext + 1
    if (Compiler.getImplementedBy? env n).isSome then impl := impl + 1
  let mut outside : Std.HashMap Name Nat := {}
  for n in ncl do
    let m := modOf env n
    unless projectMods.contains m do
      let top := m.getRoot
      outside := outside.insert top (outside.getD top 0 + 1)
  IO.println s!"closure of the 4 native checks: {ncl.size} constants, of which {ext} @[extern] and {impl} @[implemented_by] (none in the project modules, by the check above)"
  IO.println s!"  non-project constants of that closure by library: {outside.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString)}"
  IO.println "AUDIT OK"

end A370003.Audit
