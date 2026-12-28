import Enc
/-! Print the four CNFs in DIMACS (`Std.Sat.CNF.dimacs`, variable v ↦ v+1) into the given directory
as `A.cnf`, `B.cnf`, `C.cnf`, `D.cnf`. Not part of the proof: used to check that the Lean CNFs are
byte-identical to the files written by the reference encoder (`cnf.sha256`). -/
open Std.Sat A370003

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  for (X, name) in [(Case.A, "A"), (Case.B, "B"), (Case.C, "C"), (Case.D, "D")] do
    let path := s!"{dir}/{name}.cnf"
    IO.FS.writeFile path (cnf X).dimacs
    IO.println s!"wrote {(cnf X).clauses.size} clauses to {path}"
