import Encoding
/-! Print `theCNF` in DIMACS (`Std.Sat.CNF.dimacs`, variable v ↦ v+1) to the given path. -/
open Std.Sat

def main (args : List String) : IO Unit := do
  let path := args.headD "theCNF.cnf"
  IO.FS.writeFile path A370003.theCNF.dimacs
  IO.println s!"wrote {A370003.theCNF.clauses.size} clauses to {path}"
