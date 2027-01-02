/-! Clauses and formulas as plain lists: the definitions of Lean 4.34's `Std.Sat.CNF`, restated so that nothing from Std is needed. -/
namespace KSat

abbrev CNF.Clause (α : Type u) : Type u := List (α × Bool)

structure CNF (α : Type u) where
  clauses : Array (CNF.Clause α)

/-- A clause holds if some literal `(i, b)` has `a i = b`. -/
def CNF.Clause.eval {α : Type u} (a : α → Bool) (c : CNF.Clause α) : Bool := c.any fun (i, n) => a i == n

def CNF.eval {α : Type u} (a : α → Bool) (f : CNF α) : Bool := f.clauses.all fun c => CNF.Clause.eval a c

def CNF.Unsat {α : Type u} (f : CNF α) : Prop := ∀ a, CNF.eval a f = false

end KSat
