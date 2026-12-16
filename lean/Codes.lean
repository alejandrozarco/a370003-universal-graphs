import Statement
/-! 15-bit codes for graphs on six vertices. -/
namespace A370003

/-- Bit position of the pair i<j in a 6-vertex code. -/
def pos (i j : Nat) : Nat := i * (11 - i) / 2 + (j - i - 1)

/-- Adjacency of the 6-vertex graph with code `c`. -/
def eA (c i j : Nat) : Bool :=
  if i < j then c.testBit (pos i j) else if j < i then c.testBit (pos j i) else false

theorem eA_symm (c i j : Nat) : eA c i j = eA c j i := by
  unfold eA
  by_cases h1 : i < j
  · simp [h1, Nat.lt_asymm h1]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · have : i = j := by omega
      subst this; rfl

theorem eA_self (c i : Nat) : eA c i i = false := by simp [eA]

/-- The graph on `Fin 6` with code `c`. -/
def gOf (c : Nat) : Graph 6 where
  adj i j := eA c i.val j.val
  symm i j := eA_symm _ _ _
  loopless i := eA_self _ _

end A370003
