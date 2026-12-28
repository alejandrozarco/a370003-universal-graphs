import Place
/-!
# Checks on `Place.lean`

* The four placements are consistent: for each an explicit 15-vertex graph satisfies it
  (so no placement predicate is contradictory, and none is vacuous: the unit facts below are
  read off as plain `Fin 15` adjacencies).
* Axioms used by the main theorems.
-/
namespace A370003

/-- The graph on 15 vertices whose edges are: all pairs inside 0..6, and `c`–`l` for `l ∈ L`. -/
def demo (c : Nat) (L : List Nat) : Graph 15 where
  adj u v := u != v && ((u.val < 7 && v.val < 7) || (u.val == c && L.contains v.val)
    || (v.val == c && L.contains u.val))
  symm u v := by
    by_cases h : u = v
    · subst h; rfl
    · rw [bne_comm, Bool.and_comm (u.val < 7) (v.val < 7), Bool.or_assoc, Bool.or_assoc,
        Bool.or_comm (u.val == c && L.contains v.val)]
  loopless u := by simp

theorem demoA : PlaceA15 (demo 0 [7, 8, 9, 10, 11, 12]) := by
  unfold PlaceA15 K7At15 StarAt; decide
theorem demoB : PlaceB15 (demo 0 [1, 7, 8, 9, 10, 11]) := by
  unfold PlaceB15 K7At15 StarAt; decide
theorem demoC : PlaceC15 (demo 7 [8, 9, 10, 11, 12, 13]) := by
  unfold PlaceC15 K7At15 StarAt; decide
theorem demoD : PlaceD15 (demo 7 [0, 8, 9, 10, 11, 12]) := by
  unfold PlaceD15 K7At15 StarAt; decide

/-- How an encoder file reads unit facts off a placement: plain adjacencies between literals. -/
example (H : Graph 15) (h : PlaceA15 H) : H.adj 3 5 = true := h.1 3 5 (by decide) (by decide) (by decide)
example (H : Graph 15) (h : PlaceA15 H) : H.adj 0 12 = true := h.2.1 12 (by decide)
example (H : Graph 15) (h : PlaceA15 H) : H.adj 7 12 = false := h.2.2 7 (by decide) 12 (by decide)
example (H : Graph 15) (h : PlaceB15 H) : H.adj 1 11 = false := h.2.2 1 (by decide) 11 (by decide)
example (H : Graph 15) (h : PlaceC15 H) : H.adj 7 13 = true := h.2.1 13 (by decide)
example (H : Graph 15) (h : PlaceD15 H) : H.adj 7 0 = true := h.2.1 0 (by decide)
example (H : Graph 15) (h : PlaceD15 H) : H.adj 0 8 = false := h.2.2 0 (by decide) 8 (by decide)
/-- The number-list form gives the same facts for any vertex with the right number. -/
example (H : Graph 15) (h : PlaceC H) (u v : Fin 15) (hu : u.val = 7) (hv : v.val = 13) :
    H.adj u v = true := h.2.1 u v hu (by rw [hv]; decide)

#print axioms pad_universal
#print axioms relabel_universal
#print axioms exists_perm_move
#print axioms exists_perm_prefix
#print axioms exists_perm_list
#print axioms K7_conn
#print axioms star7_conn
#print axioms leaf_unique
#print axioms placement
#print axioms placement15
#print axioms placement16
#print axioms lower_of_cases
#print axioms claim7_of_cases
#print axioms claim7_of_casesN
#print axioms demoA
#print axioms demoB
#print axioms demoC
#print axioms demoD

end A370003
