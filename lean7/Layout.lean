import Sem
/-!
# From the layouts of `Place.lean` to the layouts of the encoding

`Place.lean` puts the star at: A centre 0, leaves 7..12 | B centre 0, leaves 1, 7..11 | C centre 7, leaves 8..13 |
D centre 7, leaves 0, 8..12. The encoding (`Enc.lean`, "others first") wants: A leaves 9..14 | B leaves 1, 10..14 |
C centre 8, leaves 9..14 | D centre 9, leaves 0, 10..14. In each case the two differ by a cyclic shift of the
outside vertices 7..14, which is applied here as one more relabelling.

Result: `units_A … units_D : PlaceX H → Universal 7 H → ∃ H', Universal 7 H' ∧ Units .X H'`.
No `sorry`, no `native_decide`.
-/
namespace A370003

/-- Fix 0..6, shift 7..14 cyclically by `s`. -/
def rotF (s : Nat) (u : Fin 15) : Fin 15 :=
  if u.val < 7 then u else ⟨7 + (u.val - 7 + s) % 8, by omega⟩

/-- New position ↦ old vertex, for A and D: 7, 8 ↦ 13, 14 and 9..14 ↦ 7..12. -/
def rot6 : Perm 15 := ⟨rotF 6, rotF 2, by decide, by decide⟩
/-- For B: 7, 8, 9 ↦ 12, 13, 14 and 10..14 ↦ 7..11. -/
def rot5 : Perm 15 := ⟨rotF 5, rotF 3, by decide, by decide⟩
/-- For C: 7 ↦ 14 and 8..14 ↦ 7..13. -/
def rot7 : Perm 15 := ⟨rotF 7, rotF 1, by decide, by decide⟩

/-- Relabelling a placement `CliqueN H 7 ∧ StarN H c L` by `σ` gives the units of `X`, if `σ` maps 0..6 into
itself, the centre position of `X` to `c` and the leaf positions of `X` into `L`. -/
theorem units_relabel {H : Graph 15} {c : Nat} {L : List Nat} (X : Case) (σ : Perm 15)
    (h : CliqueN H 7 ∧ StarN H c L)
    (h7 : ∀ u : Fin 15, u.val < 7 → (σ.to u).val < 7)
    (hc : ∀ u : Fin 15, u.val = X.centre → (σ.to u).val = c)
    (hL : ∀ u : Fin 15, u.val ∈ X.leaves → (σ.to u).val ∈ L) : Units X (relabel H σ) :=
  ⟨cliqueN_relabel h.1 σ h7,
   fun u v hu hv => h.2.1 _ _ (hc u hu) (hL v hv),
   fun u v hu hv => h.2.2 _ _ (hL u hu) (hL v hv)⟩

theorem units_A {H : Graph 15} (h : PlaceA H) (hu : Universal 7 H) :
    ∃ H' : Graph 15, Universal 7 H' ∧ Units .A H' :=
  ⟨relabel H rot6, relabel_universal rot6 hu,
   units_relabel .A rot6 h (by decide) (by decide) (by decide)⟩

theorem units_B {H : Graph 15} (h : PlaceB H) (hu : Universal 7 H) :
    ∃ H' : Graph 15, Universal 7 H' ∧ Units .B H' :=
  ⟨relabel H rot5, relabel_universal rot5 hu,
   units_relabel .B rot5 h (by decide) (by decide) (by decide)⟩

theorem units_C {H : Graph 15} (h : PlaceC H) (hu : Universal 7 H) :
    ∃ H' : Graph 15, Universal 7 H' ∧ Units .C H' :=
  ⟨relabel H rot7, relabel_universal rot7 hu,
   units_relabel .C rot7 h (by decide) (by decide) (by decide)⟩

theorem units_D {H : Graph 15} (h : PlaceD H) (hu : Universal 7 H) :
    ∃ H' : Graph 15, Universal 7 H' ∧ Units .D H' :=
  ⟨relabel H rot6, relabel_universal rot6 hu,
   units_relabel .D rot6 h (by decide) (by decide) (by decide)⟩

end A370003
