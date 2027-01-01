import Mathlib
import GSWeyl.LT25.All
import GSWeyl.LT26.All
import GSWeyl.LT27.Statements

/-!
# LT27: proof of the composition (Proofs)

Main theorem `tensor_system_implies_dictionary`: over a field `K` with `CharZero K` and an element `i`, `i * i = -1`
(the `Model`), the LT26 tensor defining system `TensorSystem m` and LT25's hypotheses (H2, Bianchi, non-vanishing), with the atoms
identified by `ident`, imply LT25's dictionary conclusion.

Proof: `GSWeyl.LT26.tensor_system_iff_eigenframe` turns `TensorSystem m` into the three eigenframe equations of LT26 at the
component `e`; the three transfer theorems carry them across `ident` to LT25's `hypE1-3` (rewrite the identified atoms,
unfold both sides, close by `linear_combination`); `GSWeyl.LT25.dictionary_all` then gives the conclusion.  No new axiom,
no native-code decision.
-/

namespace GSWeyl.LT27

variable {K : Type*} [Field K]

/-- the tuple `toLT25` satisfies the identification -/
theorem ident_toLT25 (m : GSWeyl.LT26.Model K) (e : Fin 4) (b1 b2 b3 : K) :
    ident m e (toLT25 m e b1 b2 b3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- transfer lemma 1: LT26's eigenframe equation 1 on `slice m e` gives LT25's `hypE1` on an identified tuple -/
theorem transfer_hypE1 (m : GSWeyl.LT26.Model K) (e : Fin 4) (c : GSWeyl.LT25.Sym K) (hid : ident m e c)
    (h : GSWeyl.LT26.hypE1 (GSWeyl.LT26.slice m e)) : GSWeyl.LT25.hypE1 c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hid
  simp only [GSWeyl.LT26.hypE1, GSWeyl.LT26.slice, GSWeyl.LT26.Y1, GSWeyl.LT26.d1, GSWeyl.LT26.d2, GSWeyl.LT26.d3,
    GSWeyl.LT26.dd1, GSWeyl.LT26.dsum, GSWeyl.LT26.Iv, GSWeyl.LT26.ssum, GSWeyl.LT26.mu3] at h
  simp only [GSWeyl.LT25.hypE1, GSWeyl.LT25.Y1, GSWeyl.LT25.d1, GSWeyl.LT25.d2, GSWeyl.LT25.d3,
    GSWeyl.LT25.dd1, GSWeyl.LT25.dsum, GSWeyl.LT25.Iv, GSWeyl.LT25.ssum, GSWeyl.LT25.mu3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  linear_combination h

/-- transfer lemma 2 -/
theorem transfer_hypE2 (m : GSWeyl.LT26.Model K) (e : Fin 4) (c : GSWeyl.LT25.Sym K) (hid : ident m e c)
    (h : GSWeyl.LT26.hypE2 (GSWeyl.LT26.slice m e)) : GSWeyl.LT25.hypE2 c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hid
  simp only [GSWeyl.LT26.hypE2, GSWeyl.LT26.slice, GSWeyl.LT26.Y2, GSWeyl.LT26.d1, GSWeyl.LT26.d2, GSWeyl.LT26.d3,
    GSWeyl.LT26.dd2, GSWeyl.LT26.dsum, GSWeyl.LT26.Iv, GSWeyl.LT26.ssum, GSWeyl.LT26.mu3] at h
  simp only [GSWeyl.LT25.hypE2, GSWeyl.LT25.Y2, GSWeyl.LT25.d1, GSWeyl.LT25.d2, GSWeyl.LT25.d3,
    GSWeyl.LT25.dd2, GSWeyl.LT25.dsum, GSWeyl.LT25.Iv, GSWeyl.LT25.ssum, GSWeyl.LT25.mu3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  linear_combination h

/-- transfer lemma 3 -/
theorem transfer_hypE3 (m : GSWeyl.LT26.Model K) (e : Fin 4) (c : GSWeyl.LT25.Sym K) (hid : ident m e c)
    (h : GSWeyl.LT26.hypE3 (GSWeyl.LT26.slice m e)) : GSWeyl.LT25.hypE3 c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hid
  simp only [GSWeyl.LT26.hypE3, GSWeyl.LT26.slice, GSWeyl.LT26.Y3, GSWeyl.LT26.d1, GSWeyl.LT26.d2, GSWeyl.LT26.d3,
    GSWeyl.LT26.dd3, GSWeyl.LT26.dsum, GSWeyl.LT26.Iv, GSWeyl.LT26.ssum, GSWeyl.LT26.mu3] at h
  simp only [GSWeyl.LT25.hypE3, GSWeyl.LT25.Y3, GSWeyl.LT25.d1, GSWeyl.LT25.d2, GSWeyl.LT25.d3,
    GSWeyl.LT25.dd3, GSWeyl.LT25.dsum, GSWeyl.LT25.Iv, GSWeyl.LT25.ssum, GSWeyl.LT25.mu3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  linear_combination h

/-- MAIN THEOREM (composition): the LT26 tensor defining system, with the atoms identified by `ident` and LT25's hypotheses
H2 (`hypb1-3`), Bianchi (`hypB1-3`) and non-vanishing (`nvI nvJ nvD nvz1-3`), implies LT25's dictionary conclusion
`concl1 c /\ concl2 c /\ concl3 c`, at every covector component `e`. -/
theorem tensor_system_implies_dictionary [CharZero K] (m : GSWeyl.LT26.Model K)
    (hT : GSWeyl.LT26.TensorSystem m) (e : Fin 4) (c : GSWeyl.LT25.Sym K) (hid : ident m e c)
    (hb1 : GSWeyl.LT25.hypb1 c) (hb2 : GSWeyl.LT25.hypb2 c) (hb3 : GSWeyl.LT25.hypb3 c)
    (hB1 : GSWeyl.LT25.hypB1 c) (hB2 : GSWeyl.LT25.hypB2 c) (hB3 : GSWeyl.LT25.hypB3 c)
    (hI : GSWeyl.LT25.nvI c) (hJ : GSWeyl.LT25.nvJ c) (hD : GSWeyl.LT25.nvD c)
    (hz1 : GSWeyl.LT25.nvz1 c) (hz2 : GSWeyl.LT25.nvz2 c) (hz3 : GSWeyl.LT25.nvz3 c) :
    GSWeyl.LT25.concl1 c ∧ GSWeyl.LT25.concl2 c ∧ GSWeyl.LT25.concl3 c := by
  obtain ⟨hE1, hE2, hE3⟩ := (GSWeyl.LT26.tensor_system_iff_eigenframe m).1 hT e
  exact GSWeyl.LT25.dictionary_all c hb1 hb2 hb3 hB1 hB2 hB3
    (transfer_hypE1 m e c hid hE1) (transfer_hypE2 m e c hid hE2) (transfer_hypE3 m e c hid hE3)
    hI hJ hD hz1 hz2 hz3

end GSWeyl.LT27
