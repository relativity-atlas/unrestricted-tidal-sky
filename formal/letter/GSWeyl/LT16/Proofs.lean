import Mathlib
import GSWeyl.LT16.Statements

/-!
# GSWeyl.LT16: proofs of the statements of `GSWeyl/LT16/Statements.lean` (no statement is retyped)

Each theorem `X` has as its type the `Prop` definition `X_statement` of the statements file.

Where `i` enters: the identities that need `i * i = -1` are isolated in a few uniform lemmas (`jv_sq`, `factor_val`, `nij_tensorial`,
`W1_sq`, `invterm_W1`); everything else is `i`-free `simp`/`ring`.

Dependencies between the theorems: nij_tensorial uses jv_sq, D_jv_mul; nij_frame uses nij_tensorial; nij_mixed, T1_frame use
nij_frame and factor_val; T1_named, T1_full use T1_frame; nonvac uses T1_named and table_satisfiable; T2 uses W1_sq, wV_eq, wU_eq; T2_chain
uses T1_frame and T2; T2_contractions uses wV_eq, wU_eq, W3_eq; T3 uses invterm_W1; T3_inv uses T3; T4_back_inverse uses T3_inv;
T4_back_domain uses T3; T4_iff uses T1_frame, T1_full, T4_forward, T4_back_inverse.
-/

universe u

namespace GSWeyl.LT16

open GSWeyl.LT12

section aux

variable {R : Type*} [CommRing R]

lemma jv_sq {i : R} (hi : i * i = -1) (C : Fin 4) : jv i C * jv i C = -1 := by
  fin_cases C <;> simp [jv] <;> linear_combination hi

lemma jv_D {i : R} (D : Fin 4 → Derivation ℤ R R) (hD : ∀ A, D A i = 0) (A B : Fin 4) : D A (jv i B) = 0 := by
  fin_cases B <;> simp [jv, hD]

lemma D_jv_mul {i : R} (D : Fin 4 → Derivation ℤ R R) (hD : ∀ A, D A i = 0) (A C : Fin 4) (x : R) :
    D A (jv i C * x) = jv i C * D A x := by
  rw [Derivation.leibniz, jv_D D hD]
  simp only [smul_eq_mul]
  ring

/-- integer sign of the eigenvalue: `jv i C = sg C * i` -/
def sg (C : Fin 4) : ℤ := ![-1, 1, -1, 1] C

/-- the integer value of the factor `jA jB - jA jC - jB jC - 1` once `i * i = -1` -/
def fz (A B C : Fin 4) : ℤ := -(sg A * sg B) + sg A * sg C + sg B * sg C - 1

lemma factor_val {i : R} (hi : i * i = -1) (A B C : Fin 4) :
    jv i A * jv i B - jv i A * jv i C - jv i B * jv i C - 1 = ((fz A B C : ℤ) : R) := by
  fin_cases A <;> fin_cases B <;> fin_cases C <;> simp [jv, fz, sg] <;>
    first | linear_combination (-1) * hi | linear_combination 3 * hi

end aux

/-! ## T0 -/

theorem factor_abstract : factor_abstract_statement.{u} := by
  intro R _ M _ _ J br s hs hl hr X Y A B hX hY hbr hA hB
  have h1 : br (J X) (J Y) = (s * s) • A + (s * s) • B := by
    rw [hX, hY, hl, hr, hbr]
    module
  have h2 : J (br (J X) Y) = (s * s) • A + (-(s * s)) • B := by
    rw [hX, hl, hbr, map_smul, map_add, hA, hB]
    module
  have h3 : J (br X (J Y)) = (s * s) • A + (-(s * s)) • B := by
    rw [hY, hr, hbr, map_smul, map_add, hA, hB]
    module
  rw [h1, h2, h3, hbr, hs]
  module

theorem factor_cases : factor_cases_statement.{u} := by
  intro R _ s t hs
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 3 * hs
  · linear_combination (-1) * hs
  · linear_combination (-1) * hs

/-! ## T1 -/

theorem nij_tensorial : nij_tensorial_statement.{u} := by
  intro R _ i D c hi hD U V C
  have hC := jv_sq hi C
  simp only [nij, lieBr, Jm, D_jv_mul D hD, Fin.sum_univ_four]
  linear_combination
    ((V 0 * D 0 (U C) + V 1 * D 1 (U C) + V 2 * D 2 (U C) + V 3 * D 3 (U C))
      - (U 0 * D 0 (V C) + U 1 * D 1 (V C) + U 2 * D 2 (V C) + U 3 * D 3 (V C))) * hC

theorem nij_frame : nij_frame_statement.{u} := by
  intro R _ i D c hi hD A B C
  simp only [nijF]
  rw [nij_tensorial R i D c hi hD]
  simp [ev]

theorem nij_mixed : nij_mixed_statement.{u} := by
  intro R _ i D c hi hD A B h C
  rw [nij_frame R i D c hi hD, factor_val hi]
  rcases h with ⟨hA | hA, hB | hB⟩ | ⟨hA | hA, hB | hB⟩ <;> subst hA <;> subst hB <;>
    fin_cases C <;> simp [fz, sg]

theorem T1_frame : T1_frame_statement.{u} := by
  intro R _ i D c κ σ ν lam hi hD hdiag hT
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hT
  intro A B C
  rw [nij_frame R i D c hi hD, factor_val hi]
  fin_cases A <;> fin_cases B <;> fin_cases C <;> simp [fz, sg, ndict, hdiag, h1, h2, h3, h4, h5, h6, h7, h8]

theorem T1_named : T1_named_statement.{u} := by
  intro R _ i D c κ σ ν lam hi hD hdiag hT
  have h := T1_frame R i D c κ σ ν lam hi hD hdiag hT
  constructor
  · funext C
    have := h 0 2 C
    fin_cases C <;> simp [nijF, ndict] at this ⊢ <;> exact this
  · funext C
    have := h 1 3 C
    fin_cases C <;> simp [nijF, ndict] at this ⊢ <;> exact this

theorem T1_full : T1_full_statement.{u} := by
  intro R _ i D c κ σ ν lam hi hD hdiag hT U V C
  have h := T1_frame R i D c κ σ ν lam hi hD hdiag hT
  rw [nij_tensorial R i D c hi hD]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [← h A B C, nij_frame R i D c hi hD A B C]

theorem T1_b_components : T1_b_components_statement.{u} := by
  intro R _ κ σ ν lam
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [lowerN, ndict, bcov, gm, Fin.sum_univ_four]

theorem table_satisfiable : table_satisfiable_statement.{u} := by
  intro R _ κ σ ν lam
  refine ⟨?_, ?_⟩
  · simp [NPTable, ctab]
  · intro A C
    fin_cases A <;> simp [ctab]

theorem nonvac : nonvac_statement := by
  have hT := table_satisfiable ℂ 1 1 1 1
  have hN := (T1_named ℂ Complex.I (fun _ => (0 : Derivation ℤ ℂ ℂ)) (ctab (1 : ℂ) 1 1 1) 1 1 1 1 Complex.I_mul_I
    (by intro A; simp) hT.2 hT.1).1
  refine ⟨fun _ => 0, Complex.I_mul_I, ?_, hT.2, hT.1, ?_, ?_⟩
  · intro A; simp
  · simpa using hN
  · intro h
    have h1 := congrFun hN 1
    have h2 := congrFun h 1
    rw [h1] at h2
    simp at h2

/-! ## T2, T3 -/

section forms

variable {R : Type*} [CommRing R]

lemma wV_eq : (wV : Fin 4 → Fin 4 → R) = ![![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 1, 0, 0]] := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [wV, w11, flat, gm, ev]

lemma wU_eq : (wU : Fin 4 → Fin 4 → R) = ![![0, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]] := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [wU, w11, flat, gm, ev]

lemma W3_eq : (W3 : Fin 4 → Fin 4 → R) = ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]] := by
  funext a b
  fin_cases a <;> fin_cases b <;> simp [W3, w11, flat, gm, ev]

lemma W1_sq {i : R} (hi : i * i = -1) (a d b c : Fin 4) :
    W1 i a d * W1 i b c = -((wV a d - wU a d) * (wV b c - wU b c)) := by
  simp only [W1]
  linear_combination ((wV a d - wU a d) * (wV b c - wU b c)) * hi

lemma invterm_W1 (i : R) (Nl : Fin 4 → Fin 4 → Fin 4 → R) (e : Fin 4) :
    invterm Nl (W1 i) e = i * i * invterm Nl (fun a b => wV a b - wU a b) e := by
  simp only [invterm, rise2, contrN, up2, W1, Fin.sum_univ_four, gup]
  simp
  ring

end forms

theorem metric_inverse : metric_inverse_statement.{u} := by
  intro R _ a c
  fin_cases a <;> fin_cases c <;> simp [gm, gup, Fin.sum_univ_four]

theorem T2 : T2_statement.{u} := by
  intro R _ i hi κ σ ν lam a b c
  simp only [W1_sq hi]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [lowerN, braise, gup, gm, ndict, bcov, wV_eq, wU_eq, W2, Fin.sum_univ_four] <;> ring

theorem T2_chain : T2_chain_statement.{u} := by
  intro R _ i D c κ σ ν lam hi hD hdiag hT a b d'
  have h : nijF i D c = ndict κ σ ν lam := by
    funext A B C
    exact T1_frame R i D c κ σ ν lam hi hD hdiag hT A B C
  rw [h]
  exact T2 R i hi κ σ ν lam a b d'

theorem T2_contractions : T2_contractions_statement.{u} := by
  intro R _ i hi κ σ ν lam a
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases a <;>
    simp [contrN, up2, lowerN, Wdotb, braise, W1, W2, gup, gm, ndict, bcov, wV_eq, wU_eq, W3_eq, Fin.sum_univ_four] <;> ring

theorem T3 : T3_statement.{u} := by
  intro R _ i hi κ σ ν lam e
  rw [invterm_W1, hi]
  fin_cases e <;>
    simp [invterm, rise2, contrN, up2, lowerN, gup, gm, ndict, bcov, wV_eq, wU_eq, W2, Fin.sum_univ_four] <;> ring

theorem T3_inv : T3_inv_statement.{u} := by
  intro R _ i t hi ht κ σ ν lam e
  have h := T3 R i hi κ σ ν lam e
  calc bcov κ σ ν lam e = (t * 16) * bcov κ σ ν lam e := by rw [ht, one_mul]
    _ = t * (16 * bcov κ σ ν lam e) := by ring
    _ = _ := by rw [h]

/-! ## T4 -/

theorem T4_forward : T4_forward_statement.{u} := by
  intro R _ κ σ ν lam hb A B C
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  simp [bcov] at h0 h1 h2 h3
  simp [ndict, h0, h1, h2, h3]

theorem T4_back_inverse : T4_back_inverse_statement.{u} := by
  intro R _ i t hi ht κ σ ν lam hN e
  rw [T3_inv R i t hi ht κ σ ν lam e]
  have hz : lowerN (ndict κ σ ν lam) = fun _ _ _ => (0 : R) := by
    funext a b c
    exact hN a b c
  rw [hz]
  simp [invterm, contrN]

theorem T4_back_domain : T4_back_domain_statement.{u} := by
  intro R _ _ i hi h16 κ σ ν lam hN e
  have h := T3 R i hi κ σ ν lam e
  have hz : lowerN (ndict κ σ ν lam) = fun _ _ _ => (0 : R) := by
    funext a b c
    exact hN a b c
  have h0 : invterm (fun _ _ _ => (0 : R)) (W1 i) e - invterm (fun _ _ _ => (0 : R)) W2 e = 0 := by
    simp [invterm, contrN]
  rw [hz, h0] at h
  exact (mul_eq_zero.mp h).resolve_left h16

theorem T4_iff : T4_iff_statement.{u} := by
  intro R _ i t D c κ σ ν lam hi ht hD hdiag hT
  constructor
  · intro hall
    have hn : ∀ A B C, ndict κ σ ν lam A B C = 0 := fun A B C => by
      rw [← T1_frame R i D c κ σ ν lam hi hD hdiag hT A B C]
      exact hall (ev A) (ev B) C
    refine T4_back_inverse R i t hi ht κ σ ν lam ?_
    intro a b c
    simp [lowerN, hn]
  · intro hb U V C
    have hn := T4_forward R κ σ ν lam hb
    rw [T1_full R i D c κ σ ν lam hi hD hdiag hT]
    simp [hn]

theorem T4_halves : T4_halves_statement.{u} := by
  intro R _ t ht κ σ ν lam
  have key : ∀ x : R, 4 * x = 0 → x = 0 := fun x hx => by
    calc x = (t * 4) * x := by rw [ht, one_mul]
      _ = t * (4 * x) := by ring
      _ = 0 := by rw [hx, mul_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    have h1 : 4 * κ = 0 := by simpa [ndict] using h 1
    have h3 : -4 * σ = 0 := by simpa [ndict] using h 3
    exact ⟨key κ h1, key σ (by linear_combination -h3)⟩
  · rintro ⟨hκ, hσ⟩ C
    simp [ndict, hκ, hσ]
  · intro h
    have h0 : -4 * ν = 0 := by simpa [ndict] using h 0
    have h2 : 4 * lam = 0 := by simpa [ndict] using h 2
    exact ⟨key ν (by linear_combination -h0), key lam h2⟩
  · rintro ⟨hν, hl⟩ C
    simp [ndict, hν, hl]

end GSWeyl.LT16
