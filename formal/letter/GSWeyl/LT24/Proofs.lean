import Mathlib
import GSWeyl.LT24.Statements
/-!
# LT24: proofs of H2 on the three branches by unfolding the index sums

`s_inv`: from `s ^ 2 = 2`, `s⁻¹ = s / 2`. For each branch i = 1,2,3 the theorem `H2_branchi` is proved for every component a by
`fin_cases a`, then `simp only` unfolding the definitions of Statements.lean down to the 24 symbols (sums via `Fin.sum_univ_four`,
array entries via `Matrix.cons_val_*`, zero terms dropped), then `ring_nf`, then the powers of `s` and `I` are reduced with
`s ^ 2 = 2` (and its consequences `s ^ 3 = 2 s`, `s ^ 4 = 4`, ...) and `Complex.I_sq` (`I ^ 2 = -1`), then `ring_nf` closes it.
No placeholder, no extra axiom, no native-code decision, no decision procedure on reals.
Also here: the antisymmetry of the array, the inverse property of the metrics, and `U_build1/2/3` (the table `U` equals the
construction `Ubuilt` from theta^0 ^ theta^i and the FS Hodge star).
-/

set_option linter.unusedSimpArgs false

noncomputable section

namespace GSWeyl.LT24

theorem s_inv (c : Conn) (hs : c.s ^ 2 = 2) : c.s⁻¹ = c.s / 2 := by
  have h1 : c.s * (c.s / 2) = 1 := by linear_combination hs / 2
  exact inv_eq_of_mul_eq_one_right h1

/-- the array is antisymmetric in its first two indices (by construction from the 24 symbols). -/
theorem wl_antisymm (c : Conn) (a b d : Fin 4) : wl c a b d = - wl c b a d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [wl]

/-- g_FS g_FS^(-1) = 1. -/
theorem gFS_mul_gFSi (a c : Fin 4) : ∑ b, gFS a b * gFSi b c = E a c := by
  fin_cases a <;> fin_cases c <;> simp [gFS, gFSi, E, Fin.sum_univ_four]

/-- eta eta^(-1) = 1. -/
theorem eta_mul_etaI (a c : Fin 4) : ∑ b, eta a b * etaI b c = E a c := by
  fin_cases a <;> fin_cases c <;> simp [eta, etaI, E, Fin.sum_univ_four]

/-- g_FS = -eta. -/
theorem gFS_eq_neg_eta (a b : Fin 4) : gFS a b = - eta a b := by
  fin_cases a <;> fin_cases b <;> simp [gFS, eta]

/-- the table `U` of branch 1 equals the construction `Ubuilt` (theta^0 ^ theta^1 and the FS Hodge star). -/
theorem U_build1 (c : Conn) (hs : c.s ^ 2 = 2) : ∀ a b : Fin 4, U c 1 a b = Ubuilt c 1 a b := by
  have hi := s_inv c hs
  intro a b
  fin_cases a <;> fin_cases b <;>
  · simp [Ubuilt, wedge, theta, gFS, starFS, eps4, eta, gFSi, U, Fin.sum_univ_four, div_eq_mul_inv, hi] <;> ring

/-- the table `U` of branch 2 equals the construction `Ubuilt` (theta^0 ^ theta^2 and the FS Hodge star). -/
theorem U_build2 (c : Conn) (hs : c.s ^ 2 = 2) : ∀ a b : Fin 4, U c 2 a b = Ubuilt c 2 a b := by
  have hi := s_inv c hs
  intro a b
  fin_cases a <;> fin_cases b <;>
  · simp [Ubuilt, wedge, theta, gFS, starFS, eps4, eta, gFSi, U, Fin.sum_univ_four, div_eq_mul_inv, hi] <;> ring

/-- the table `U` of branch 3 equals the construction `Ubuilt` (theta^0 ^ theta^3 and the FS Hodge star). -/
theorem U_build3 (c : Conn) (hs : c.s ^ 2 = 2) : ∀ a b : Fin 4, U c 3 a b = Ubuilt c 3 a b := by
  have hi := s_inv c hs
  intro a b
  fin_cases a <;> fin_cases b <;>
  · simp [Ubuilt, wedge, theta, gFS, starFS, eps4, eta, gFSi, U, Fin.sum_univ_four, div_eq_mul_inv, hi] <;> ring

set_option maxHeartbeats 4000000 in
/-- H2 on branch 1: b_1 = -(lambda^FS_2 - lambda^FS_3), all four components. -/
theorem H2_branch1 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 1 2 3 := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  intro a
  fin_cases a <;>
  · simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
    ring_nf
    simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4]
    ring_nf

set_option maxHeartbeats 4000000 in
/-- H2 on branch 2: b_2 = -(lambda^FS_3 - lambda^FS_1), all four components. -/
theorem H2_branch2 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 2 3 1 := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  intro a
  fin_cases a <;>
  · simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
    ring_nf
    simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4]
    ring_nf

set_option maxHeartbeats 4000000 in
/-- H2 on branch 3: b_3 = -(lambda^FS_1 - lambda^FS_2), all four components. -/
theorem H2_branch3 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 3 1 2 := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  intro a
  fin_cases a <;>
  · simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
    ring_nf
    simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4]
    ring_nf

end GSWeyl.LT24

end
