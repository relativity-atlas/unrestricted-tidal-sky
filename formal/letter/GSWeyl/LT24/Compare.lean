import Mathlib
import GSWeyl.LT22.All
import GSWeyl.LT24.Statements
import GSWeyl.LT24.Proofs
/-!
# LT24: comparator against LT22

`toLT22 c` is the same 24 symbols and the same `s`, as an element of `GSWeyl.LT22.Conn`. For `s ^ 2 = 2` every LT24 object (a finite
index sum) equals the corresponding collected form of LT22 (imported from `GSWeyl.LT22.Statements`, not copied): the 6 independent
components of U_i, the 12 components of delta U_i, of lambda^FS_i and of b_i, and the 12 NP spin coefficients. Consequently
`compare_H2_n : H2stmt c i j k <-> GSWeyl.LT22.H2stmt{n} (toLT22 c)`: the LT24 statement and the LT22 statement are equivalent, and the
LT22 statement follows from the LT24 theorem (and conversely).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section

namespace GSWeyl.LT24

/-- the same symbols as an element of the LT22 structure. -/
def toLT22 (c : Conn) : GSWeyl.LT22.Conn where
  w010 := c.w010
  w011 := c.w011
  w012 := c.w012
  w013 := c.w013
  w020 := c.w020
  w021 := c.w021
  w022 := c.w022
  w023 := c.w023
  w030 := c.w030
  w031 := c.w031
  w032 := c.w032
  w033 := c.w033
  w120 := c.w120
  w121 := c.w121
  w122 := c.w122
  w123 := c.w123
  w130 := c.w130
  w131 := c.w131
  w132 := c.w132
  w133 := c.w133
  w230 := c.w230
  w231 := c.w231
  w232 := c.w232
  w233 := c.w233
  s := c.s

set_option maxHeartbeats 4000000 in
theorem cmp_U1_01 (c : Conn) (hs : c.s ^ 2 = 2) : U c 1 0 1 = GSWeyl.LT22.U1_01 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_U1_23 (c : Conn) (hs : c.s ^ 2 = 2) : U c 1 2 3 = GSWeyl.LT22.U1_23 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU1_0 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 1 0 = GSWeyl.LT22.dU1_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU1_1 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 1 1 = GSWeyl.LT22.dU1_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU1_2 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 1 2 = GSWeyl.LT22.dU1_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU1_3 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 1 3 = GSWeyl.LT22.dU1_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS1_0 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 1 0 = GSWeyl.LT22.lamFS1_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS1_1 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 1 1 = GSWeyl.LT22.lamFS1_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS1_2 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 1 2 = GSWeyl.LT22.lamFS1_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS1_3 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 1 3 = GSWeyl.LT22.lamFS1_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_kap1 (c : Conn) (hs : c.s ^ 2 = 2) : kapNP c 1 2 3 = GSWeyl.LT22.kap1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_sig1 (c : Conn) (hs : c.s ^ 2 = 2) : sigNP c 1 2 3 = GSWeyl.LT22.sig1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_nu1 (c : Conn) (hs : c.s ^ 2 = 2) : nuNP c 1 2 3 = GSWeyl.LT22.nu1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamNP1 (c : Conn) (hs : c.s ^ 2 = 2) : lamNP c 1 2 3 = GSWeyl.LT22.lamNP1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC1_0 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 1 2 3 0 = GSWeyl.LT22.bC1_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC1_1 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 1 2 3 1 = GSWeyl.LT22.bC1_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC1_2 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 1 2 3 2 = GSWeyl.LT22.bC1_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC1_3 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 1 2 3 3 = GSWeyl.LT22.bC1_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_U2_02 (c : Conn) (hs : c.s ^ 2 = 2) : U c 2 0 2 = GSWeyl.LT22.U2_02 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_U2_13 (c : Conn) (hs : c.s ^ 2 = 2) : U c 2 1 3 = GSWeyl.LT22.U2_13 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU2_0 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 2 0 = GSWeyl.LT22.dU2_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU2_1 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 2 1 = GSWeyl.LT22.dU2_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU2_2 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 2 2 = GSWeyl.LT22.dU2_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU2_3 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 2 3 = GSWeyl.LT22.dU2_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS2_0 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 2 0 = GSWeyl.LT22.lamFS2_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS2_1 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 2 1 = GSWeyl.LT22.lamFS2_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS2_2 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 2 2 = GSWeyl.LT22.lamFS2_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS2_3 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 2 3 = GSWeyl.LT22.lamFS2_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_kap2 (c : Conn) (hs : c.s ^ 2 = 2) : kapNP c 2 3 1 = GSWeyl.LT22.kap2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_sig2 (c : Conn) (hs : c.s ^ 2 = 2) : sigNP c 2 3 1 = GSWeyl.LT22.sig2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_nu2 (c : Conn) (hs : c.s ^ 2 = 2) : nuNP c 2 3 1 = GSWeyl.LT22.nu2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamNP2 (c : Conn) (hs : c.s ^ 2 = 2) : lamNP c 2 3 1 = GSWeyl.LT22.lamNP2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC2_0 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 2 3 1 0 = GSWeyl.LT22.bC2_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC2_1 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 2 3 1 1 = GSWeyl.LT22.bC2_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC2_2 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 2 3 1 2 = GSWeyl.LT22.bC2_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC2_3 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 2 3 1 3 = GSWeyl.LT22.bC2_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_U3_03 (c : Conn) (hs : c.s ^ 2 = 2) : U c 3 0 3 = GSWeyl.LT22.U3_03 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_U3_12 (c : Conn) (hs : c.s ^ 2 = 2) : U c 3 1 2 = GSWeyl.LT22.U3_12 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU3_0 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 3 0 = GSWeyl.LT22.dU3_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU3_1 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 3 1 = GSWeyl.LT22.dU3_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU3_2 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 3 2 = GSWeyl.LT22.dU3_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_dU3_3 (c : Conn) (hs : c.s ^ 2 = 2) : dU c 3 3 = GSWeyl.LT22.dU3_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS3_0 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 3 0 = GSWeyl.LT22.lamFS3_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS3_1 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 3 1 = GSWeyl.LT22.lamFS3_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS3_2 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 3 2 = GSWeyl.LT22.lamFS3_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamFS3_3 (c : Conn) (hs : c.s ^ 2 = 2) : lamFS c 3 3 = GSWeyl.LT22.lamFS3_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_kap3 (c : Conn) (hs : c.s ^ 2 = 2) : kapNP c 3 1 2 = GSWeyl.LT22.kap3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_sig3 (c : Conn) (hs : c.s ^ 2 = 2) : sigNP c 3 1 2 = GSWeyl.LT22.sig3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_nu3 (c : Conn) (hs : c.s ^ 2 = 2) : nuNP c 3 1 2 = GSWeyl.LT22.nu3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_lamNP3 (c : Conn) (hs : c.s ^ 2 = 2) : lamNP c 3 1 2 = GSWeyl.LT22.lamNP3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC3_0 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 3 1 2 0 = GSWeyl.LT22.bC3_0 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC3_1 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 3 1 2 1 = GSWeyl.LT22.bC3_1 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC3_2 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 3 1 2 2 = GSWeyl.LT22.bC3_2 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

set_option maxHeartbeats 4000000 in
theorem cmp_bC3_3 (c : Conn) (hs : c.s ^ 2 = 2) : bC c 3 1 2 3 = GSWeyl.LT22.bC3_3 (toLT22 c) := by
  have hi := s_inv c hs
  have hs3 : c.s ^ 3 = 2 * c.s := by linear_combination c.s * hs
  have hs4 : c.s ^ 4 = 4 := by linear_combination (c.s ^ 2 + 2) * hs
  have hs5 : c.s ^ 5 = 4 * c.s := by linear_combination (c.s ^ 3 + 2 * c.s) * hs
  have hs6 : c.s ^ 6 = 8 := by linear_combination (c.s ^ 4 + 2 * c.s ^ 2 + 4) * hs
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  simp only [bC, lamNP, sigNP, nuNP, kapNP, sc, nablaV, wu, lamFS, Uapp, dU, nablaU, U, lv, nv, mv, mbv, low, wl, etaI, gFSi, eta, E, GSWeyl.LT22.kap1, GSWeyl.LT22.sig1, GSWeyl.LT22.nu1, GSWeyl.LT22.lamNP1, GSWeyl.LT22.bC1_0, GSWeyl.LT22.dU1_0, GSWeyl.LT22.lamFS1_0, GSWeyl.LT22.bC1_1, GSWeyl.LT22.dU1_1, GSWeyl.LT22.lamFS1_1, GSWeyl.LT22.bC1_2, GSWeyl.LT22.dU1_2, GSWeyl.LT22.lamFS1_2, GSWeyl.LT22.bC1_3, GSWeyl.LT22.dU1_3, GSWeyl.LT22.lamFS1_3, GSWeyl.LT22.U1_01, GSWeyl.LT22.U1_23, GSWeyl.LT22.kap2, GSWeyl.LT22.sig2, GSWeyl.LT22.nu2, GSWeyl.LT22.lamNP2, GSWeyl.LT22.bC2_0, GSWeyl.LT22.dU2_0, GSWeyl.LT22.lamFS2_0, GSWeyl.LT22.bC2_1, GSWeyl.LT22.dU2_1, GSWeyl.LT22.lamFS2_1, GSWeyl.LT22.bC2_2, GSWeyl.LT22.dU2_2, GSWeyl.LT22.lamFS2_2, GSWeyl.LT22.bC2_3, GSWeyl.LT22.dU2_3, GSWeyl.LT22.lamFS2_3, GSWeyl.LT22.U2_02, GSWeyl.LT22.U2_13, GSWeyl.LT22.kap3, GSWeyl.LT22.sig3, GSWeyl.LT22.nu3, GSWeyl.LT22.lamNP3, GSWeyl.LT22.bC3_0, GSWeyl.LT22.dU3_0, GSWeyl.LT22.lamFS3_0, GSWeyl.LT22.bC3_1, GSWeyl.LT22.dU3_1, GSWeyl.LT22.lamFS3_1, GSWeyl.LT22.bC3_2, GSWeyl.LT22.dU3_2, GSWeyl.LT22.lamFS3_2, GSWeyl.LT22.bC3_3, GSWeyl.LT22.dU3_3, GSWeyl.LT22.lamFS3_3, GSWeyl.LT22.U3_03, GSWeyl.LT22.U3_12, toLT22, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub,
    mul_one, one_mul, mul_neg, neg_mul, neg_neg, sub_neg_eq_add, div_eq_mul_inv, hi]
  all_goals ring_nf
  all_goals (try simp only [hs, hs3, hs4, hs5, hs6, Complex.I_sq, hI3, hI4])
  all_goals ring_nf

/-- the LT24 statement of branch 1 is equivalent to the LT22 statement `H2stmt1` of the same symbols. -/
theorem compare_H2_1 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 1 2 3 ↔ GSWeyl.LT22.H2stmt1 (toLT22 c) := by
  unfold H2stmt GSWeyl.LT22.H2stmt1
  constructor
  · intro h
    have f0 : GSWeyl.LT22.bC1_0 (toLT22 c) = -(GSWeyl.LT22.lamFS2_0 (toLT22 c) - GSWeyl.LT22.lamFS3_0 (toLT22 c)) := by
      have h := h 0
      rw [cmp_bC1_0 c hs, cmp_lamFS2_0 c hs, cmp_lamFS3_0 c hs] at h
      exact h
    have f1 : GSWeyl.LT22.bC1_1 (toLT22 c) = -(GSWeyl.LT22.lamFS2_1 (toLT22 c) - GSWeyl.LT22.lamFS3_1 (toLT22 c)) := by
      have h := h 1
      rw [cmp_bC1_1 c hs, cmp_lamFS2_1 c hs, cmp_lamFS3_1 c hs] at h
      exact h
    have f2 : GSWeyl.LT22.bC1_2 (toLT22 c) = -(GSWeyl.LT22.lamFS2_2 (toLT22 c) - GSWeyl.LT22.lamFS3_2 (toLT22 c)) := by
      have h := h 2
      rw [cmp_bC1_2 c hs, cmp_lamFS2_2 c hs, cmp_lamFS3_2 c hs] at h
      exact h
    have f3 : GSWeyl.LT22.bC1_3 (toLT22 c) = -(GSWeyl.LT22.lamFS2_3 (toLT22 c) - GSWeyl.LT22.lamFS3_3 (toLT22 c)) := by
      have h := h 3
      rw [cmp_bC1_3 c hs, cmp_lamFS2_3 c hs, cmp_lamFS3_3 c hs] at h
      exact h
    exact ⟨f0, f1, f2, f3⟩
  · intro h
    have g0 : bC c 1 2 3 0 = -(lamFS c 2 0 - lamFS c 3 0) := by
      rw [cmp_bC1_0 c hs, cmp_lamFS2_0 c hs, cmp_lamFS3_0 c hs]
      exact h.1
    have g1 : bC c 1 2 3 1 = -(lamFS c 2 1 - lamFS c 3 1) := by
      rw [cmp_bC1_1 c hs, cmp_lamFS2_1 c hs, cmp_lamFS3_1 c hs]
      exact h.2.1
    have g2 : bC c 1 2 3 2 = -(lamFS c 2 2 - lamFS c 3 2) := by
      rw [cmp_bC1_2 c hs, cmp_lamFS2_2 c hs, cmp_lamFS3_2 c hs]
      exact h.2.2.1
    have g3 : bC c 1 2 3 3 = -(lamFS c 2 3 - lamFS c 3 3) := by
      rw [cmp_bC1_3 c hs, cmp_lamFS2_3 c hs, cmp_lamFS3_3 c hs]
      exact h.2.2.2
    intro a
    fin_cases a
    exacts [g0, g1, g2, g3]

/-- LT24 theorem => LT22 statement, branch 1. -/
theorem LT22_of_LT24_1 (c : Conn) (hs : c.s ^ 2 = 2) (h : H2stmt c 1 2 3) : GSWeyl.LT22.H2stmt1 (toLT22 c) :=
  (compare_H2_1 c hs).1 h

/-- LT22 theorem => LT24 statement, branch 1 (the LT22 certificate transported along the comparator). -/
theorem LT24_of_LT22_1 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 1 2 3 :=
  (compare_H2_1 c hs).2 (GSWeyl.LT22.H2_branch1 (toLT22 c) hs)

/-- the LT24 statement of branch 2 is equivalent to the LT22 statement `H2stmt2` of the same symbols. -/
theorem compare_H2_2 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 2 3 1 ↔ GSWeyl.LT22.H2stmt2 (toLT22 c) := by
  unfold H2stmt GSWeyl.LT22.H2stmt2
  constructor
  · intro h
    have f0 : GSWeyl.LT22.bC2_0 (toLT22 c) = -(GSWeyl.LT22.lamFS3_0 (toLT22 c) - GSWeyl.LT22.lamFS1_0 (toLT22 c)) := by
      have h := h 0
      rw [cmp_bC2_0 c hs, cmp_lamFS3_0 c hs, cmp_lamFS1_0 c hs] at h
      exact h
    have f1 : GSWeyl.LT22.bC2_1 (toLT22 c) = -(GSWeyl.LT22.lamFS3_1 (toLT22 c) - GSWeyl.LT22.lamFS1_1 (toLT22 c)) := by
      have h := h 1
      rw [cmp_bC2_1 c hs, cmp_lamFS3_1 c hs, cmp_lamFS1_1 c hs] at h
      exact h
    have f2 : GSWeyl.LT22.bC2_2 (toLT22 c) = -(GSWeyl.LT22.lamFS3_2 (toLT22 c) - GSWeyl.LT22.lamFS1_2 (toLT22 c)) := by
      have h := h 2
      rw [cmp_bC2_2 c hs, cmp_lamFS3_2 c hs, cmp_lamFS1_2 c hs] at h
      exact h
    have f3 : GSWeyl.LT22.bC2_3 (toLT22 c) = -(GSWeyl.LT22.lamFS3_3 (toLT22 c) - GSWeyl.LT22.lamFS1_3 (toLT22 c)) := by
      have h := h 3
      rw [cmp_bC2_3 c hs, cmp_lamFS3_3 c hs, cmp_lamFS1_3 c hs] at h
      exact h
    exact ⟨f0, f1, f2, f3⟩
  · intro h
    have g0 : bC c 2 3 1 0 = -(lamFS c 3 0 - lamFS c 1 0) := by
      rw [cmp_bC2_0 c hs, cmp_lamFS3_0 c hs, cmp_lamFS1_0 c hs]
      exact h.1
    have g1 : bC c 2 3 1 1 = -(lamFS c 3 1 - lamFS c 1 1) := by
      rw [cmp_bC2_1 c hs, cmp_lamFS3_1 c hs, cmp_lamFS1_1 c hs]
      exact h.2.1
    have g2 : bC c 2 3 1 2 = -(lamFS c 3 2 - lamFS c 1 2) := by
      rw [cmp_bC2_2 c hs, cmp_lamFS3_2 c hs, cmp_lamFS1_2 c hs]
      exact h.2.2.1
    have g3 : bC c 2 3 1 3 = -(lamFS c 3 3 - lamFS c 1 3) := by
      rw [cmp_bC2_3 c hs, cmp_lamFS3_3 c hs, cmp_lamFS1_3 c hs]
      exact h.2.2.2
    intro a
    fin_cases a
    exacts [g0, g1, g2, g3]

/-- LT24 theorem => LT22 statement, branch 2. -/
theorem LT22_of_LT24_2 (c : Conn) (hs : c.s ^ 2 = 2) (h : H2stmt c 2 3 1) : GSWeyl.LT22.H2stmt2 (toLT22 c) :=
  (compare_H2_2 c hs).1 h

/-- LT22 theorem => LT24 statement, branch 2 (the LT22 certificate transported along the comparator). -/
theorem LT24_of_LT22_2 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 2 3 1 :=
  (compare_H2_2 c hs).2 (GSWeyl.LT22.H2_branch2 (toLT22 c) hs)

/-- the LT24 statement of branch 3 is equivalent to the LT22 statement `H2stmt3` of the same symbols. -/
theorem compare_H2_3 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 3 1 2 ↔ GSWeyl.LT22.H2stmt3 (toLT22 c) := by
  unfold H2stmt GSWeyl.LT22.H2stmt3
  constructor
  · intro h
    have f0 : GSWeyl.LT22.bC3_0 (toLT22 c) = -(GSWeyl.LT22.lamFS1_0 (toLT22 c) - GSWeyl.LT22.lamFS2_0 (toLT22 c)) := by
      have h := h 0
      rw [cmp_bC3_0 c hs, cmp_lamFS1_0 c hs, cmp_lamFS2_0 c hs] at h
      exact h
    have f1 : GSWeyl.LT22.bC3_1 (toLT22 c) = -(GSWeyl.LT22.lamFS1_1 (toLT22 c) - GSWeyl.LT22.lamFS2_1 (toLT22 c)) := by
      have h := h 1
      rw [cmp_bC3_1 c hs, cmp_lamFS1_1 c hs, cmp_lamFS2_1 c hs] at h
      exact h
    have f2 : GSWeyl.LT22.bC3_2 (toLT22 c) = -(GSWeyl.LT22.lamFS1_2 (toLT22 c) - GSWeyl.LT22.lamFS2_2 (toLT22 c)) := by
      have h := h 2
      rw [cmp_bC3_2 c hs, cmp_lamFS1_2 c hs, cmp_lamFS2_2 c hs] at h
      exact h
    have f3 : GSWeyl.LT22.bC3_3 (toLT22 c) = -(GSWeyl.LT22.lamFS1_3 (toLT22 c) - GSWeyl.LT22.lamFS2_3 (toLT22 c)) := by
      have h := h 3
      rw [cmp_bC3_3 c hs, cmp_lamFS1_3 c hs, cmp_lamFS2_3 c hs] at h
      exact h
    exact ⟨f0, f1, f2, f3⟩
  · intro h
    have g0 : bC c 3 1 2 0 = -(lamFS c 1 0 - lamFS c 2 0) := by
      rw [cmp_bC3_0 c hs, cmp_lamFS1_0 c hs, cmp_lamFS2_0 c hs]
      exact h.1
    have g1 : bC c 3 1 2 1 = -(lamFS c 1 1 - lamFS c 2 1) := by
      rw [cmp_bC3_1 c hs, cmp_lamFS1_1 c hs, cmp_lamFS2_1 c hs]
      exact h.2.1
    have g2 : bC c 3 1 2 2 = -(lamFS c 1 2 - lamFS c 2 2) := by
      rw [cmp_bC3_2 c hs, cmp_lamFS1_2 c hs, cmp_lamFS2_2 c hs]
      exact h.2.2.1
    have g3 : bC c 3 1 2 3 = -(lamFS c 1 3 - lamFS c 2 3) := by
      rw [cmp_bC3_3 c hs, cmp_lamFS1_3 c hs, cmp_lamFS2_3 c hs]
      exact h.2.2.2
    intro a
    fin_cases a
    exacts [g0, g1, g2, g3]

/-- LT24 theorem => LT22 statement, branch 3. -/
theorem LT22_of_LT24_3 (c : Conn) (hs : c.s ^ 2 = 2) (h : H2stmt c 3 1 2) : GSWeyl.LT22.H2stmt3 (toLT22 c) :=
  (compare_H2_3 c hs).1 h

/-- LT22 theorem => LT24 statement, branch 3 (the LT22 certificate transported along the comparator). -/
theorem LT24_of_LT22_3 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt c 3 1 2 :=
  (compare_H2_3 c hs).2 (GSWeyl.LT22.H2_branch3 (toLT22 c) hs)

end GSWeyl.LT24

end
