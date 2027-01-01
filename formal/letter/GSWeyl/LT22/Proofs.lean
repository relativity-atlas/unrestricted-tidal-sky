import Mathlib
import GSWeyl.LT22.Statements

/-!
# LT22: proofs of the three branch identities H2_branch1, H2_branch2, H2_branch3

Each component identity is closed by `linear_combination q1 * hs + q2 * Complex.I_sq`, where `hs : s ^ 2 = 2`, `Complex.I_sq : I ^ 2 = -1`
and (q1, q2) are the quotients of (lhs - rhs) by (s^2 - 2) and (I^2 + 1), computed by `near-typeD/phase15/lt22/src/gen_lt22_v1.py`
(the certificate is only a hint: Lean's `ring` checks the whole identity).  No placeholder, no extra axiom, no native-code decision.
-/

noncomputable section

namespace GSWeyl.LT22

theorem H2_branch1 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt1 c := by
  unfold H2stmt1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [U2_02, U2_13, U3_03, U3_12, bC1_0, bC1_1, bC1_2, bC1_3, dU2_0, dU2_1, dU2_2, dU2_3, dU3_0, dU3_1, dU3_2, dU3_3, kap1, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP1, nu1, sig1]
    linear_combination (-Complex.I^2*c.s^2*c.w033/8 - Complex.I^2*c.w033/4 + Complex.I*c.s^2*c.w123/8 + Complex.I*c.s^2*c.w132/8 - c.s^2*c.w022/8 - c.w033/4) * hs + (-c.w033/2) * Complex.I_sq
  · simp only [U2_02, U2_13, U3_03, U3_12, bC1_0, bC1_1, bC1_2, bC1_3, dU2_0, dU2_1, dU2_2, dU2_3, dU3_0, dU3_1, dU3_2, dU3_3, kap1, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP1, nu1, sig1]
    linear_combination (Complex.I^2*c.s^2*c.w133/8 + Complex.I^2*c.w122/4 - Complex.I*c.s^2*c.w023/8 - Complex.I*c.s^2*c.w032/8 + c.s^2*c.w122/8 + c.w122/4) * hs + (c.w122/2) * Complex.I_sq
  · simp only [U2_02, U2_13, U3_03, U3_12, bC1_0, bC1_1, bC1_2, bC1_3, dU2_0, dU2_1, dU2_2, dU2_3, dU3_0, dU3_1, dU3_2, dU3_3, kap1, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP1, nu1, sig1]
    linear_combination (-Complex.I^2*c.w020/4 - Complex.I^2*c.w233/4 + Complex.I*c.s^2*c.w031/8 + Complex.I*c.s^2*c.w130/8 - c.s^2*c.w020/8 - c.s^2*c.w121/8 - c.w020/4 - c.w233/4) * hs + (-c.w020/2 - c.w233/2) * Complex.I_sq
  · simp only [U2_02, U2_13, U3_03, U3_12, bC1_0, bC1_1, bC1_2, bC1_3, dU2_0, dU2_1, dU2_2, dU2_3, dU3_0, dU3_1, dU3_2, dU3_3, kap1, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP1, nu1, sig1]
    linear_combination (-Complex.I^2*c.s^2*c.w030/8 - Complex.I^2*c.s^2*c.w131/8 - Complex.I^2*c.w131/4 - Complex.I^2*c.w232/4 + Complex.I*c.s^2*c.w021/8 + Complex.I*c.s^2*c.w120/8 - c.w131/4 - c.w232/4) * hs + (-c.w131/2 - c.w232/2) * Complex.I_sq

theorem H2_branch2 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt2 c := by
  unfold H2stmt2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [U1_01, U1_23, U3_03, U3_12, bC2_0, bC2_1, bC2_2, bC2_3, dU1_0, dU1_1, dU1_2, dU1_3, dU3_0, dU3_1, dU3_2, dU3_3, kap2, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP2, nu2, sig2]
    linear_combination (-Complex.I^2*c.s^2*c.w011/8 - Complex.I^2*c.w011/4 - Complex.I*c.s^2*c.w123/8 + Complex.I*c.s^2*c.w231/8 - c.s^2*c.w033/8 - c.w011/4) * hs + (-c.w011/2) * Complex.I_sq
  · simp only [U1_01, U1_23, U3_03, U3_12, bC2_0, bC2_1, bC2_2, bC2_3, dU1_0, dU1_1, dU1_2, dU1_3, dU3_0, dU3_1, dU3_2, dU3_3, kap2, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP2, nu2, sig2]
    linear_combination (-Complex.I^2*c.s^2*c.w010/8 + Complex.I^2*c.s^2*c.w122/8 + Complex.I^2*c.w122/4 + Complex.I^2*c.w133/4 + Complex.I*c.s^2*c.w032/8 + Complex.I*c.s^2*c.w230/8 + c.w122/4 + c.w133/4) * hs + (c.w122/2 + c.w133/2) * Complex.I_sq
  · simp only [U1_01, U1_23, U3_03, U3_12, bC2_0, bC2_1, bC2_2, bC2_3, dU1_0, dU1_1, dU1_2, dU1_3, dU3_0, dU3_1, dU3_2, dU3_3, kap2, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP2, nu2, sig2]
    linear_combination (-Complex.I^2*c.s^2*c.w121/8 + Complex.I^2*c.w233/4 - Complex.I*c.s^2*c.w013/8 - Complex.I*c.s^2*c.w031/8 + c.s^2*c.w233/8 + c.w233/4) * hs + (c.w233/2) * Complex.I_sq
  · simp only [U1_01, U1_23, U3_03, U3_12, bC2_0, bC2_1, bC2_2, bC2_3, dU1_0, dU1_1, dU1_2, dU1_3, dU3_0, dU3_1, dU3_2, dU3_3, kap2, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS3_0, lamFS3_1, lamFS3_2, lamFS3_3, lamNP2, nu2, sig2]
    linear_combination (-Complex.I^2*c.w030/4 + Complex.I^2*c.w131/4 + Complex.I*c.s^2*c.w012/8 - Complex.I*c.s^2*c.w120/8 - c.s^2*c.w030/8 - c.s^2*c.w232/8 - c.w030/4 + c.w131/4) * hs + (-c.w030/2 + c.w131/2) * Complex.I_sq

theorem H2_branch3 (c : Conn) (hs : c.s ^ 2 = 2) : H2stmt3 c := by
  unfold H2stmt3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [U1_01, U1_23, U2_02, U2_13, bC3_0, bC3_1, bC3_2, bC3_3, dU1_0, dU1_1, dU1_2, dU1_3, dU2_0, dU2_1, dU2_2, dU2_3, kap3, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamNP3, nu3, sig3]
    linear_combination (-Complex.I^2*c.s^2*c.w022/8 - Complex.I^2*c.w022/4 - Complex.I*c.s^2*c.w132/8 - Complex.I*c.s^2*c.w231/8 - c.s^2*c.w011/8 - c.w022/4) * hs + (-c.w022/2) * Complex.I_sq
  · simp only [U1_01, U1_23, U2_02, U2_13, bC3_0, bC3_1, bC3_2, bC3_3, dU1_0, dU1_1, dU1_2, dU1_3, dU2_0, dU2_1, dU2_2, dU2_3, kap3, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamNP3, nu3, sig3]
    linear_combination (-Complex.I^2*c.w010/4 - Complex.I^2*c.w122/4 + Complex.I*c.s^2*c.w023/8 - Complex.I*c.s^2*c.w230/8 - c.s^2*c.w010/8 + c.s^2*c.w133/8 - c.w010/4 - c.w122/4) * hs + (-c.w010/2 - c.w122/2) * Complex.I_sq
  · simp only [U1_01, U1_23, U2_02, U2_13, bC3_0, bC3_1, bC3_2, bC3_3, dU1_0, dU1_1, dU1_2, dU1_3, dU2_0, dU2_1, dU2_2, dU2_3, kap3, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamNP3, nu3, sig3]
    linear_combination (-Complex.I^2*c.s^2*c.w020/8 + Complex.I^2*c.s^2*c.w233/8 - Complex.I^2*c.w121/4 + Complex.I^2*c.w233/4 + Complex.I*c.s^2*c.w013/8 - Complex.I*c.s^2*c.w130/8 - c.w121/4 + c.w233/4) * hs + (-c.w121/2 + c.w233/2) * Complex.I_sq
  · simp only [U1_01, U1_23, U2_02, U2_13, bC3_0, bC3_1, bC3_2, bC3_3, dU1_0, dU1_1, dU1_2, dU1_3, dU2_0, dU2_1, dU2_2, dU2_3, kap3, lamFS1_0, lamFS1_1, lamFS1_2, lamFS1_3, lamFS2_0, lamFS2_1, lamFS2_2, lamFS2_3, lamNP3, nu3, sig3]
    linear_combination (-Complex.I^2*c.s^2*c.w232/8 - Complex.I^2*c.w131/4 - Complex.I*c.s^2*c.w012/8 - Complex.I*c.s^2*c.w021/8 - c.s^2*c.w131/8 - c.w131/4) * hs + (-c.w131/2) * Complex.I_sq

end GSWeyl.LT22

end
