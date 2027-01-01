import Mathlib
import GSWeyl.LT25.Statements

/-!
# LT25: proof of the dictionary identity (Proofs)

`dictionary_all` : under the hypotheses of `Statements.lean` the three conclusions `concl1`, `concl2`, `concl3` hold.
Over any field `K` with `CharZero K`; no placeholder, no new axiom, no native-code decision.

Proof architecture (closing tactics, in order):
1. unfold the definitions (`simp only [...] at *`) after splitting the structure into its 13 variables;
2. the non-vanishing facts mu1, mu2, mu3, (mu1-mu2), (mu1+2 mu2), (2 mu1+mu2) are extracted from `nvJ` and `nvD`
   (`linear_combination` for `Delta = ((mu1-mu2)(mu1+2 mu2)(2 mu1+mu2))^2/16384`; `left_ne_zero_of_mul`, `right_ne_zero_of_mul`);
3. `subst` the H2 equations b_i = -(l_j - l_k);
4. Bianchi in polynomial form dm_i = (mu_j - mu_k)(l_j - l_k) - 3 mu_i l_i:
   `linear_combination hB_i + (l_j - l_k) * hq_i`, with hq_i : (A_i / mu_i) * mu_i = A_i (`field_simp`), then `subst`;
5. elimination of T: `linear_combination w1 * hE1 + w2 * hE2 + w3 * hE3`, w1 = d2 - d3, w2 = d3 - d1, w3 = d1 - d2
   (explicitly (3 m1^2/2 + 3 m1 m2), (-3 m1 m2 - 3 m2^2/2), (-3 m1^2/2 + 3 m2^2/2)); the result is S * ((3/2) V) = N with
   V = (mu1-mu2)(mu1+2 mu2)(2 mu1+mu2) and N the explicit polynomial below; `eq_div_of_mul_eq`, `subst`;
6. each branch: rewrite zeta^2 - 9 and zeta^2 - 1 in factored form (`field_simp; ring`), then `field_simp` and `ring`.
-/

namespace GSWeyl.LT25

variable {K : Type*} [Field K] [CharZero K]

theorem dictionary_all (c : Sym K)
    (hb1 : hypb1 c) (hb2 : hypb2 c) (hb3 : hypb3 c)
    (hB1 : hypB1 c) (hB2 : hypB2 c) (hB3 : hypB3 c)
    (hE1 : hypE1 c) (hE2 : hypE2 c) (hE3 : hypE3 c)
    (hI : nvI c) (hJ : nvJ c) (hD : nvD c)
    (hz1 : nvz1 c) (hz2 : nvz2 c) (hz3 : nvz3 c) :
    concl1 c ∧ concl2 c ∧ concl3 c := by
  obtain ⟨m1, m2, l1, l2, l3, p1, p2, p3, b1, b2, b3, S, T⟩ := c
  simp only [hypb1, hypb2, hypb3, hypB1, hypB2, hypB3, hypE1, hypE2, hypE3, nvI, nvJ, nvD, nvz1, nvz2, nvz3,
    concl1, concl2, concl3, mu3, ssum, Iv, Jv, Dlt, d1, d2, d3, dsum, dd1, dd2, dd3, Y1, Y2, Y3,
    zeta1, zeta2, zeta3, dz1, dz2, dz3, Gf, phip] at *
  have hJ3 : m1 * m2 * (-m1 - m2) ≠ 0 := fun h => hJ (by rw [h]; simp)
  have hm12 : m1 * m2 ≠ 0 := left_ne_zero_of_mul hJ3
  have hm3 : -m1 - m2 ≠ 0 := right_ne_zero_of_mul hJ3
  have hm1 : m1 ≠ 0 := left_ne_zero_of_mul hm12
  have hm2 : m2 ≠ 0 := right_ne_zero_of_mul hm12
  have hm3' : m1 + m2 ≠ 0 := fun h => hm3 (by linear_combination (-1 : K) * h)
  have hV : (m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2) ≠ 0 := fun h =>
    hD (by linear_combination ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2) / 16384) * h)
  have hVa : (m1 - m2) * (m1 + 2 * m2) ≠ 0 := left_ne_zero_of_mul hV
  have hd3 : 2 * m1 + m2 ≠ 0 := right_ne_zero_of_mul hV
  have hd1 : m1 - m2 ≠ 0 := left_ne_zero_of_mul hVa
  have hd2 : m1 + 2 * m2 ≠ 0 := right_ne_zero_of_mul hVa
  have hd1' : m2 - m1 ≠ 0 := fun h => hd1 (by linear_combination (-1 : K) * h)
  have hd3' : -(2 * m1 + m2) ≠ 0 := fun h => hd3 (by linear_combination (-1 : K) * h)
  have hd2' : m1 + m2 * 2 ≠ 0 := by rwa [mul_comm m2 2]
  have hd3'' : m1 * 2 + m2 ≠ 0 := by rwa [mul_comm m1 2]
  subst hb1 hb2 hb3
  have hq1 : (m2 - (-m1 - m2)) / m1 * m1 = m2 - (-m1 - m2) := by field_simp
  have hq2 : (-m1 - m2 - m1) / m2 * m2 = -m1 - m2 - m1 := by field_simp
  have hq3 : (m1 - m2) / (-m1 - m2) * (-m1 - m2) = m1 - m2 := by field_simp
  have hP1 : p1 = (m2 - (-m1 - m2)) * (l2 - l3) - 3 * m1 * l1 := by
    rw [div_eq_iff hm1] at hB1
    linear_combination hB1 + (l2 - l3) * hq1
  have hP2 : p2 = (-m1 - m2 - m1) * (l3 - l1) - 3 * m2 * l2 := by
    rw [div_eq_iff hm2] at hB2
    linear_combination hB2 + (l3 - l1) * hq2
  have hP3 : p3 = (m1 - m2) * (l1 - l2) - 3 * (-m1 - m2) * l3 := by
    rw [div_eq_iff hm3] at hB3
    linear_combination hB3 + (l1 - l2) * hq3
  subst hP1 hP2 hP3
  have hS : S * ((3 / 2) * ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2))) =
      9 * l1 * m1 ^ 4 / 2 + 27 * l1 * m1 ^ 3 * m2 + 54 * l1 * m1 ^ 2 * m2 ^ 2 + 36 * l1 * m1 * m2 ^ 3
      - 36 * l2 * m1 ^ 3 * m2 - 54 * l2 * m1 ^ 2 * m2 ^ 2 - 27 * l2 * m1 * m2 ^ 3 - 9 * l2 * m2 ^ 4 / 2
      - 9 * l3 * m1 ^ 4 / 2 + 9 * l3 * m1 ^ 3 * m2 - 9 * l3 * m1 * m2 ^ 3 + 9 * l3 * m2 ^ 4 / 2 := by
    linear_combination (3 * m1 ^ 2 / 2 + 3 * m1 * m2) * hE1 + (-3 * m1 * m2 - 3 * m2 ^ 2 / 2) * hE2
      + (-3 * m1 ^ 2 / 2 + 3 * m2 ^ 2 / 2) * hE3
  have hne : (3 / 2 : K) * ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2)) ≠ 0 :=
    mul_ne_zero (by norm_num) hV
  have hSe := eq_div_of_mul_eq hne hS
  subst hSe
  refine ⟨?_, ?_, ?_⟩
  · have e1 : m2 - (-m1 - m2) = m1 + 2 * m2 := by ring
    rw [e1]
    have e9 : ((m1 + 2 * m2) / m1) ^ 2 - 9 = 4 * (m2 - m1) * (2 * m1 + m2) / m1 ^ 2 := by
      field_simp; ring
    have e8 : ((m1 + 2 * m2) / m1) ^ 2 - 1 = 4 * m2 * (m1 + m2) / m1 ^ 2 := by
      field_simp; ring
    rw [e9, e8]
    field_simp
    ring
  · have e1 : -m1 - m2 - m1 = -(2 * m1 + m2) := by ring
    rw [e1]
    have e9 : (-(2 * m1 + m2) / m2) ^ 2 - 9 = 4 * (m1 - m2) * (m1 + 2 * m2) / m2 ^ 2 := by
      field_simp; ring
    have e8 : (-(2 * m1 + m2) / m2) ^ 2 - 1 = 4 * m1 * (m1 + m2) / m2 ^ 2 := by
      field_simp; ring
    rw [e9, e8]
    field_simp
    ring
  · have e9 : ((m1 - m2) / (-m1 - m2)) ^ 2 - 9 = -(4 * (m1 + 2 * m2) * (2 * m1 + m2)) / (-m1 - m2) ^ 2 := by
      field_simp; ring
    have e8 : ((m1 - m2) / (-m1 - m2)) ^ 2 - 1 = -(4 * m1 * m2) / (-m1 - m2) ^ 2 := by
      field_simp; ring
    rw [e9, e8]
    field_simp
    ring

theorem dictionary_branch1 (c : Sym K)
    (hb1 : hypb1 c) (hb2 : hypb2 c) (hb3 : hypb3 c)
    (hB1 : hypB1 c) (hB2 : hypB2 c) (hB3 : hypB3 c)
    (hE1 : hypE1 c) (hE2 : hypE2 c) (hE3 : hypE3 c)
    (hI : nvI c) (hJ : nvJ c) (hD : nvD c)
    (hz1 : nvz1 c) (hz2 : nvz2 c) (hz3 : nvz3 c) : concl1 c :=
  (dictionary_all c hb1 hb2 hb3 hB1 hB2 hB3 hE1 hE2 hE3 hI hJ hD hz1 hz2 hz3).1

theorem dictionary_branch2 (c : Sym K)
    (hb1 : hypb1 c) (hb2 : hypb2 c) (hb3 : hypb3 c)
    (hB1 : hypB1 c) (hB2 : hypB2 c) (hB3 : hypB3 c)
    (hE1 : hypE1 c) (hE2 : hypE2 c) (hE3 : hypE3 c)
    (hI : nvI c) (hJ : nvJ c) (hD : nvD c)
    (hz1 : nvz1 c) (hz2 : nvz2 c) (hz3 : nvz3 c) : concl2 c :=
  (dictionary_all c hb1 hb2 hb3 hB1 hB2 hB3 hE1 hE2 hE3 hI hJ hD hz1 hz2 hz3).2.1

theorem dictionary_branch3 (c : Sym K)
    (hb1 : hypb1 c) (hb2 : hypb2 c) (hb3 : hypb3 c)
    (hB1 : hypB1 c) (hB2 : hypB2 c) (hB3 : hypB3 c)
    (hE1 : hypE1 c) (hE2 : hypE2 c) (hE3 : hypE3 c)
    (hI : nvI c) (hJ : nvJ c) (hD : nvD c)
    (hz1 : nvz1 c) (hz2 : nvz2 c) (hz3 : nvz3 c) : concl3 c :=
  (dictionary_all c hb1 hb2 hb3 hB1 hB2 hB3 hE1 hE2 hE3 hI hJ hD hz1 hz2 hz3).2.2

end GSWeyl.LT25
