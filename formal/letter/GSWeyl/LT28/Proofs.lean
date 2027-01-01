import Mathlib
import GSWeyl.LT28.Statements

/-!
# LT28: the renormalisation law of the defining system (proofs)

Main theorem `renormalisation_law`: in the eigenframe form of the defining system (LT25's `hypE_k`), with the vacuum Bianchi
identity `hypC_k`, for `D*' = a D* + f C*` (hypothesis `nva : a != 0`) and the regular-point hypothesis `nvD : Delta != 0`,
any solution `(S', T')` of the renormalised system `hypR_k` is `T' = T + da/a`, `S' = a S + df - f T - (f/a) da`
(`renormalisation_law_converse`: the pair of the law solves it; `renormalisation_law_iff`: both directions).
Over any field `K` with `CharZero K`.  Closing tactics only: `simp only`, `field_simp`, `ring`, `linear_combination`,
`norm_num`; no placeholder, no new axiom, no native-code decision.

Proof architecture:
1. Leibniz rule: `hypR_k - a hypE_k - f hypC_k` equals `mu_k U + d_k W` with `U = S' - a S - df + f T'`,
   `W = a T' - da - a T` (`linear_combination`).
2. the three equations `mu_k U + d_k W = 0` give `U V = 0` and `W V = 0` with `V = (mu1-mu2)(mu1+2 mu2)(2 mu1+mu2)`, and
   `Delta = V^2/16384` (LT25), so `U = W = 0` where `Delta != 0`; `W = 0` gives `T'` (needs `a != 0`), `U = 0` gives `S'`.
3. `T_relation`: Nerozzi's `T = (I/(18 J)) S_N + dJ/(3 J)` from the original system and Bianchi: eliminate `S`, `T`
   (`elim_ST`), substitute the Bianchi gradients, and the identity `18 J T - I S - 6 dJ = 0` times `(3/2) V` is a polynomial identity.
4. `renormalisation_S_form`: `T_relation` into the law gives `S' = A S_N + B dI + C dJ`.
5. `hypC_of_LT25`: LT25's `hypb_i`, `hypB_i` give `hypC_k`.  `nonvacuous`: the hypotheses are jointly satisfiable.
-/

namespace GSWeyl.LT28

open GSWeyl.LT25

variable {K : Type*} [Field K]

/-! ### Bridge to LT25: the original system is LT25's `hypE_k`, the operator `YY` at the eigenvalues `d_k` -/

theorem Y1_eq_YY (c : Sym K) : Y1 c = YY1 (d1 c) (d2 c) (d3 c) (dd1 c) c.l1 c.l2 c.l3 := rfl
theorem Y2_eq_YY (c : Sym K) : Y2 c = YY2 (d1 c) (d2 c) (d3 c) (dd2 c) c.l1 c.l2 c.l3 := rfl
theorem Y3_eq_YY (c : Sym K) : Y3 c = YY3 (d1 c) (d2 c) (d3 c) (dd3 c) c.l1 c.l2 c.l3 := rfl

/-- elimination of one unknown from the three equations `y_k + mu_k S + d_k T = 0` (the 2x2 minors are `(3/2) V`) -/
theorem elim_ST [CharZero K] (m1 m2 S T y1 y2 y3 : K)
    (h1 : y1 + m1 * S + (-m1 ^ 2 / 2 + m2 ^ 2 + m1 * m2) * T = 0)
    (h2 : y2 + m2 * S + (m1 ^ 2 - m2 ^ 2 / 2 + m1 * m2) * T = 0)
    (h3 : y3 + (-m1 - m2) * S + (-m1 ^ 2 / 2 - m2 ^ 2 / 2 - 2 * m1 * m2) * T = 0) :
    S * ((3 / 2) * ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2))) =
      -((3 * m1 ^ 2 / 2 + 3 * m1 * m2) * y1 + (-3 * m1 * m2 - 3 * m2 ^ 2 / 2) * y2
        + (-3 * m1 ^ 2 / 2 + 3 * m2 ^ 2 / 2) * y3) ∧
    T * ((3 / 2) * ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2))) =
      (m1 + 2 * m2) * y1 + (-2 * m1 - m2) * y2 + (m1 - m2) * y3 := by
  constructor
  · linear_combination (3 * m1 ^ 2 / 2 + 3 * m1 * m2) * h1 + (-3 * m1 * m2 - 3 * m2 ^ 2 / 2) * h2
      + (-3 * m1 ^ 2 / 2 + 3 * m2 ^ 2 / 2) * h3
  · linear_combination (-1 : K) * ((m1 + 2 * m2) * h1 + (-2 * m1 - m2) * h2 + (m1 - m2) * h3)

/-- MAIN LAW.  Hypotheses (all named): the original system `hE_k` (LT25), the vacuum Bianchi identity `hC_k`, the renormalised
system `hR_k`, `a != 0` (`ha`), and the regular-point condition `Delta != 0` (`hD`).  Conclusion: `T' = T + da/a` and
`S' = a S + df - f T - (f/a) da`.  No other non-vanishing (no `I`, no `J`) is used. -/
theorem renormalisation_law [CharZero K] (r : Ren K)
    (hC1 : hypC1 r.c) (hC2 : hypC2 r.c) (hC3 : hypC3 r.c)
    (hE1 : hypE1 r.c) (hE2 : hypE2 r.c) (hE3 : hypE3 r.c)
    (hR1 : hypR1 r) (hR2 : hypR2 r) (hR3 : hypR3 r)
    (ha : nva r) (hD : nvD r.c) :
    r.Tp = lawT r ∧ r.Sp = lawS r := by
  obtain ⟨⟨m1, m2, l1, l2, l3, p1, p2, p3, b1, b2, b3, S, T⟩, a, f, da, df, Sp, Tp⟩ := r
  simp only [hypC1, hypC2, hypC3, hypE1, hypE2, hypE3, hypR1, hypR2, hypR3, nva, nvD, lawT, lawS,
    YY1, YY2, YY3, Y1, Y2, Y3, rd1, rd2, rd3, rdd1, rdd2, rdd3, mu3, ssum, Iv, Jv, Dlt, d1, d2, d3,
    dsum, dd1, dd2, dd3] at *
  have hU1 : m1 * (Sp - a * S - df + f * Tp) + (-m1 ^ 2 / 2 + m2 ^ 2 + m1 * m2) * (a * Tp - da - a * T) = 0 := by
    linear_combination hR1 - a * hE1 - f * hC1
  have hU2 : m2 * (Sp - a * S - df + f * Tp) + (m1 ^ 2 - m2 ^ 2 / 2 + m1 * m2) * (a * Tp - da - a * T) = 0 := by
    linear_combination hR2 - a * hE2 - f * hC2
  have hU3 : (-m1 - m2) * (Sp - a * S - df + f * Tp)
      + (-m1 ^ 2 / 2 - m2 ^ 2 / 2 - 2 * m1 * m2) * (a * Tp - da - a * T) = 0 := by
    linear_combination hR3 - a * hE3 - f * hC3
  have hV : (m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2) ≠ 0 := fun h =>
    hD (by linear_combination ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2) / 16384) * h)
  have hne : (3 / 2 : K) * ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2)) ≠ 0 :=
    mul_ne_zero (by norm_num) hV
  have hUV : (Sp - a * S - df + f * Tp) * ((3 / 2) * ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2))) = 0 := by
    linear_combination (3 * m1 ^ 2 / 2 + 3 * m1 * m2) * hU1 + (-3 * m1 * m2 - 3 * m2 ^ 2 / 2) * hU2
      + (-3 * m1 ^ 2 / 2 + 3 * m2 ^ 2 / 2) * hU3
  have hWV : (a * Tp - da - a * T) * ((3 / 2) * ((m1 - m2) * (m1 + 2 * m2) * (2 * m1 + m2))) = 0 := by
    linear_combination (-1 : K) * ((m1 + 2 * m2) * hU1 + (-2 * m1 - m2) * hU2 + (m1 - m2) * hU3)
  have hUz := (mul_eq_zero.mp hUV).resolve_right hne
  have hWz := (mul_eq_zero.mp hWV).resolve_right hne
  constructor
  · field_simp
    linear_combination hWz
  · field_simp
    linear_combination a * hUz - f * hWz

/-- Converse: the pair given by the law solves the renormalised system (needs only `a != 0`). -/
theorem renormalisation_law_converse [CharZero K] (r : Ren K)
    (hC1 : hypC1 r.c) (hC2 : hypC2 r.c) (hC3 : hypC3 r.c)
    (hE1 : hypE1 r.c) (hE2 : hypE2 r.c) (hE3 : hypE3 r.c)
    (ha : nva r) (hT : r.Tp = lawT r) (hS : r.Sp = lawS r) :
    hypR1 r ∧ hypR2 r ∧ hypR3 r := by
  obtain ⟨⟨m1, m2, l1, l2, l3, p1, p2, p3, b1, b2, b3, S, T⟩, a, f, da, df, Sp, Tp⟩ := r
  simp only [hypC1, hypC2, hypC3, hypE1, hypE2, hypE3, hypR1, hypR2, hypR3, nva, lawT, lawS,
    YY1, YY2, YY3, Y1, Y2, Y3, rd1, rd2, rd3, rdd1, rdd2, rdd3, mu3, ssum, Iv, d1, d2, d3,
    dsum, dd1, dd2, dd3] at *
  have hU : Sp - a * S - df + f * Tp = 0 := by
    rw [hS, hT]
    field_simp
    ring
  have hW : a * Tp - da - a * T = 0 := by
    rw [hT]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a * hE1 + f * hC1 + m1 * hU + (-m1 ^ 2 / 2 + m2 ^ 2 + m1 * m2) * hW
  · linear_combination a * hE2 + f * hC2 + m2 * hU + (m1 ^ 2 - m2 ^ 2 / 2 + m1 * m2) * hW
  · linear_combination a * hE3 + f * hC3 + (-m1 - m2) * hU + (-m1 ^ 2 / 2 - m2 ^ 2 / 2 - 2 * m1 * m2) * hW

/-- The law as an equivalence: under the original system, Bianchi, `a != 0` and `Delta != 0`, the pair `(S', T')` solves
the renormalised system iff it is the law's pair (so the solution of the renormalised system exists and is unique). -/
theorem renormalisation_law_iff [CharZero K] (r : Ren K)
    (hC1 : hypC1 r.c) (hC2 : hypC2 r.c) (hC3 : hypC3 r.c)
    (hE1 : hypE1 r.c) (hE2 : hypE2 r.c) (hE3 : hypE3 r.c)
    (ha : nva r) (hD : nvD r.c) :
    (hypR1 r ∧ hypR2 r ∧ hypR3 r) ↔ (r.Tp = lawT r ∧ r.Sp = lawS r) :=
  ⟨fun h => renormalisation_law r hC1 hC2 hC3 hE1 hE2 hE3 h.1 h.2.1 h.2.2 ha hD,
   fun h => renormalisation_law_converse r hC1 hC2 hC3 hE1 hE2 hE3 ha h.1 h.2⟩

/-- Nerozzi's relation `T = (I/(18 J)) S_N + (1/(3 J)) dJ` in the eigenframe form, from the original system and the vacuum
Bianchi identity.  Hypotheses: `J != 0`, `Delta != 0`. -/
theorem T_relation [CharZero K] (c : Sym K)
    (hC1 : hypC1 c) (hC2 : hypC2 c) (hC3 : hypC3 c)
    (hE1 : hypE1 c) (hE2 : hypE2 c) (hE3 : hypE3 c)
    (hJ : nvJ c) (hD : nvD c) :
    c.T = Iv c * c.S / (18 * Jv c) + dJv c / (3 * Jv c) := by
  have e1 : Y1 c + c.mu1 * c.S + (-c.mu1 ^ 2 / 2 + c.mu2 ^ 2 + c.mu1 * c.mu2) * c.T = 0 := by
    have h := hE1
    simp only [hypE1, d1, Iv, ssum, mu3] at h
    linear_combination h
  have e2 : Y2 c + c.mu2 * c.S + (c.mu1 ^ 2 - c.mu2 ^ 2 / 2 + c.mu1 * c.mu2) * c.T = 0 := by
    have h := hE2
    simp only [hypE2, d2, Iv, ssum, mu3] at h
    linear_combination h
  have e3 : Y3 c + (-c.mu1 - c.mu2) * c.S + (-c.mu1 ^ 2 / 2 - c.mu2 ^ 2 / 2 - 2 * c.mu1 * c.mu2) * c.T = 0 := by
    have h := hE3
    simp only [hypE3, d3, Iv, ssum, mu3] at h
    linear_combination h
  obtain ⟨hS, hT⟩ := elim_ST c.mu1 c.mu2 c.S c.T (Y1 c) (Y2 c) (Y3 c) e1 e2 e3
  have hP1 : c.dm1 = -3 * c.mu1 * c.l1 + (c.mu1 + 2 * c.mu2) * (c.l2 - c.l3) := by
    have h := hC1
    simp only [hypC1, YY1, mu3] at h
    linear_combination (-1 : K) * h
  have hP2 : c.dm2 = -3 * c.mu2 * c.l2 + (2 * c.mu1 + c.mu2) * (c.l1 - c.l3) := by
    have h := hC2
    simp only [hypC2, YY2, mu3] at h
    linear_combination (-1 : K) * h
  have hP3 : c.dm3 = 3 * (c.mu1 + c.mu2) * c.l3 + (c.mu1 - c.mu2) * (c.l1 - c.l2) := by
    have h := hC3
    simp only [hypC3, YY3, mu3] at h
    linear_combination (-1 : K) * h
  have hV : (c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2) ≠ 0 := fun h =>
    hD (by
      simp only [Dlt, Iv, Jv, ssum, mu3]
      linear_combination ((c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2) / 16384) * h)
  have hne : (3 / 2 : K) * ((c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2)) ≠ 0 :=
    mul_ne_zero (by norm_num) hV
  have hcore : ((3 / 2) * ((c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2))) *
      (18 * Jv c * c.T - Iv c * c.S - 6 * dJv c) = 0 := by
    have e : ((3 / 2) * ((c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2))) *
        (18 * Jv c * c.T - Iv c * c.S - 6 * dJv c) =
        18 * Jv c * (c.T * ((3 / 2) * ((c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2))))
        - Iv c * (c.S * ((3 / 2) * ((c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2))))
        - 9 * ((c.mu1 - c.mu2) * (c.mu1 + 2 * c.mu2) * (2 * c.mu1 + c.mu2)) * dJv c := by ring
    rw [e, hT, hS]
    simp only [Y1, Y2, Y3, dd1, dd2, dd3, dsum, d1, d2, d3, Iv, Jv, dJv, ssum, mu3, hP1, hP2, hP3]
    ring
  have hcore' := (mul_eq_zero.mp hcore).resolve_left hne
  have hJ' : Jv c ≠ 0 := hJ
  field_simp
  linear_combination 3 * hcore'

/-- `S' = A S_N + (holomorphic in dI, dJ)`: for `da = aI dI + aJ dJ`, `df = fI dI + fJ dJ` the renormalised pair is
`T' = T + da/a`, `S' = A S + B dI + C dJ` with `A = a - f I/(18 J)`.  Hypotheses: `a != 0`, `J != 0`, `Delta != 0`. -/
theorem renormalisation_S_form [CharZero K] (r : Ren K) (aI aJ fI fJ : K)
    (hC1 : hypC1 r.c) (hC2 : hypC2 r.c) (hC3 : hypC3 r.c)
    (hE1 : hypE1 r.c) (hE2 : hypE2 r.c) (hE3 : hypE3 r.c)
    (hR1 : hypR1 r) (hR2 : hypR2 r) (hR3 : hypR3 r)
    (ha : nva r) (hJ : nvJ r.c) (hD : nvD r.c)
    (hda : r.da = aI * dIv r.c + aJ * dJv r.c) (hdf : r.df = fI * dIv r.c + fJ * dJv r.c) :
    r.Tp = lawT r ∧
      r.Sp = Aco r * r.c.S + Bco r aI fI * dIv r.c + Cco r aJ fJ * dJv r.c := by
  obtain ⟨hT, hS⟩ := renormalisation_law r hC1 hC2 hC3 hE1 hE2 hE3 hR1 hR2 hR3 ha hD
  refine ⟨hT, ?_⟩
  have hTr := T_relation r.c hC1 hC2 hC3 hE1 hE2 hE3 hJ hD
  rw [hS]
  simp only [lawS, Aco, Bco, Cco]
  rw [hTr, hda, hdf]
  ring

/-- LT25's own hypotheses (H2 `hypb_i`, the Bianchi relation `hypB_i` per branch, `J != 0`) give the eigenframe Bianchi
identity `hypC_k` used here. -/
theorem hypC_of_LT25 (c : Sym K)
    (hb1 : hypb1 c) (hb2 : hypb2 c) (hb3 : hypb3 c)
    (hB1 : hypB1 c) (hB2 : hypB2 c) (hB3 : hypB3 c) (hJ : nvJ c) :
    hypC1 c ∧ hypC2 c ∧ hypC3 c := by
  have hJ3 : c.mu1 * c.mu2 * mu3 c ≠ 0 := fun h => hJ (by simp only [Jv]; rw [h]; simp)
  have hm12 : c.mu1 * c.mu2 ≠ 0 := left_ne_zero_of_mul hJ3
  have hm3 : mu3 c ≠ 0 := right_ne_zero_of_mul hJ3
  have hm1 : c.mu1 ≠ 0 := left_ne_zero_of_mul hm12
  have hm2 : c.mu2 ≠ 0 := right_ne_zero_of_mul hm12
  have b1 : c.b1 = -(c.l2 - c.l3) := hb1
  have b2 : c.b2 = -(c.l3 - c.l1) := hb2
  have b3 : c.b3 = -(c.l1 - c.l2) := hb3
  have k1 : c.dm1 = (c.mu2 - mu3 c) * (c.l2 - c.l3) - 3 * c.mu1 * c.l1 := by
    have h : c.dm1 / c.mu1 = -zeta1 c * c.b1 - 3 * c.l1 := hB1
    rw [b1, div_eq_iff hm1] at h
    simp only [zeta1] at h
    field_simp at h
    linear_combination h
  have k2 : c.dm2 = (mu3 c - c.mu1) * (c.l3 - c.l1) - 3 * c.mu2 * c.l2 := by
    have h : c.dm2 / c.mu2 = -zeta2 c * c.b2 - 3 * c.l2 := hB2
    rw [b2, div_eq_iff hm2] at h
    simp only [zeta2] at h
    field_simp at h
    linear_combination h
  have k3 : c.dm3 = (c.mu1 - c.mu2) * (c.l1 - c.l2) - 3 * mu3 c * c.l3 := by
    have h : c.dm3 / mu3 c = -zeta3 c * c.b3 - 3 * c.l3 := hB3
    rw [b3, div_eq_iff hm3] at h
    simp only [zeta3] at h
    field_simp at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · simp only [hypC1, YY1, mu3] at *
    linear_combination (-1 : K) * k1
  · simp only [hypC2, YY2, mu3] at *
    linear_combination (-1 : K) * k2
  · simp only [hypC3, YY3, mu3] at *
    linear_combination (-1 : K) * k3

/-- The member `a = 1`, `f = 18 J/I` (`A = 0`): `T'' = T` and `S'' = (12/I) dJ - (18 J/I^2) dI`, a combination of `dI, dJ` only. -/
theorem degenerate_member [CharZero K] (r : Ren K)
    (hC1 : hypC1 r.c) (hC2 : hypC2 r.c) (hC3 : hypC3 r.c)
    (hE1 : hypE1 r.c) (hE2 : hypE2 r.c) (hE3 : hypE3 r.c)
    (hR1 : hypR1 r) (hR2 : hypR2 r) (hR3 : hypR3 r)
    (hJ : nvJ r.c) (hI : nvI r.c) (hD : nvD r.c)
    (ha1 : r.a = 1) (hf : r.f = 18 * Jv r.c / Iv r.c) (hda : r.da = 0)
    (hdf : r.df = -(18 * Jv r.c / Iv r.c ^ 2) * dIv r.c + (18 / Iv r.c) * dJv r.c) :
    r.Tp = r.c.T ∧
      r.Sp = (12 / Iv r.c) * dJv r.c - (18 * Jv r.c / Iv r.c ^ 2) * dIv r.c := by
  have hna : nva r := by simp [nva, ha1]
  have hI' : Iv r.c ≠ 0 := hI
  have hJ' : Jv r.c ≠ 0 := hJ
  obtain ⟨hT, hS⟩ := renormalisation_S_form r 0 0 (-(18 * Jv r.c / Iv r.c ^ 2)) (18 / Iv r.c)
    hC1 hC2 hC3 hE1 hE2 hE3 hR1 hR2 hR3 hna hJ hD (by rw [hda]; ring) hdf
  constructor
  · rw [hT]; simp [lawT, hda]
  · rw [hS]
    simp only [Aco, Bco, Cco, ha1, hf]
    field_simp
    ring


/-- non-vacuity: for every Bianchi-compatible datum with `Delta != 0` (via `V`) the original system has a solution `(S, T)` -/
theorem nonvacuous [CharZero K] (c0 : Sym K)
    (hC1 : hypC1 c0) (hC2 : hypC2 c0) (hC3 : hypC3 c0)
    (hV : (c0.mu1 - c0.mu2) * (c0.mu1 + 2 * c0.mu2) * (2 * c0.mu1 + c0.mu2) ≠ 0) :
    ∃ S T : K, hypE1 { c0 with S := S, T := T } ∧ hypE2 { c0 with S := S, T := T } ∧
      hypE3 { c0 with S := S, T := T } := by
  have hP1 : c0.dm1 = -3 * c0.mu1 * c0.l1 + (c0.mu1 + 2 * c0.mu2) * (c0.l2 - c0.l3) := by
    have h := hC1
    simp only [hypC1, YY1, mu3] at h
    linear_combination (-1 : K) * h
  have hP2 : c0.dm2 = -3 * c0.mu2 * c0.l2 + (2 * c0.mu1 + c0.mu2) * (c0.l1 - c0.l3) := by
    have h := hC2
    simp only [hypC2, YY2, mu3] at h
    linear_combination (-1 : K) * h
  have hP3 : c0.dm3 = 3 * (c0.mu1 + c0.mu2) * c0.l3 + (c0.mu1 - c0.mu2) * (c0.l1 - c0.l2) := by
    have h := hC3
    simp only [hypC3, YY3, mu3] at h
    linear_combination (-1 : K) * h
  have hne : (3 / 2 : K) * ((c0.mu1 - c0.mu2) * (c0.mu1 + 2 * c0.mu2) * (2 * c0.mu1 + c0.mu2)) ≠ 0 :=
    mul_ne_zero (by norm_num) hV
  have key : ∀ (N M D y m d : K), D ≠ 0 → D * y + m * N + d * M = 0 → y + m * (N / D) + d * (M / D) = 0 := by
    intro N M D y m d hD h
    field_simp
    linear_combination h
  refine ⟨-((3 * c0.mu1 ^ 2 / 2 + 3 * c0.mu1 * c0.mu2) * Y1 c0 + (-3 * c0.mu1 * c0.mu2 - 3 * c0.mu2 ^ 2 / 2) * Y2 c0
        + (-3 * c0.mu1 ^ 2 / 2 + 3 * c0.mu2 ^ 2 / 2) * Y3 c0) /
      ((3 / 2) * ((c0.mu1 - c0.mu2) * (c0.mu1 + 2 * c0.mu2) * (2 * c0.mu1 + c0.mu2))),
    ((c0.mu1 + 2 * c0.mu2) * Y1 c0 + (-2 * c0.mu1 - c0.mu2) * Y2 c0 + (c0.mu1 - c0.mu2) * Y3 c0) /
      ((3 / 2) * ((c0.mu1 - c0.mu2) * (c0.mu1 + 2 * c0.mu2) * (2 * c0.mu1 + c0.mu2))), ?_, ?_, ?_⟩
  · apply key _ _ _ _ _ _ hne
    simp only [Y1, Y2, Y3, dd1, dd2, dd3, dsum, d1, d2, d3, Iv, ssum, mu3, hP1, hP2, hP3]
    ring
  · apply key _ _ _ _ _ _ hne
    simp only [Y1, Y2, Y3, dd1, dd2, dd3, dsum, d1, d2, d3, Iv, ssum, mu3, hP1, hP2, hP3]
    ring
  · apply key _ _ _ _ _ _ hne
    simp only [Y1, Y2, Y3, dd1, dd2, dd3, dsum, d1, d2, d3, Iv, ssum, mu3, hP1, hP2, hP3]
    ring

end GSWeyl.LT28
