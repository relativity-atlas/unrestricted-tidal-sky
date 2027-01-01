import Mathlib

/-!
# GSWeyl.LT12: the algebraic core of the third-invariant theorem - statements, no proof here

Written BY HAND
before any proof or any build that could prove it; the Brill-Lindquist rationals of section `witness` are PASTED BY SCRIPT
(a project script and its record) from
the exact witness record (fields `S_lower`, `dS`, `exact_values.S_wedge_dS`,
`exact_values.dS_wedge_dS_0123`); never typed.  The sha256 of this file is recorded in a project record
before `GSWeyl/LT12/Proofs.lean` exists.  Each statement is a `Prop`-valued definition `*_statement`; `Proofs.lean` proves
`theorem X : X_statement`, so the type of every theorem IS the frozen statement term.

Component layer (the conventions of the witness computation, functions wedge11, wedge12, wedge22, and of the curl in
the jet certificate, solve_S): a 1-form is `Fin 4 → R` (components in the coordinate order 0123), a 2-form is
`Fin 4 → Fin 4 → R`; (u ∧ v)_ab = u_a v_b - u_b v_a; (u ∧ X)_abc = u_a X_bc + u_b X_ca + u_c X_ab;
(X ∧ Y)_0123 = X01 Y23 - X02 Y13 + X03 Y12 + Y01 X23 - Y02 X13 + Y03 X12; (dS)_ab = D_a S_b - D_b S_a.

Differential reading.  `R` is a commutative ring of functions (germs at a point p, or functions on an open set), `D a` are the
coordinate derivations (any additive maps with the Leibniz rule: `Derivation ℤ R R`), `ev : R →+* ℂ` is evaluation at p.  An
equation in `R` holds on the whole open set (near p).  Commutation of the derivations is assumed ONLY where it is used, as a
hypothesis on the functions concerned (d d = 0 on them).  Pointwise reading: the given data (vectors and 2-forms over any
commutative ring) replace the derivatives.

Abstract L1: Mathlib's alternating maps and exterior algebra over a field `K` (for the application, `K = ℂ`); "a space of dimension <= 3"
is `[FiniteDimensional K W]` with `Module.finrank K W ≤ 3`; the pullback of covectors along `L : V →ₗ[K] W` is `L.dualMap`, extended
to the exterior algebra by `ExteriorAlgebra.map`.
-/

universe u

namespace GSWeyl.LT12

section forms
variable {R : Type*} [CommRing R]

/-- (u ∧ v)_ab = u_a v_b - u_b v_a -/
def w11 (u v : Fin 4 → R) : Fin 4 → Fin 4 → R := fun a b => u a * v b - u b * v a

/-- (u ∧ X)_abc = u_a X_bc + u_b X_ca + u_c X_ab -/
def w12 (u : Fin 4 → R) (X : Fin 4 → Fin 4 → R) : Fin 4 → Fin 4 → Fin 4 → R :=
  fun a b c => u a * X b c + u b * X c a + u c * X a b

/-- (X ∧ Y)_0123 = X01 Y23 - X02 Y13 + X03 Y12 + Y01 X23 - Y02 X13 + Y03 X12 -/
def w22 (X Y : Fin 4 → Fin 4 → R) : R :=
  X 0 1 * Y 2 3 - X 0 2 * Y 1 3 + X 0 3 * Y 1 2 + (Y 0 1 * X 2 3 - Y 0 2 * X 1 3 + Y 0 3 * X 1 2)

/-- the exterior derivative of a 1-form in components: (dS)_ab = D_a S_b - D_b S_a -/
def d1 (D : Fin 4 → Derivation ℤ R R) (S : Fin 4 → R) : Fin 4 → Fin 4 → R :=
  fun a b => D a (S b) - D b (S a)

/-- the gradient (df)_a = D_a f -/
def grad (D : Fin 4 → Derivation ℤ R R) (f : R) : Fin 4 → R := fun a => D a f

/-- the 2-form sum_{i,j} beta_ij l_i ∧ l_j built from n covectors l_i (the pullback of the 2-form beta on an n-dimensional space
through a map whose differential has the covector rows l_i) -/
def pull2 {n : ℕ} (l : Fin n → Fin 4 → R) (beta : Fin n → Fin n → R) : Fin 4 → Fin 4 → R :=
  fun a b => ∑ i, ∑ j, beta i j * w11 (l i) (l j) a b

end forms

/-! ## L1: the pullback lemma -/

/-- L1 (alternating maps): a 4-linear alternating map on a space W of dimension <= 3 vanishes, hence so does its composite with
any linear map V → W ("a 4-linear alternating map that factors through a space of dimension 3 vanishes"). -/
def L1_alt_statement : Prop :=
  ∀ (K V W N : Type u) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup N] [Module K N],
    Module.finrank K W ≤ 3 → ∀ (Om : W [⋀^Fin 4]→ₗ[K] N) (L : V →ₗ[K] W), Om.compLinearMap L = 0

/-- L1 (exterior algebra): if theta (= dS at p) is the pullback along L : V → W (dim W <= 3) of a 2-form beta on W
(beta in the second exterior power of the dual of W), then theta ∧ theta = 0. -/
def L1_ext_statement : Prop :=
  ∀ (K V W : Type u) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W],
    Module.finrank K W ≤ 3 → ∀ (L : V →ₗ[K] W) (beta : ExteriorAlgebra K (Module.Dual K W)),
      beta ∈ ⋀[K]^2 (Module.Dual K W) →
      ExteriorAlgebra.map L.dualMap beta * ExteriorAlgebra.map L.dualMap beta = 0

/-- L1 (components on a 4-dimensional space): a 2-form pulled back through three covectors has X ∧ X = 0. -/
def L1_coord_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (l : Fin 3 → Fin 4 → R) (beta : Fin 3 → Fin 3 → R),
    w22 (pull2 l beta) (pull2 l beta) = 0

/-- L1 (differential): S = sum_k F_k dPhi_k with the chain rule dF_k = sum_l G_kl dPhi_l (F_k = f_k(Phi), f_k holomorphic,
G_kl = (d_l f_k)(Phi)) and d d Phi_k = 0: then dS ∧ dS = 0. -/
def L1_diff_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (Phi F : Fin 3 → R) (G : Fin 3 → Fin 3 → R) (S : Fin 4 → R),
    (∀ a, S a = ∑ k, F k * D a (Phi k)) →
    (∀ k a, D a (F k) = ∑ l, G k l * D a (Phi l)) →
    (∀ k a b, D a (D b (Phi k)) = D b (D a (Phi k))) →
    w22 (d1 D S) (d1 D S) = 0

/-- sharpness: with four covectors the conclusion of L1 fails (e0 ∧ e1 + e2 ∧ e3 over ℚ). -/
def L1_dim4_sharp_statement : Prop :=
  ∃ (l : Fin 4 → Fin 4 → ℚ) (beta : Fin 4 → Fin 4 → ℚ), w22 (pull2 l beta) (pull2 l beta) ≠ 0

/-! ## L2: the reduction identity (S^ = b + d chi, dS^ = db, S_N = H S^) -/

/-- L2 (differential): with Sh = b + d chi (d d chi = 0) and SN = H Sh:
dSh = db; dSN ∧ dSN = H^2 db ∧ db + d(H^2) ∧ Sh ∧ db; SN ∧ dSN = H^2 Sh ∧ dSh. -/
def L2_reduction_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (H chi : R) (b Sh SN : Fin 4 → R),
    (∀ a c, D a (D c chi) = D c (D a chi)) →
    (∀ a, Sh a = b a + D a chi) →
    (∀ a, SN a = H * Sh a) →
    d1 D Sh = d1 D b ∧
    w22 (d1 D SN) (d1 D SN) = H ^ 2 * w22 (d1 D b) (d1 D b) + w22 (w11 (grad D (H ^ 2)) Sh) (d1 D b) ∧
    w12 SN (d1 D SN) = fun a c e => H ^ 2 * w12 Sh (d1 D Sh) a c e

/-- L2 (pointwise, d replaced by the given data): h = dH, s = Sh, B = dSh = db, dSN := h ∧ s + H B, d(H^2) := 2 H h. -/
def L2_pointwise_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (H : R) (h s : Fin 4 → R) (B : Fin 4 → Fin 4 → R),
    w22 (fun a c => w11 h s a c + H * B a c) (fun a c => w11 h s a c + H * B a c)
        = H ^ 2 * w22 B B + w22 (w11 (fun a => 2 * H * h a) s) B ∧
    w12 (fun a => H * s a) (fun a c => w11 h s a c + H * B a c) = fun a c e => H ^ 2 * w12 s B a c e

/-! ## The Frobenius lemma (pointwise): S ∧ d(mu S) = mu S ∧ dS -/

/-- pointwise, d(mu S) := dmu ∧ S + mu dS with given data m = dmu, X = dS -/
def frob_pointwise_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (mu : R) (m s : Fin 4 → R) (X : Fin 4 → Fin 4 → R),
    w12 s (fun a c => w11 m s a c + mu * X a c) = fun a c e => mu * w12 s X a c e

/-- differential: S ∧ d(mu S) = mu S ∧ dS (no commutation needed) -/
def frob_diff_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (mu : R) (S : Fin 4 → R),
    w12 S (d1 D (fun a => mu * S a)) = fun a c e => mu * w12 S (d1 D S) a c e

/-- an integrating factor (mu S = df, d d f = 0) forces mu (S ∧ dS) = 0 -/
def frob_integrating_factor_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (mu f : R) (S : Fin 4 → R),
    (∀ a, mu * S a = D a f) → (∀ a c, D a (D c f) = D c (D a f)) →
    ∀ a c e, mu * w12 S (d1 D S) a c e = 0

/-! ## L3: the Brill-Lindquist witness

The numbers below are the exact values at the Brill-Lindquist origin p recorded in `ti1_witness_bl.json` (Gaussian normal
coordinates (t, x, y, z) = indices 0123; S = S_N with lower indices).  The jet-to-component computation is NOT redone in Lean:
Lean certifies (i) that the stated numbers are nonzero, (ii) that the wedge formulas above applied to the stated S(p), dS(p)
reproduce the stated S ∧ dS(p) and dS ∧ dS(p), and (iii) the implications "nonzero => no integrating factor" (via the Frobenius
lemma) and "nonzero => not a pullback through three functions" (via L1). -/

section witness

/-- a rational real number in ℂ -/
noncomputable def rq (q : ℚ) : ℂ := (q : ℂ)

/-- a rational multiple of i in ℂ -/
noncomputable def iq (q : ℚ) : ℂ := (q : ℂ) * Complex.I

/-- S(p): record ti1_witness_bl.json, field S_lower (pasted by script) -/
noncomputable def BL_S : Fin 4 → ℂ := ![rq (0 : ℚ), rq (410741918452368/4191304663060961 : ℚ), rq (32378798103552/4191304663060961 : ℚ), rq (-56477742486912/4191304663060961 : ℚ)]

/-- the strictly upper triangle of dS(p): record ti1_witness_bl.json, field dS (keys 01 02 03 12 13 23; pasted by script) -/
noncomputable def BL_dSu : Fin 4 → Fin 4 → ℂ :=
  ![![0, iq (39055185562320/71252179272036337 : ℚ), iq (-156220742249280/71252179272036337 : ℚ), iq (14288482522800/4191304663060961 : ℚ)],
    ![0, 0, rq (-704959805244685883364/42811062993803062320977 : ℚ), rq (-776984529257071069608/42811062993803062320977 : ℚ)],
    ![0, 0, 0, rq (558324823443309240732/42811062993803062320977 : ℚ)],
    ![0, 0, 0, 0]]

/-- (S ∧ dS)_012 (p): record ti1_witness_bl.json, field exact_values.S_wedge_dS.012 (pasted by script) -/
noncomputable def BL_SdS_012 : ℂ := iq (226404731286302021853189120/1033354986976267989183882484913 : ℚ)

/-- (S ∧ dS)_013 (p): record ti1_witness_bl.json, field exact_values.S_wedge_dS.013 (pasted by script) -/
noncomputable def BL_SdS_013 : ℂ := iq (-101976687007163323262618192640/298639591236141448874142038139857 : ℚ)

/-- (S ∧ dS)_023 (p): record ti1_witness_bl.json, field exact_values.S_wedge_dS.023 (pasted by script) -/
noncomputable def BL_SdS_023 : ℂ := iq (958048708067256453624668160/298639591236141448874142038139857 : ℚ)

/-- (S ∧ dS)_123 (p): record ti1_witness_bl.json, field exact_values.S_wedge_dS.123 (pasted by script) -/
noncomputable def BL_SdS_123 : ℂ := rq (1694861538357125193493947840/1033354986976267989183882484913 : ℚ)

/-- (dS ∧ dS)_0123 (p): record ti1_witness_bl.json, field exact_values.dS_wedge_dS_0123 (pasted by script) -/
noncomputable def BL_dSdS : ℂ := iq (-541626639707754445881678646602700800/3050381535260896447152847432064301341249 : ℚ)

/-- dS(p) as an antisymmetric matrix: dS_ab = U_ab - U_ba with U the strictly upper triangle -/
noncomputable def BL_dS : Fin 4 → Fin 4 → ℂ := fun a b => BL_dSu a b - BL_dSu b a

end witness

/-- the four components of S ∧ dS (p) are nonzero -/
def L3_SdS_nonzero_statement : Prop :=
  BL_SdS_012 ≠ 0 ∧ BL_SdS_013 ≠ 0 ∧ BL_SdS_023 ≠ 0 ∧ BL_SdS_123 ≠ 0

/-- dS ∧ dS (p) is nonzero (S_N) -/
def L3_dSdS_nonzero_statement : Prop :=
  BL_dSdS ≠ 0

/-- the wedge formula applied to the recorded S(p), dS(p) gives the recorded S ∧ dS (p) -/
def L3_SdS_consistency_statement : Prop :=
  w12 BL_S BL_dS 0 1 2 = BL_SdS_012 ∧ w12 BL_S BL_dS 0 1 3 = BL_SdS_013 ∧
  w12 BL_S BL_dS 0 2 3 = BL_SdS_023 ∧ w12 BL_S BL_dS 1 2 3 = BL_SdS_123

/-- the wedge formula applied to the recorded dS(p) gives the recorded dS ∧ dS (p) -/
def L3_dSdS_consistency_statement : Prop :=
  w22 BL_dS BL_dS = BL_dSdS

/-- Pointwise: for every S with S(p), dS(p) the recorded values and every mu with mu(p) != 0, d(mu S)(p) != 0. -/
def L3_dmuS_nonzero_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (ev : R →+* ℂ) (D : Fin 4 → Derivation ℤ R R) (S : Fin 4 → R),
    (∀ a, ev (S a) = BL_S a) → (∀ a c, ev (d1 D S a c) = BL_dS a c) →
    ∀ mu : R, ev mu ≠ 0 → ∃ a c, ev (d1 D (fun i => mu * S i) a c) ≠ 0

/-- no integrating factor: no mu with mu(p) != 0 and mu S = df (d d f = 0) near p. -/
def L3_no_integrating_factor_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (ev : R →+* ℂ) (D : Fin 4 → Derivation ℤ R R) (S : Fin 4 → R),
    (∀ a, ev (S a) = BL_S a) → (∀ a c, ev (d1 D S a c) = BL_dS a c) →
    ¬ ∃ (mu f : R), ev mu ≠ 0 ∧ (∀ a, mu * S a = D a f) ∧ (∀ a c, D a (D c f) = D c (D a f))

/-- For S_N: S with dS(p) the recorded value is not a pullback S = sum_k f_k(Phi) dPhi_k through three functions
Phi = (Phi_1, Phi_2, Phi_3) (e.g. (I, J, psi)) with the holomorphic chain rule, near p. -/
def L3_not_pullback_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (ev : R →+* ℂ) (D : Fin 4 → Derivation ℤ R R) (S : Fin 4 → R),
    (∀ a c, ev (d1 D S a c) = BL_dS a c) →
    ¬ ∃ (Phi F : Fin 3 → R) (G : Fin 3 → Fin 3 → R),
      (∀ a, S a = ∑ k, F k * D a (Phi k)) ∧ (∀ k a, D a (F k) = ∑ l, G k l * D a (Phi l)) ∧
      (∀ k a b, D a (D b (Phi k)) = D b (D a (Phi k)))

end GSWeyl.LT12
