import Mathlib

/-!
# GSWeyl.LT13: the value-only lemma and the density core of Theorem 1(i) and (iii) - statements, no proof here

These are the algebraic steps of the value-only lemma (cited in Sec. IX of the Letter "Beyond the two invariants: the covector of a
Petrov type-I vacuum") and the density core of Theorem 1(i) (analytic dichotomy) and Theorem 1(iii) (genericity); `DICTIONARY.md`
maps every theorem to its label.  Each statement is a `Prop`-valued definition `*_statement`; `Proofs.lean` proves
`theorem X : X_statement`, so the type of every theorem IS the statement term.  The statements were written by hand before any
proof or build could prove them.  The sharpness data of section `sharpness` (V3) are transcribed by script from the exact record of
the two sharpness examples of the value-only lemma ("each premise is needed"); they are never typed by hand.

Reading of the value-only lemma.  At the point p the covectors live in `ℂ^4 = (T*_p M) ⊗ ℂ` (a real basis of `T_p M` identifies `T_p M ⊗ ℂ` with
`ℂ^4`), conjugation is componentwise, a real tangent vector is an `x : Fin 4 → ℝ`, a covector `α` pairs with it by
`dotv α (rv x) = ∑ α_i x_i`, a 2-form is a component array `Fin 4 → Fin 4 → ℂ`, and `lam2 V` is the second exterior power of `V` read
as 2-forms (the span of the wedges `α ∧ β`, `α, β ∈ V`).  `w22 θ θ` is the component of `θ ∧ θ` (conventions of the witness computation, as in `GSWeyl.LT12`): `(θ ∧ θ)_0123 = 2 (θ01 θ23 - θ02 θ13 + θ03 θ12)`.

Differential reading (as in `GSWeyl.LT12`).  `R` is a commutative ring of functions (germs at p), `D a` the coordinate derivations (any additive
maps with the Leibniz rule: `Derivation ℤ R R`), `ev : R →+* ℂ` evaluation at p, `c : R →+* R` complex conjugation of functions
(`D a (c f) = c (D a f)`, `ev (c f) = conj (ev f)`; p is a real point).  The real chain rule at p for `g_k = f_k ∘ Φ` with `f_k`
real-differentiable on `ℂ^3 = ℝ^6` reads `d g_k (p) = ∑_j (A_kj dΦ_j(p) + B_kj d(conj Φ_j)(p))` with `A_kj = (∂_Re - i ∂_Im) f_k / 2`,
`B_kj = (∂_Re + i ∂_Im) f_k / 2` (Wirtinger coefficients, values at p): hypothesis `ValueOnly`.  The jet-to-component step (that a
given C^2 function has those partial derivatives) is not formalised: the ring abstracts it.
-/

universe u

namespace GSWeyl.LT13

section forms
variable {R : Type*} [CommRing R]

/-- (u ∧ v)_ab = u_a v_b - u_b v_a -/
def w11 (u v : Fin 4 → R) : Fin 4 → Fin 4 → R := fun a b => u a * v b - u b * v a

/-- (X ∧ Y)_0123 = X01 Y23 - X02 Y13 + X03 Y12 + Y01 X23 - Y02 X13 + Y03 X12 -/
def w22 (X Y : Fin 4 → Fin 4 → R) : R :=
  X 0 1 * Y 2 3 - X 0 2 * Y 1 3 + X 0 3 * Y 1 2 + (Y 0 1 * X 2 3 - Y 0 2 * X 1 3 + Y 0 3 * X 1 2)

/-- the exterior derivative of a 1-form in components: (dS)_ab = D_a S_b - D_b S_a -/
def d1 (D : Fin 4 → Derivation ℤ R R) (S : Fin 4 → R) : Fin 4 → Fin 4 → R :=
  fun a b => D a (S b) - D b (S a)

end forms

/-! ## The complexified cotangent space at p, componentwise -/

/-- componentwise complex conjugation (the real structure of `ℂ^4`) -/
def conjv (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun i => starRingEnd ℂ (v i)

/-- the pairing `∑ α_i v_i` of a covector with a vector -/
def dotv (α v : Fin 4 → ℂ) : ℂ := ∑ i, α i * v i

/-- a real vector as a complex vector -/
def rv (x : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => (x i : ℂ)

/-- the contraction `i_x θ` of a 2-form: `(i_x θ)_j = ∑_i x_i θ_ij` -/
def contr (x : Fin 4 → ℂ) (θ : Fin 4 → Fin 4 → ℂ) : Fin 4 → ℂ := fun j => ∑ i, x i * θ i j

/-- the second exterior power `Λ²V` of a subspace `V ⊆ ℂ^4` of covectors, read as 2-forms: the span of the wedges `α ∧ β` -/
def lam2 (V : Submodule ℂ (Fin 4 → ℂ)) : Submodule ℂ (Fin 4 → Fin 4 → ℂ) :=
  Submodule.span ℂ {θ | ∃ α ∈ V, ∃ β ∈ V, θ = w11 α β}

/-! ## V1: the linear-algebra core of the value-only lemma -/

/-- V1 (exterior algebra, abstract): for a 3-dimensional subspace `V` of any complex vector space `W`, every element `θ` of the
second exterior power of `V` (pushed into the exterior algebra of `W`) has zero square (`Λ⁴V = 0`; step (iv) of the first proof of the value-only lemma). -/
def V1_sq_statement : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] (V : Submodule ℂ W),
    Module.finrank ℂ V = 3 → ∀ θ ∈ ⋀[ℂ]^2 V,
      ExteriorAlgebra.map V.subtype θ * ExteriorAlgebra.map V.subtype θ = 0

/-- V1 (real kernel, existence): a conjugation-stable 3-dimensional subspace `V` of the complexified cotangent space `ℂ^4` is
annihilated by a nonzero REAL vector (second proof of the value-only lemma, first sentence: V is the complexification of a real 3-space). -/
def V1_real_statement : Prop :=
  ∀ V : Submodule ℂ (Fin 4 → ℂ), Module.finrank ℂ V = 3 → (∀ α ∈ V, conjv α ∈ V) →
    ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ ∀ α ∈ V, dotv α (rv x) = 0

/-- V1 (interior product): a vector annihilating `V` annihilates `Λ²V` under `i_x` (second proof of the value-only lemma: `i_X dS(p) = 0`). -/
def V1_ker_statement : Prop :=
  ∀ (V : Submodule ℂ (Fin 4 → ℂ)) (x : Fin 4 → ℂ), (∀ α ∈ V, dotv α x = 0) → ∀ θ ∈ lam2 V, contr x θ = 0

/-- V1 (Pfaffian): a 2-form on `ℂ^4` with a nonzero kernel vector has zero square ("its square is its Pfaffian times a volume form"). -/
def V1_pf_statement : Prop :=
  ∀ (θ : Fin 4 → Fin 4 → ℂ) (x : Fin 4 → ℂ), (∀ i j, θ i j = - θ j i) → x ≠ 0 → contr x θ = 0 → w22 θ θ = 0

/-- V1 (real-kernel version, end to end): for a conjugation-stable 3-dimensional `V` there is a real nonzero `x` annihilating `V`
with `i_x θ = 0` and `θ ∧ θ = 0` for every `θ ∈ Λ²V`. -/
def V1_chain_statement : Prop :=
  ∀ V : Submodule ℂ (Fin 4 → ℂ), Module.finrank ℂ V = 3 → (∀ α ∈ V, conjv α ∈ V) →
    ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ (∀ α ∈ V, dotv α (rv x) = 0) ∧ ∀ θ ∈ lam2 V, contr (rv x) θ = 0 ∧ w22 θ θ = 0

/-! ## V2: the chain-rule step and the value-only lemma -/

/-- the data of a value-only representation `S = ∑ g_k dΦ_k`, `g_k = F_k` with the real chain rule at p (Wirtinger coefficients
`A`, `B`), `d d Φ_k = 0`, and a conjugation `c` on the ring -/
def ValueOnly {R : Type*} [CommRing R] (D : Fin 4 → Derivation ℤ R R) (ev : R →+* ℂ) (c : R →+* R)
    (Phi F : Fin 3 → R) (A B : Fin 3 → Fin 3 → ℂ) (S : Fin 4 → R) : Prop :=
  (∀ f a, D a (c f) = c (D a f)) ∧ (∀ f, ev (c f) = starRingEnd ℂ (ev f)) ∧
  (∀ a, S a = ∑ k, F k * D a (Phi k)) ∧
  (∀ k a, ev (D a (F k)) = ∑ j, (A k j * ev (D a (Phi j)) + B k j * ev (D a (c (Phi j))))) ∧
  (∀ k a b, D a (D b (Phi k)) = D b (D a (Phi k)))

/-- `V = span_ℂ{S(p), dI(p), dJ(p)}` (premise (P1) says `dim V = 3`, (P2) says `conj V = V`) -/
def VP {R : Type*} [CommRing R] (D : Fin 4 → Derivation ℤ R R) (ev : R →+* ℂ) (S : Fin 4 → R) (I J : R) :
    Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.span ℂ (Set.range ![fun a => ev (S a), fun a => ev (D a I), fun a => ev (D a J)])

/-- V2 step (i): `S(p) = ∑ f_k dΦ_k(p)` and `dim span{S(p), dI(p), dJ(p)} = 3` force `f_3 ≠ 0` and `dψ(p) ∈ V`. -/
def V2_stepi_statement : Prop :=
  ∀ (s dI dJ dpsi : Fin 4 → ℂ) (f : Fin 3 → ℂ),
    s = f 0 • dI + f 1 • dJ + f 2 • dpsi →
    Module.finrank ℂ (Submodule.span ℂ (Set.range ![s, dI, dJ])) = 3 →
    f 2 ≠ 0 ∧ dpsi ∈ Submodule.span ℂ (Set.range ![s, dI, dJ])

/-- V2 (chain rule): if `dΦ_j(p)` lie in a conjugation-stable `V`, then `dS(p) = ∑_k dg_k ∧ dΦ_k` lies in `Λ²V`
(first proof of the value-only lemma, steps (ii)-(iii)). -/
def V2_chain_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (ev : R →+* ℂ) (c : R →+* R)
    (Phi F : Fin 3 → R) (A B : Fin 3 → Fin 3 → ℂ) (S : Fin 4 → R) (V : Submodule ℂ (Fin 4 → ℂ)),
    ValueOnly D ev c Phi F A B S →
    (∀ j, (fun a => ev (D a (Phi j))) ∈ V) → (∀ α ∈ V, conjv α ∈ V) →
    (fun a b => ev (d1 D S a b)) ∈ lam2 V

/-- The value-only lemma (value-only exclusion, three generators): under (P1) `dim V = 3` and (P2) `conj V = V`, a value-only
representation forces `(dS ∧ dS)(p) = 0`. -/
def V2_lemmaV_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (ev : R →+* ℂ) (c : R →+* R)
    (Phi F : Fin 3 → R) (A B : Fin 3 → Fin 3 → ℂ) (S : Fin 4 → R),
    ValueOnly D ev c Phi F A B S →
    Module.finrank ℂ (VP D ev S (Phi 0) (Phi 1)) = 3 →
    (∀ α ∈ VP D ev S (Phi 0) (Phi 1), conjv α ∈ VP D ev S (Phi 0) (Phi 1)) →
    w22 (fun a b => ev (d1 D S a b)) (fun a b => ev (d1 D S a b)) = 0

/-- The value-only lemma, contrapositive: (P1), (P2), (P3) `(dS ∧ dS)(p) ≠ 0` exclude every value-only representation `S = ∑ F_k dΦ_k` with
`Φ = (I, J, ψ)`, for every `ψ`. -/
def V2_exclusion_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (ev : R →+* ℂ) (c : R →+* R) (S : Fin 4 → R) (I J : R),
    Module.finrank ℂ (VP D ev S I J) = 3 → (∀ α ∈ VP D ev S I J, conjv α ∈ VP D ev S I J) →
    w22 (fun a b => ev (d1 D S a b)) (fun a b => ev (d1 D S a b)) ≠ 0 →
    ¬ ∃ (psi : R) (F : Fin 3 → R) (A B : Fin 3 → Fin 3 → ℂ), ValueOnly D ev c ![I, J, psi] F A B S

/-! ## V3: the sharpness instances (each premise is needed)

The ring is `ℂ[x0, x1, x2, x3]` (polynomial functions of the real coordinates, complex coefficients), `DX a = ∂/∂x_a`, `cX` conjugates
the coefficients, `evX p` evaluates at the REAL point `p`.  The data of the two instances are transcribed by script from the exact record of the sharpness examples; the instance `ex3_*`
(non-vacuity of the value-only lemma: (P1), (P2) hold, `dS ≠ 0`) is written by hand and checked by an exact computation. -/

section sharpness

/-- polynomial functions of the real coordinates (x0, x1, x2, x3) with complex coefficients -/
abbrev RX : Type := MvPolynomial (Fin 4) ℂ

/-- the coordinate function x_i -/
noncomputable abbrev Xc (i : Fin 4) : RX := MvPolynomial.X i

/-- a complex constant -/
noncomputable abbrev Cc (z : ℂ) : RX := MvPolynomial.C z

/-- the coordinate derivation ∂/∂x_a -/
noncomputable def DX (a : Fin 4) : Derivation ℤ RX RX := (MvPolynomial.pderiv a).restrictScalars ℤ

/-- complex conjugation of polynomial functions: conjugate the coefficients (the variables are real) -/
noncomputable def cX : RX →+* RX := MvPolynomial.map (starRingEnd ℂ)

/-- evaluation at the point p (a real point when `conjv p = p`) -/
noncomputable def evX (p : Fin 4 → ℂ) : RX →+* ℂ := MvPolynomial.eval p

/-- ex1 (sharpness without conjugation stability): I = x1 + i x0, J = x2, psi = x3, S = (1 + Re I) dJ + (Im I) dpsi; transcribed by script -/
noncomputable def ex1_pt : Fin 4 → ℂ := ![((1 : ℂ)), ((0 : ℂ)), ((0 : ℂ)), ((0 : ℂ))]

noncomputable def ex1_Phi : Fin 3 → RX := ![Cc ((1 : ℂ) * Complex.I) * Xc 0 + Cc ((1 : ℂ)) * Xc 1,
    Cc ((1 : ℂ)) * Xc 2,
    Cc ((1 : ℂ)) * Xc 3]

noncomputable def ex1_F : Fin 3 → RX := ![0,
    Cc ((1 : ℂ)) * Xc 1 + Cc ((1 : ℂ)),
    Cc ((1 : ℂ)) * Xc 0]

noncomputable def ex1_A : Fin 3 → Fin 3 → ℂ :=
  ![![((0 : ℂ)), ((0 : ℂ)), ((0 : ℂ))],
    ![((1 / 2 : ℂ)), ((0 : ℂ)), ((0 : ℂ))],
    ![((-1 / 2 : ℂ) * Complex.I), ((0 : ℂ)), ((0 : ℂ))]]

noncomputable def ex1_B : Fin 3 → Fin 3 → ℂ :=
  ![![((0 : ℂ)), ((0 : ℂ)), ((0 : ℂ))],
    ![((1 / 2 : ℂ)), ((0 : ℂ)), ((0 : ℂ))],
    ![((1 / 2 : ℂ) * Complex.I), ((0 : ℂ)), ((0 : ℂ))]]

noncomputable def ex1_S : Fin 4 → RX := fun a => ∑ k, ex1_F k * DX a (ex1_Phi k)

/-- (dS ∧ dS)(p): the exact recorded value (transcribed by script) -/
noncomputable def ex1_w22 : ℂ := ((2 : ℂ))

/-- ex2 (sharpness without rank three): I = x0, J = x1, psi = x2 + i x3, S = Re(psi) dI + Im(psi) dJ; transcribed by script -/
noncomputable def ex2_pt : Fin 4 → ℂ := ![((0 : ℂ)), ((0 : ℂ)), ((0 : ℂ)), ((0 : ℂ))]

noncomputable def ex2_Phi : Fin 3 → RX := ![Cc ((1 : ℂ)) * Xc 0,
    Cc ((1 : ℂ)) * Xc 1,
    Cc ((1 : ℂ)) * Xc 2 + Cc ((1 : ℂ) * Complex.I) * Xc 3]

noncomputable def ex2_F : Fin 3 → RX := ![Cc ((1 : ℂ)) * Xc 2,
    Cc ((1 : ℂ)) * Xc 3,
    0]

noncomputable def ex2_A : Fin 3 → Fin 3 → ℂ :=
  ![![((0 : ℂ)), ((0 : ℂ)), ((1 / 2 : ℂ))],
    ![((0 : ℂ)), ((0 : ℂ)), ((-1 / 2 : ℂ) * Complex.I)],
    ![((0 : ℂ)), ((0 : ℂ)), ((0 : ℂ))]]

noncomputable def ex2_B : Fin 3 → Fin 3 → ℂ :=
  ![![((0 : ℂ)), ((0 : ℂ)), ((1 / 2 : ℂ))],
    ![((0 : ℂ)), ((0 : ℂ)), ((1 / 2 : ℂ) * Complex.I)],
    ![((0 : ℂ)), ((0 : ℂ)), ((0 : ℂ))]]

noncomputable def ex2_S : Fin 4 → RX := fun a => ∑ k, ex2_F k * DX a (ex2_Phi k)

/-- (dS ∧ dS)(p): the exact recorded value (transcribed by script) -/
noncomputable def ex2_w22 : ℂ := ((-2 : ℂ))

/-- ex3 (hand-written, checked by an exact computation): Phi = (x1, x2, x3), S = x1 dx2 + (1 + x3) dx3, p = 0 -/
noncomputable def ex3_pt : Fin 4 → ℂ := ![0, 0, 0, 0]

noncomputable def ex3_Phi : Fin 3 → RX := ![Xc 1, Xc 2, Xc 3]

noncomputable def ex3_F : Fin 3 → RX := ![0, Xc 1, 1 + Xc 3]

noncomputable def ex3_A : Fin 3 → Fin 3 → ℂ := ![![0, 0, 0], ![1, 0, 0], ![0, 0, 1]]

noncomputable def ex3_B : Fin 3 → Fin 3 → ℂ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

noncomputable def ex3_S : Fin 4 → RX := fun a => ∑ k, ex3_F k * DX a (ex3_Phi k)


/-- (without P2) ex1 satisfies the value-only representation with (P1) `dim V = 3`, but `V` is not conjugation-stable and
`(dS ∧ dS)(p) = ex1_w22 ≠ 0` (rank 3, rank with conjugates 4). -/
def V3a_statement : Prop :=
  ValueOnly DX (evX ex1_pt) cX ex1_Phi ex1_F ex1_A ex1_B ex1_S ∧
  Module.finrank ℂ (VP DX (evX ex1_pt) ex1_S (ex1_Phi 0) (ex1_Phi 1)) = 3 ∧
  ¬ (∀ α ∈ VP DX (evX ex1_pt) ex1_S (ex1_Phi 0) (ex1_Phi 1), conjv α ∈ VP DX (evX ex1_pt) ex1_S (ex1_Phi 0) (ex1_Phi 1)) ∧
  w22 (fun a b => evX ex1_pt (d1 DX ex1_S a b)) (fun a b => evX ex1_pt (d1 DX ex1_S a b)) = ex1_w22 ∧ ex1_w22 ≠ 0

/-- (without P1) ex2 satisfies the value-only representation with (P2) `V` conjugation-stable, but `dim V ≠ 3`, `dψ(p) ∉ V` and
`(dS ∧ dS)(p) = ex2_w22 ≠ 0` (rank at 0 equal to 2). -/
def V3b_statement : Prop :=
  ValueOnly DX (evX ex2_pt) cX ex2_Phi ex2_F ex2_A ex2_B ex2_S ∧
  (∀ α ∈ VP DX (evX ex2_pt) ex2_S (ex2_Phi 0) (ex2_Phi 1), conjv α ∈ VP DX (evX ex2_pt) ex2_S (ex2_Phi 0) (ex2_Phi 1)) ∧
  Module.finrank ℂ (VP DX (evX ex2_pt) ex2_S (ex2_Phi 0) (ex2_Phi 1)) ≠ 3 ∧
  (fun a => evX ex2_pt (DX a (ex2_Phi 2))) ∉ VP DX (evX ex2_pt) ex2_S (ex2_Phi 0) (ex2_Phi 1) ∧
  w22 (fun a b => evX ex2_pt (d1 DX ex2_S a b)) (fun a b => evX ex2_pt (d1 DX ex2_S a b)) = ex2_w22 ∧ ex2_w22 ≠ 0

/-- non-vacuity of the value-only lemma (hand-written instance ex3, `S = x1 dx2 + (1 + x3) dx3`, `Φ = (x1, x2, x3)`, `p = 0`): all hypotheses of
`V2_lemmaV_statement` hold, `dS(p) ≠ 0`, and by the value-only lemma `(dS ∧ dS)(p) = 0` (so the conclusion is a nontrivial vanishing). -/
def V3c_nonvac_statement : Prop :=
  ValueOnly DX (evX ex3_pt) cX ex3_Phi ex3_F ex3_A ex3_B ex3_S ∧
  Module.finrank ℂ (VP DX (evX ex3_pt) ex3_S (ex3_Phi 0) (ex3_Phi 1)) = 3 ∧
  (∀ α ∈ VP DX (evX ex3_pt) ex3_S (ex3_Phi 0) (ex3_Phi 1), conjv α ∈ VP DX (evX ex3_pt) ex3_S (ex3_Phi 0) (ex3_Phi 1)) ∧
  ∃ a b, evX ex3_pt (d1 DX ex3_S a b) ≠ 0

end sharpness

/-! ## D: the density core of Theorem 1(i) and (iii) -/

/-- D1 (identity theorem, open connected subset of a real normed space, e.g. `ℝ^n`; the series version of the identity-theorem core of Theorem 1(i)): a function
`f : U → F` that is real-analytic (convergent power series at every point) on an open connected `U` and nonzero at one point has
an open dense nonzero set in `U`.  (The manifold version is stated in `StatementsD1M.lean`.) -/
def D1_open_statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F), IsOpen U → IsPreconnected U → AnalyticOnNhd ℝ f U →
    ∀ x₀ ∈ U, f x₀ ≠ 0 → IsOpen {x | x ∈ U ∧ f x ≠ 0} ∧ U ⊆ closure {x | x ∈ U ∧ f x ≠ 0}

/-- non-vacuity of D1: a real-analytic function on `ℝ` (a connected open set) with `f 1 ≠ 0` and a zero (`f = id`). -/
def D1_nonvac_statement : Prop :=
  ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ ∧ f 1 ≠ 0 ∧ f 0 = 0

/-- D2: the image of a dense set under a continuous surjection is dense. -/
def D2_statement : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (g : X → Y), Continuous g → Function.Surjective g →
    ∀ s : Set X, Dense s → Dense (g '' s)

/-- D3 (the density step of Theorem 1(iii), abstracted): `U` an open connected subset of a real vector space (the parameter space `Π_k`),
`f₁, f₂` real-analytic on `U` (`N_Y ∘ π ∘ Ψ_k` and `Δ ∘ π ∘ Ψ_k`) each nonzero somewhere, `Ψ` continuous on `U` with image `T`
(`E^k_p`), `W` open with `W ∩ T ≠ ∅`: there is a parameter at which both functions are nonzero and `Ψ` lands in `W`. -/
def D3_statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Type u) [TopologicalSpace Y]
    (U : Set E) (f₁ f₂ : E → ℝ) (Ψ : E → Y) (T W : Set Y),
    IsOpen U → IsPreconnected U → AnalyticOnNhd ℝ f₁ U → AnalyticOnNhd ℝ f₂ U →
    (∃ x ∈ U, f₁ x ≠ 0) → (∃ x ∈ U, f₂ x ≠ 0) → ContinuousOn Ψ U → Ψ '' U = T → IsOpen W → (W ∩ T).Nonempty →
    ∃ x ∈ U, f₁ x ≠ 0 ∧ f₂ x ≠ 0 ∧ Ψ x ∈ W

end GSWeyl.LT13
