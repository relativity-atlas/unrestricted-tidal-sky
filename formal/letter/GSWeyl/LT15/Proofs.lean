import Mathlib
import GSWeyl.LT15.Statements

/-!
# GSWeyl.LT15: proofs of the statements of `GSWeyl/LT15/Statements.lean` (no statement is retyped)

Written by hand after the statements were fixed.  Each theorem `X` has as its type the `Prop` definition
`X_statement`.

Dependencies: wedge_sq_grad uses wedge_sq; mid_identity uses leibniz; sq_lemma_nounit uses
mid_identity and wedge_sq_grad; sq_lemma uses sq_lemma_nounit; corollary uses sq_lemma_nounit; cor_nounit_false and nonvac use the
helper ring `R4` (the polynomial ring in four variables over the integers with its four partial derivations `D4`); ext_wedge_sq uses
odd_sq_abstract; abstract_sq uses odd_sq_abstract; abstract_cor uses abstract_sq.
-/

universe u

namespace GSWeyl.LT15

open GSWeyl.LT12

/-! ## The two lines the lemma rests on -/

theorem w11_self : w11_self_statement.{u} := by
  intro R _ m a b
  simp only [w11]
  ring

theorem leibniz : leibniz_statement.{u} := by
  intro R _ D mu b
  funext a c
  simp only [d1, w11, grad, Derivation.leibniz, smul_eq_mul]
  ring

theorem wedge_sq : wedge_sq_statement.{u} := by
  intro R _ m b
  simp only [w22, w11]
  ring

theorem wedge_sq_grad : wedge_sq_grad_statement.{u} := by
  intro R _ D mu b
  exact wedge_sq R (grad D mu) b

/-! ## The lemma and its corollary -/

theorem mid_identity : mid_identity_statement.{u} := by
  intro R _ D mu f b hb hc a c
  have h : d1 D (fun a => mu * b a) a c = w11 (grad D mu) b a c + mu * d1 D b a c :=
    congrFun (congrFun (leibniz R D mu b) a) c
  have hz : d1 D (fun a => mu * b a) a c = 0 := by
    simp only [d1, hb]
    rw [hc a c]
    ring
  rw [hz] at h
  linear_combination -h

theorem sq_lemma_nounit : sq_lemma_nounit_statement.{u} := by
  intro R _ D mu f b hb hc
  have key : ∀ a c, mu * d1 D b a c = - w11 (grad D mu) b a c := mid_identity R D mu f b hb hc
  have h0 := wedge_sq_grad R D mu b
  have e : mu ^ 2 * w22 (d1 D b) (d1 D b)
      = w22 (fun a c => mu * d1 D b a c) (fun a c => mu * d1 D b a c) := by
    simp only [w22]
    ring
  rw [e]
  have e2 : (fun a c => mu * d1 D b a c) = fun a c => - w11 (grad D mu) b a c :=
    funext fun a => funext fun c => key a c
  rw [e2]
  simp only [w22, w11] at h0 ⊢
  linear_combination h0

theorem sq_lemma : sq_lemma_statement.{u} := by
  intro R _ D mu f b _ hb hc
  exact sq_lemma_nounit R D mu f b hb hc

theorem corollary : corollary_statement.{u} := by
  intro R _ D b hne ⟨mu, f, hu, hb, hc⟩
  have h := sq_lemma_nounit R D mu f b hb hc
  have hu2 : IsUnit (mu ^ 2) := hu.pow 2
  exact hne (hu2.mul_right_eq_zero.mp h)

/-! ## The witness ring for the non-vacuity and the falsity of the unit-free corollary -/

/-- the polynomial ring in four variables over the integers, as a synonym so that every instance on it comes from ONE `CommRing`. -/
def R4 : Type := MvPolynomial (Fin 4) ℤ

noncomputable instance : CommRing R4 := inferInstanceAs (CommRing (MvPolynomial (Fin 4) ℤ))

instance : CharZero R4 := inferInstanceAs (CharZero (MvPolynomial (Fin 4) ℤ))

/-- the variable `x_i` -/
noncomputable def X4 (i : Fin 4) : R4 := MvPolynomial.X i

/-- the partial derivative `d/dx_i` as a map `R4 → R4` (Mathlib's `MvPolynomial.pderiv`, through the definitional unfolding of `R4`) -/
noncomputable def pd (i : Fin 4) (p : R4) : R4 := MvPolynomial.pderiv i (show MvPolynomial (Fin 4) ℤ from p)

lemma pd_zero (i : Fin 4) : pd i 0 = 0 := map_zero (MvPolynomial.pderiv i)

lemma pd_add (i : Fin 4) (p q : R4) : pd i (p + q) = pd i p + pd i q := map_add (MvPolynomial.pderiv i) _ _

lemma pd_mul (i : Fin 4) (p q : R4) : pd i (p * q) = p * pd i q + q * pd i p := by
  have h := Derivation.leibniz (MvPolynomial.pderiv i) (show MvPolynomial (Fin 4) ℤ from p)
    (show MvPolynomial (Fin 4) ℤ from q)
  rw [smul_eq_mul, smul_eq_mul] at h
  exact h

/-- the partial derivation `d/dx_i` as a derivation of `R4` over `ℤ` -/
noncomputable def D4 (i : Fin 4) : Derivation ℤ R4 R4 :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap ({ toFun := pd i, map_zero' := pd_zero i, map_add' := pd_add i } : R4 →+ R4))
    (fun p q => by
      change pd i (p * q) = p • pd i q + q • pd i p
      rw [smul_eq_mul, smul_eq_mul]
      exact pd_mul i p q)

lemma D4_apply (i : Fin 4) (p : R4) : D4 i p = pd i p := rfl

lemma D4_X (i j : Fin 4) : D4 i (X4 j) = if i = j then 1 else 0 := by
  rw [D4_apply]
  change MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin 4) ℤ) = _
  rw [MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    exact Pi.single_eq_same i _
  · simp only [h, ↓reduceIte]
    exact Pi.single_eq_of_ne (Ne.symm h) _

theorem cor_nounit_false : cor_nounit_false_statement := by
  intro h
  let b : Fin 4 → R4 := ![0, X4 0, 0, X4 2]
  have h2 : ¬ ((1 : R4) + 1 = 0) := by
    rw [one_add_one_eq_two]
    exact two_ne_zero
  have hne : w22 (d1 D4 b) (d1 D4 b) ≠ 0 := by
    simpa [w22, d1, b, D4_X] using h2
  exact h R4 D4 b hne ⟨0, 0, by intro a; simp, by intro a c; simp⟩

theorem nonvac : nonvac_statement := by
  refine ⟨R4, inferInstance, D4, 1, X4 0, fun a => D4 a (X4 0), isUnit_one, ?_, ?_, ⟨0, ?_⟩⟩
  · intro a
    simp
  · intro a c
    simp only [D4_X]
    split_ifs <;> simp
  · simp [D4_X]

/-! ## The abstract form -/

theorem odd_sq_abstract : odd_sq_abstract_statement.{u} := by
  intro A _ a b haa hab
  have h : b * a = -(a * b) := eq_neg_of_add_eq_zero_right hab
  calc a * b * (a * b) = a * (b * a) * b := by noncomm_ring
    _ = a * (-(a * b)) * b := by rw [h]
    _ = -((a * a) * b * b) := by noncomm_ring
    _ = 0 := by rw [haa]; simp

theorem ext_wedge_sq : ext_wedge_sq_statement.{u} := by
  intro K M _ _ _ x y
  have h := ExteriorAlgebra.ι_sq_zero (R := K) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero] at h
  exact odd_sq_abstract _ _ _ (ExteriorAlgebra.ι_sq_zero x) (by simpa only [zero_add, add_zero] using h)

theorem abstract_sq : abstract_sq_statement.{u} := by
  intro A _ mu DB dm b hc hm hdd hdb
  have h1 : (dm * b) * (dm * b) = 0 := odd_sq_abstract A dm b hdd hdb
  calc mu ^ 2 * (DB * DB) = mu * (mu * DB) * DB := by rw [pow_two]; noncomm_ring
    _ = mu * (DB * mu) * DB := by rw [hc]
    _ = (mu * DB) * (mu * DB) := by noncomm_ring
    _ = (-(dm * b)) * (-(dm * b)) := by rw [hm]
    _ = 0 := by rw [neg_mul_neg]; exact h1

theorem abstract_cor : abstract_cor_statement.{u} := by
  intro A _ mu DB dm b hu hc hm hdd hdb
  have h := abstract_sq A mu DB dm b hc hm hdd hdb
  exact (hu.pow 2).mul_right_eq_zero.mp h

end GSWeyl.LT15
