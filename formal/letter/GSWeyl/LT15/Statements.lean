import Mathlib
import GSWeyl.LT12.Statements

/-!
# GSWeyl.LT15: the integrating-factor / exterior-square lemma of the Letter's transfer paragraph - statements, no proof here

Written by hand before any proof file existed.  Each statement is a `Prop`-valued definition `*_statement`; `Proofs.lean` proves
`theorem X : X_statement`, so the type of every theorem IS the statement term.

The Letter claim (Sec. III, paragraph "Darboux class and the transfer to S~ and b", last sentence):
if `mu b = df` with `mu` nonvanishing (of class C^1), then `mu db = - dmu ^ b`, hence
`mu^2 db ^ db = (dmu ^ b) ^ (dmu ^ b) = 0`; so `db ^ db != 0` excludes an integrating factor of `b`.

Setting: EXACTLY the setting of `GSWeyl.LT12`, reused, not re-invented.  The definitions `w11, w12, w22, d1, grad` are those of
`GSWeyl/LT12/Statements.lean`, imported here unchanged as the module `GSWeyl.LT12.Statements`: a commutative ring `R` (functions
or germs), four derivations `D : Fin 4 → Derivation ℤ R R`, a 1-form is `Fin 4 → R`, a 2-form is `Fin 4 → Fin 4 → R`,
`w11 u v = u ∧ v`, `d1 D S = dS`, `grad D f = df`, `w22 X Y` = the 0123 component of the 4-form `X ∧ Y`.
`d d f = 0` enters, as in `GSWeyl.LT12` (`frob_integrating_factor_statement`), as the hypothesis `D a (D c f) = D c (D a f)`.
"mu a unit" is `IsUnit mu` in `R`.  The two lines the lemma rests on are the Leibniz line and the odd-degree line; the abstract
graded-commutative form of the whole argument is added in the last section (a noncommutative ring `A` with the sign rules).
-/

universe u

namespace GSWeyl.LT15

open GSWeyl.LT12

/-! ## The two lines the lemma rests on -/

/-- `u ∧ u = 0` for a 1-form (odd degree): with `u = dmu` this is `dmu ∧ dmu = 0`. -/
def w11_self_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (m : Fin 4 → R), ∀ a b, w11 m m a b = 0

/-- Leibniz line: `d(mu b) = dmu ∧ b + mu db`, componentwise (no commutation hypothesis needed). -/
def leibniz_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (mu : R) (b : Fin 4 → R),
    d1 D (fun a => mu * b a) = fun a c => w11 (grad D mu) b a c + mu * d1 D b a c

/-- odd-degree line: `(m ∧ b) ∧ (m ∧ b) = 0` for any two 1-forms (it rests on `m ∧ m = 0`). -/
def wedge_sq_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (m b : Fin 4 → R), w22 (w11 m b) (w11 m b) = 0

/-- the same with `m = dmu`: `(dmu ∧ b) ∧ (dmu ∧ b) = 0`. -/
def wedge_sq_grad_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (mu : R) (b : Fin 4 → R),
    w22 (w11 (grad D mu) b) (w11 (grad D mu) b) = 0

/-! ## The lemma and its corollary -/

/-- the middle line: `mu b = df` (d d f = 0) gives `mu db = - dmu ∧ b`, componentwise. -/
def mid_identity_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (mu f : R) (b : Fin 4 → R),
    (∀ a, mu * b a = D a f) → (∀ a c, D a (D c f) = D c (D a f)) →
    ∀ a c, mu * d1 D b a c = - w11 (grad D mu) b a c

/-- THE LEMMA as the Letter's sentence states it: `mu` a unit, `mu b = df`, `d d f = 0` imply `mu^2 (db ∧ db) = 0`. -/
def sq_lemma_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (mu f : R) (b : Fin 4 → R),
    IsUnit mu → (∀ a, mu * b a = D a f) → (∀ a c, D a (D c f) = D c (D a f)) →
    mu ^ 2 * w22 (d1 D b) (d1 D b) = 0

/-- the same lemma WITHOUT the unit hypothesis (the unit is not used to reach `mu^2 db ∧ db = 0`). -/
def sq_lemma_nounit_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (mu f : R) (b : Fin 4 → R),
    (∀ a, mu * b a = D a f) → (∀ a c, D a (D c f) = D c (D a f)) →
    mu ^ 2 * w22 (d1 D b) (d1 D b) = 0

/-- COROLLARY: if `db ∧ db != 0` then no unit `mu` and function `f` (d d f = 0) with `mu b = df` exist. -/
def corollary_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (b : Fin 4 → R),
    w22 (d1 D b) (d1 D b) ≠ 0 →
    ¬ ∃ (mu f : R), IsUnit mu ∧ (∀ a, mu * b a = D a f) ∧ (∀ a c, D a (D c f) = D c (D a f))

/-- the corollary with the unit hypothesis DROPPED (it is a statement about all rings; it is FALSE, see `cor_nounit_false_statement`). -/
def cor_nounit_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Fin 4 → Derivation ℤ R R) (b : Fin 4 → R),
    w22 (d1 D b) (d1 D b) ≠ 0 →
    ¬ ∃ (mu f : R), (∀ a, mu * b a = D a f) ∧ (∀ a c, D a (D c f) = D c (D a f))

/-- the unit-free corollary is false (already in `ℤ[x0,x1,x2,x3]` with `b = x0 dx1 + x2 dx3`, `mu = 0`, `f = 0`):
the unit hypothesis is NEEDED for the corollary. -/
def cor_nounit_false_statement : Prop :=
  ¬ cor_nounit_statement.{0}

/-- non-vacuity of the hypotheses of the lemma: a ring, derivations, a unit `mu`, `f`, a nonzero `b` with `mu b = df`, `d d f = 0`. -/
def nonvac_statement : Prop :=
  ∃ (R : Type) (_ : CommRing R) (D : Fin 4 → Derivation ℤ R R) (mu f : R) (b : Fin 4 → R),
    IsUnit mu ∧ (∀ a, mu * b a = D a f) ∧ (∀ a c, D a (D c f) = D c (D a f)) ∧ ∃ a, b a ≠ 0

/-! ## The abstract graded-commutative form (odd-degree sign rules as hypotheses) -/

/-- `a` odd with `a a = 0` and `a b + b a = 0` give `(a b)(a b) = 0`. -/
def odd_sq_abstract_statement : Prop :=
  ∀ (A : Type u) [Ring A] (a b : A), a * a = 0 → a * b + b * a = 0 → (a * b) * (a * b) = 0

/-- in Mathlib's exterior algebra: `(ι x ι y)(ι x ι y) = 0` for any two vectors. -/
def ext_wedge_sq_statement : Prop :=
  ∀ (K M : Type u) [CommRing K] [AddCommGroup M] [Module K M] (x y : M),
    (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) * (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) = 0

/-- abstract lemma: in a ring `A` (the algebra of forms) with `mu` commuting with `DB` (`mu` of degree zero), `mu DB = - dm b`,
`dm dm = 0`, `dm b + b dm = 0`: `mu^2 (DB DB) = 0`. -/
def abstract_sq_statement : Prop :=
  ∀ (A : Type u) [Ring A] (mu DB dm b : A), mu * DB = DB * mu → mu * DB = - (dm * b) →
    dm * dm = 0 → dm * b + b * dm = 0 → mu ^ 2 * (DB * DB) = 0

/-- abstract corollary: with `mu` a unit of `A` the conclusion is `DB DB = 0`. -/
def abstract_cor_statement : Prop :=
  ∀ (A : Type u) [Ring A] (mu DB dm b : A), IsUnit mu → mu * DB = DB * mu → mu * DB = - (dm * b) →
    dm * dm = 0 → dm * b + b * dm = 0 → DB * DB = 0

end GSWeyl.LT15
