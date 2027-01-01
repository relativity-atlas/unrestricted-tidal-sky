import Mathlib
import GSWeyl.LT12.Statements

/-!
# GSWeyl.LT16: the algebra of the Nijenhuis tensor of the almost-complex structure of a null tetrad, and its relation to the covector b of the Letter - statements, no proof here

Each statement is a `Prop`-valued definition `*_statement`; `Proofs.lean` proves `theorem X : X_statement`, so the type of every theorem IS the
statement term and a claim can be read here without reading any proof.  The statements were written before any proof was written.

Setting: the component-form setting of `GSWeyl.LT12`, as `GSWeyl.LT15` reuses it.  From `GSWeyl.LT12.Statements` this file uses `w11` (the wedge of two 1-forms in components, `(u ∧ v)_ab = u_a v_b - u_b v_a`) and the type
`Derivation ℤ R R` of the frame derivations.  `R` is a commutative ring (complex functions or germs), the frame is the null tetrad in
the order `(l, n, m, mbar) = (0, 1, 2, 3)`, a vector is `Fin 4 → R` (frame components), a 1-form or 2-form is a component array on
the same frame, the frame metric is `g(l,n) = 1, g(m,mbar) = -1` (all other products 0).

The Nijenhuis tensor is DEFINED from its definition `N(U,V) = [JU,JV] - J[JU,V] - J[U,JV] - [U,V]` (this sign convention is fixed here) with
`J l = -i l, J n = i n, J m = -i m, J mbar = i mbar` and the Lie bracket of component vectors in a non-holonomic frame with structure
functions `c : Fin 4 → Fin 4 → Fin 4 → R` (`[e_A, e_B] = sum_C c A B C e_C`).  `i : R` is an element with `i * i = -1` that the frame
derivations kill (`D A i = 0`, the eigenvalues of J are constants): both are hypotheses.  The NP commutator table enters ONLY as the
hypothesis `NPTable` on `c` (eight bracket components in terms of the spin coefficients kappa, sigma, nu, lambda, written `κ σ ν lam`),
never as a proved fact.
-/

universe u

namespace GSWeyl.LT16

open GSWeyl.LT12

section defs

variable {R : Type*} [CommRing R]

/-- frame vector `e_A` as a component vector (A = 0, 1, 2, 3 is l, n, m, mbar) -/
def ev (A : Fin 4) : Fin 4 → R := fun C => if C = A then 1 else 0

/-- eigenvalue of J on `e_C`: `J l = -i l, J n = i n, J m = -i m, J mbar = i mbar` (eigenspaces D- = {l, m}, D+ = {n, mbar}) -/
def jv (i : R) : Fin 4 → R := ![-i, i, -i, i]

/-- the almost-complex structure on component vectors: `(J U)^C = jv C * U^C` -/
def Jm (i : R) (U : Fin 4 → R) : Fin 4 → R := fun C => jv i C * U C

/-- Lie bracket of component vectors in a frame with frame derivations `D` and structure functions `c`:
`[U,V]^C = sum_A (U^A D_A V^C - V^A D_A U^C) + sum_{A,B} U^A V^B c_AB^C` -/
def lieBr (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (U V : Fin 4 → R) : Fin 4 → R :=
  fun C => (∑ A, (U A * D A (V C) - V A * D A (U C))) + ∑ A, ∑ B, U A * V B * c A B C

/-- the Nijenhuis tensor from its definition (sign convention as above): `N(U,V) = [JU,JV] - J[JU,V] - J[U,JV] - [U,V]` -/
def nij (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (U V : Fin 4 → R) : Fin 4 → R :=
  fun C => lieBr D c (Jm i U) (Jm i V) C - jv i C * lieBr D c (Jm i U) V C
    - jv i C * lieBr D c U (Jm i V) C - lieBr D c U V C

/-- the frame values of N: `nijF A B C` is the component `C` of `N(e_A, e_B)` -/
def nijF (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (A B C : Fin 4) : R :=
  nij i D c (ev A) (ev B) C

/-- the NP commutator table as HYPOTHESES on the structure functions: the eight bracket components that carry the eigenspace-crossing
part of `[l,m]` and `[n,mbar]` (and of the reversed brackets), in terms of kappa, sigma, nu, lambda:
`[l,m] = ... - κ n + σ mbar`, `[n,mbar] = ν l - lam m + ...`; `[m,l]`, `[mbar,n]` the negatives.  The same-eigenspace components
(the alpha, beta, gamma, epsilon, rho, mu, tau, pi parts) are NOT assumed. -/
def NPTable (c : Fin 4 → Fin 4 → Fin 4 → R) (κ σ ν lam : R) : Prop :=
  c 0 2 1 = -κ ∧ c 0 2 3 = σ ∧ c 1 3 0 = ν ∧ c 1 3 2 = -lam ∧
  c 2 0 1 = κ ∧ c 2 0 3 = -σ ∧ c 3 1 0 = -ν ∧ c 3 1 2 = lam

/-- a structure-function array that satisfies the table (used only for non-vacuity): the eight table entries, 0 elsewhere -/
def ctab (κ σ ν lam : R) (A B C : Fin 4) : R :=
  if A = 0 ∧ B = 2 ∧ C = 1 then -κ else if A = 0 ∧ B = 2 ∧ C = 3 then σ
  else if A = 1 ∧ B = 3 ∧ C = 0 then ν else if A = 1 ∧ B = 3 ∧ C = 2 then -lam
  else if A = 2 ∧ B = 0 ∧ C = 1 then κ else if A = 2 ∧ B = 0 ∧ C = 3 then -σ
  else if A = 3 ∧ B = 1 ∧ C = 0 then -ν else if A = 3 ∧ B = 1 ∧ C = 2 then lam else 0

/-- the dictionary tensor: `N(l,m) = 4 κ n - 4 σ mbar`, `N(n,mbar) = -4 ν l + 4 lam m`, `N(m,l)`, `N(mbar,n)` the negatives,
every other frame pair 0; `ndict A B C` = component `C` of `N(e_A, e_B)` -/
def ndict (κ σ ν lam : R) (A B C : Fin 4) : R :=
  if A = 0 ∧ B = 2 ∧ C = 1 then 4 * κ else if A = 0 ∧ B = 2 ∧ C = 3 then -4 * σ
  else if A = 1 ∧ B = 3 ∧ C = 0 then -4 * ν else if A = 1 ∧ B = 3 ∧ C = 2 then 4 * lam
  else if A = 2 ∧ B = 0 ∧ C = 1 then -4 * κ else if A = 2 ∧ B = 0 ∧ C = 3 then 4 * σ
  else if A = 3 ∧ B = 1 ∧ C = 0 then 4 * ν else if A = 3 ∧ B = 1 ∧ C = 2 then -4 * lam else 0

/-- the frame metric `g(l,n) = 1, g(m,mbar) = -1` -/
def gm : Fin 4 → Fin 4 → R := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]

/-- the inverse frame metric (typed separately; `metric_inverse` proves `gm * gup = 1`) -/
def gup : Fin 4 → Fin 4 → R := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0]]

/-- lowering an index: `(X♭)_B = sum_A g_BA X^A` -/
def flat (X : Fin 4 → R) : Fin 4 → R := fun B => ∑ A, gm B A * X A

/-- the 2-form `V = l♭ ∧ m♭` -/
def wV : Fin 4 → Fin 4 → R := w11 (flat (ev 0)) (flat (ev 2))

/-- the 2-form `U = n♭ ∧ mbar♭` -/
def wU : Fin 4 → Fin 4 → R := w11 (flat (ev 1)) (flat (ev 3))

/-- `W1 = i (V - U)` -/
def W1 (i : R) : Fin 4 → Fin 4 → R := fun a b => i * (wV a b - wU a b)

/-- `W2 = V + U` -/
def W2 : Fin 4 → Fin 4 → R := fun a b => wV a b + wU a b

/-- `W3 = l♭ ∧ n♭ - m♭ ∧ mbar♭` (so that `J_ab = i W3_ab`) -/
def W3 : Fin 4 → Fin 4 → R := fun a b => w11 (flat (ev 0)) (flat (ev 1)) a b - w11 (flat (ev 2)) (flat (ev 3)) a b

/-- the covector `b` of the Letter in frame components `(b(l), b(n), b(m), b(mbar)) = (lam, -σ, ν, -κ)` (the Letter, Sec. IV) -/
def bcov (κ σ ν lam : R) : Fin 4 → R := ![lam, -σ, ν, -κ]

/-- raising the index of a covector with the inverse metric: `b^d = sum_e g^{de} b_e` -/
def braise (b : Fin 4 → R) (d : Fin 4) : R := ∑ e, gup d e * b e

/-- `N_abc = g(e_a, N(e_b, e_c)) = sum_d g_ad N(e_b,e_c)^d` from the frame values `N b c d` -/
def lowerN (N : Fin 4 → Fin 4 → Fin 4 → R) (a b c : Fin 4) : R := ∑ d, gm a d * N b c d

/-- raising both indices of a 2-form: `W^{bc} = sum_{pq} g^{bp} g^{cq} W_pq` -/
def up2 (W : Fin 4 → Fin 4 → R) (b c : Fin 4) : R := ∑ p, ∑ q, gup b p * gup c q * W p q

/-- `W_e^a = sum_f W_ef g^{fa}` -/
def rise2 (W : Fin 4 → Fin 4 → R) (e a : Fin 4) : R := ∑ f, W e f * gup f a

/-- the contraction `N_abc W^bc` (a covector, index `a`) -/
def contrN (Nl : Fin 4 → Fin 4 → Fin 4 → R) (W : Fin 4 → Fin 4 → R) (a : Fin 4) : R := ∑ b, ∑ c, Nl a b c * up2 W b c

/-- `W_e^a N_abc W^bc` -/
def invterm (Nl : Fin 4 → Fin 4 → Fin 4 → R) (W : Fin 4 → Fin 4 → R) (e : Fin 4) : R :=
  ∑ a, rise2 W e a * contrN Nl W a

/-- `W_ad b^d` -/
def Wdotb (W : Fin 4 → Fin 4 → R) (b : Fin 4 → R) (a : Fin 4) : R := ∑ d, W a d * braise b d

end defs

/-! ## T0: the factor lemma, abstract and as a finite identity -/

/-- The factor lemma, abstract: on a module `M` with an `R`-linear `J`, any binary operation `br` that is homogeneous in each argument
(the bracket's tensorial-in-scalars part), `s * s = -1`: for `X, Y` in the `s`-eigenspace and `br X Y = A + B` with `A` in the
`s`-eigenspace and `B` in the `(-s)`-eigenspace, `N(X,Y) = -4 B` (the "other-eigenspace part"). -/
def factor_abstract_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (J : M →ₗ[R] M) (br : M → M → M) (s : R),
    s * s = -1 →
    (∀ (r : R) (X Y : M), br (r • X) Y = r • br X Y) → (∀ (r : R) (X Y : M), br X (r • Y) = r • br X Y) →
    ∀ (X Y A B : M), J X = s • X → J Y = s • Y → br X Y = A + B → J A = s • A → J B = (-s) • B →
      br (J X) (J Y) - J (br (J X) Y) - J (br X (J Y)) - br X Y = (-4 : R) • B

/-- The factor lemma as a finite identity: for `j` with `s * s = -1` the scalar factor `jA jB - jA jC - jB jC - 1` is `-4` for `jA = jB = s`,
`jC = -s`; `0` for `jA = jB = jC = s`; `0` for `jA = -jB` and any `jC`. -/
def factor_cases_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (s t : R), s * s = -1 →
    (s * s - s * (-s) - s * (-s) - 1 = -4) ∧ (s * s - s * s - s * s - 1 = 0) ∧ (s * (-s) - s * t - (-s) * t - 1 = 0)

/-! ## T1: the Nijenhuis tensor of the frame from the definition -/

/-- N is tensorial in the frame: `N(U,V)^C = sum_{A,B} U^A V^B (jA jB - jA jC - jB jC - 1) c_AB^C` (derivative terms cancel). -/
def nij_tensorial_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R),
    i * i = -1 → (∀ A, D A i = 0) →
    ∀ (U V : Fin 4 → R) (C : Fin 4),
      nij i D c U V C = ∑ A, ∑ B, U A * V B * ((jv i A * jv i B - jv i A * jv i C - jv i B * jv i C - 1) * c A B C)

/-- The factor lemma on frame vectors: `N(e_A, e_B)^C = (jA jB - jA jC - jB jC - 1) c_AB^C`. -/
def nij_frame_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R),
    i * i = -1 → (∀ A, D A i = 0) →
    ∀ A B C, nijF i D c A B C = (jv i A * jv i B - jv i A * jv i C - jv i B * jv i C - 1) * c A B C

/-- mixed pairs vanish for every structure-function array (no table, no diagonal hypothesis). -/
def nij_mixed_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R),
    i * i = -1 → (∀ A, D A i = 0) →
    ∀ A B, ((A = 0 ∨ A = 2) ∧ (B = 1 ∨ B = 3)) ∨ ((A = 1 ∨ A = 3) ∧ (B = 0 ∨ B = 2)) →
      ∀ C, nijF i D c A B C = 0

/-- T1: from the table hypotheses (and `[e_A,e_A] = 0`), all sixteen frame pairs of N are the dictionary tensor. -/
def T1_frame_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (κ σ ν lam : R),
    i * i = -1 → (∀ A, D A i = 0) → (∀ A C, c A A C = 0) → NPTable c κ σ ν lam →
    ∀ A B C, nijF i D c A B C = ndict κ σ ν lam A B C

/-- T1, the named pairs: `N(l,m) = 4 κ n - 4 σ mbar` and `N(n,mbar) = -4 ν l + 4 lam m` (component vectors in the frame). -/
def T1_named_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (κ σ ν lam : R),
    i * i = -1 → (∀ A, D A i = 0) → (∀ A C, c A A C = 0) → NPTable c κ σ ν lam →
    nij i D c (ev 0) (ev 2) = ![0, 4 * κ, 0, -4 * σ] ∧ nij i D c (ev 1) (ev 3) = ![-4 * ν, 0, 4 * lam, 0]

/-- T1, all vectors: N is fixed by the frame values (bilinearity + the table): `N(U,V)^C = sum U^A V^B ndict A B C`. -/
def T1_full_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (κ σ ν lam : R),
    i * i = -1 → (∀ A, D A i = 0) → (∀ A C, c A A C = 0) → NPTable c κ σ ν lam →
    ∀ (U V : Fin 4 → R) (C : Fin 4), nij i D c U V C = ∑ A, ∑ B, U A * V B * ndict κ σ ν lam A B C

/-- T1, componentwise in `b`: `g(N(l,m),l) = 4κ = -4 b(mbar)`, `g(N(l,m),m) = 4σ = -4 b(n)`, `g(N(n,mbar),n) = -4ν = -4 b(m)`,
`g(N(n,mbar),mbar) = -4 lam = -4 b(l)` (diagonal map (4, 4, -4, -4) on (κ, σ, ν, lam); composed with b it is -4 times the identity). -/
def T1_b_components_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (κ σ ν lam : R),
    lowerN (ndict κ σ ν lam) 0 0 2 = 4 * κ ∧ lowerN (ndict κ σ ν lam) 2 0 2 = 4 * σ ∧
    lowerN (ndict κ σ ν lam) 1 1 3 = -4 * ν ∧ lowerN (ndict κ σ ν lam) 3 1 3 = -4 * lam ∧
    lowerN (ndict κ σ ν lam) 0 0 2 = -4 * bcov κ σ ν lam 3 ∧ lowerN (ndict κ σ ν lam) 2 0 2 = -4 * bcov κ σ ν lam 1 ∧
    lowerN (ndict κ σ ν lam) 1 1 3 = -4 * bcov κ σ ν lam 2 ∧ lowerN (ndict κ σ ν lam) 3 1 3 = -4 * bcov κ σ ν lam 0

/-- the table and the diagonal condition are satisfiable in every ring, for every κ σ ν lam (the hypotheses of T1 are not contradictory). -/
def table_satisfiable_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (κ σ ν lam : R), NPTable (ctab κ σ ν lam) κ σ ν lam ∧ ∀ A C, ctab κ σ ν lam A A C = (0 : R)

/-- non-vacuity of T1: over ℂ with the zero derivations, `i = Complex.I` and the structure functions `ctab 1 1 1 1`, the hypotheses
hold and N(l,m) is the nonzero vector `![0, 4, 0, -4]`. -/
def nonvac_statement : Prop :=
  ∃ (D : Fin 4 → Derivation ℤ ℂ ℂ),
    Complex.I * Complex.I = -1 ∧ (∀ A, D A Complex.I = 0) ∧ (∀ A C, ctab (1 : ℂ) 1 1 1 A A C = 0) ∧ NPTable (ctab (1 : ℂ) 1 1 1) 1 1 1 1 ∧
    nij Complex.I D (ctab (1 : ℂ) 1 1 1) (ev 0) (ev 2) = ![0, 4, 0, -4] ∧ nij Complex.I D (ctab (1 : ℂ) 1 1 1) (ev 0) (ev 2) ≠ 0

/-! ## T2, T3: the frame-free identity and its inverse, as polynomial identities in the components -/

/-- `G^{-1}` is `G`: `sum_B g_aB g^{Bc} = delta_ac`. -/
def metric_inverse_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (a c : Fin 4), ∑ B, (gm a B : R) * gup B c = if a = c then 1 else 0

/-- T2: `N_abc = -2 (W1_ad W1_bc - W2_ad W2_bc) b^d`, all 64 components, for the dictionary tensor. -/
def T2_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R), i * i = -1 → ∀ (κ σ ν lam : R) (a b c : Fin 4),
    lowerN (ndict κ σ ν lam) a b c =
      -2 * ∑ d, (W1 i a d * W1 i b c - W2 a d * W2 b c) * braise (bcov κ σ ν lam) d

/-- T2 composed with T1: from the definition of N, the table hypotheses, and the frame-free identity. -/
def T2_chain_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (κ σ ν lam : R),
    i * i = -1 → (∀ A, D A i = 0) → (∀ A C, c A A C = 0) → NPTable c κ σ ν lam →
    ∀ a b d', lowerN (nijF i D c) a b d' =
      -2 * ∑ d, (W1 i a d * W1 i b d' - W2 a d * W2 b d') * braise (bcov κ σ ν lam) d

/-- three contractions of the lowered tensor with 2-forms: `N_abc W1^bc = 8 W1_ad b^d`, `N_abc W2^bc = -8 W2_ad b^d`, `N_abc W3^bc = 0`. -/
def T2_contractions_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R), i * i = -1 → ∀ (κ σ ν lam : R) (a : Fin 4),
    contrN (lowerN (ndict κ σ ν lam)) (W1 i) a = 8 * Wdotb (W1 i) (bcov κ σ ν lam) a ∧
    contrN (lowerN (ndict κ σ ν lam)) W2 a = -8 * Wdotb W2 (bcov κ σ ν lam) a ∧
    contrN (lowerN (ndict κ σ ν lam)) W3 a = 0

/-- T3: the inversion, as a polynomial identity (no division): `16 b_e = W1_e^a N_abc W1^bc - W2_e^a N_abc W2^bc`. -/
def T3_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i : R), i * i = -1 → ∀ (κ σ ν lam : R) (e : Fin 4),
    16 * bcov κ σ ν lam e = invterm (lowerN (ndict κ σ ν lam)) (W1 i) e - invterm (lowerN (ndict κ σ ν lam)) W2 e

/-- T3 with the explicit inverse: if `t * 16 = 1` then `b_e = t (W1_e^a N_abc W1^bc - W2_e^a N_abc W2^bc)`. -/
def T3_inv_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i t : R), i * i = -1 → t * 16 = 1 → ∀ (κ σ ν lam : R) (e : Fin 4),
    bcov κ σ ν lam e = t * (invterm (lowerN (ndict κ σ ν lam)) (W1 i) e - invterm (lowerN (ndict κ σ ν lam)) W2 e)

/-! ## T4: b = 0 iff N = 0 -/

/-- T4, direction b = 0 => N = 0: over any ring, no hypothesis on 2 or 16. -/
def T4_forward_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (κ σ ν lam : R), (∀ e, bcov κ σ ν lam e = 0) →
    ∀ A B C, ndict κ σ ν lam A B C = 0

/-- T4, direction N = 0 => b = 0 with the explicit inverse (`t * 16 = 1`), through T3. -/
def T4_back_inverse_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i t : R), i * i = -1 → t * 16 = 1 → ∀ (κ σ ν lam : R),
    (∀ a b c, lowerN (ndict κ σ ν lam) a b c = 0) → ∀ e, bcov κ σ ν lam e = 0

/-- T4, direction N = 0 => b = 0 over a ring without zero divisors in which 16 is not zero. -/
def T4_back_domain_statement : Prop :=
  ∀ (R : Type u) [CommRing R] [NoZeroDivisors R] (i : R), i * i = -1 → (16 : R) ≠ 0 → ∀ (κ σ ν lam : R),
    (∀ a b c, lowerN (ndict κ σ ν lam) a b c = 0) → ∀ e, bcov κ σ ν lam e = 0

/-- T4 for the Nijenhuis tensor of the definition: under the table, with `t * 16 = 1`, `N_J = 0` (all U, V, C) iff `b = 0`. -/
def T4_iff_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (i t : R) (D : Fin 4 → Derivation ℤ R R) (c : Fin 4 → Fin 4 → Fin 4 → R) (κ σ ν lam : R),
    i * i = -1 → t * 16 = 1 → (∀ A, D A i = 0) → (∀ A C, c A A C = 0) → NPTable c κ σ ν lam →
    ((∀ (U V : Fin 4 → R) (C : Fin 4), nij i D c U V C = 0) ↔ ∀ e, bcov κ σ ν lam e = 0)

/-- T4 componentwise: `N(l,m) = 0 iff κ = σ = 0` and `N(n,mbar) = 0 iff ν = lam = 0`, with `t * 4 = 1`. -/
def T4_halves_statement : Prop :=
  ∀ (R : Type u) [CommRing R] (t : R), t * 4 = 1 → ∀ (κ σ ν lam : R),
    ((∀ C, ndict κ σ ν lam 0 2 C = 0) ↔ (κ = 0 ∧ σ = 0)) ∧ ((∀ C, ndict κ σ ν lam 1 3 C = 0) ↔ (ν = 0 ∧ lam = 0))

end GSWeyl.LT16
