import GSWeyl.LT26.Statements

/-!
# LT26: reduction of the tensor defining system to the eigenframe form (proofs)

Main theorem `tensor_system_iff_eigenframe`: over a field of characteristic 0 with an element `i`, `i * i = -1`, for every
frame point (connection `w`, eigenvalues `mu1 mu2`, eigenvalue gradients `dm1 dm2`, covectors `S T`), the 64 component
equations of  nabla_a D*^a_bcd = S_a C*^a_bcd + T_a D*^a_bcd  hold iff the three eigenframe equations
Y_k + mu_k S + d_k T = 0 hold for every covector component.  No rank condition and no non-vanishing hypothesis is used.

Chain of proof:
1. `es1a`: nabla Uh_k = sum_j Gamma_k^j Uh_j (FS (es1a)), `Gam_anti`/`Gam_self`: Gamma is antisymmetric.
2. `tensor_decomp`: component (b,p,q) = sum_j Uh_j(p,q) * Rcoef j b (pure algebra with es1a).
3. `Rcoef_eq`: Rcoef j b = -(1/4) sum_e eta_e Uh_j(b,e) Fk j e (the contraction with the basis: uses the definition of
   lambda_k and i * i = -1; the eigenvalue functions are opaque atoms).
4. `tensorEq_eq`: tensorEq b p q = -(1/4) sum_k Uh_k(p,q) sum_e eta_e Uh_k(b,e) Fk k e.
5. `Fk_eq_Fe`: Fk = the eigenframe equations of `hypE1/2/3` on `slice m e` (the chain-rule eigenvalue functions agree
   with fs1's transcription).
6. `Minv`: Uh_k eta Uh_k eta = 1, so the 48 off-diagonal components are equivalent to the 12 equations; the 16
   components with p = q vanish identically (`tensorEq_diag`).
-/

namespace GSWeyl.LT26

variable {K : Type*} [Field K]

theorem hi2 (m : Model K) : m.i ^ 2 = -1 := by rw [sq]; exact m.hi
theorem hi3 (m : Model K) : m.i ^ 3 = -m.i := by rw [pow_succ, hi2]; ring
theorem hi4 (m : Model K) : m.i ^ 4 = 1 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hi2]; norm_num

section
variable [CharZero K]

set_option maxHeartbeats 8000000 in
/-- FS (es1a): the covariant derivative of the basis stays in the span of the basis -/
theorem es1a (m : Model K) (k : Fin 3) (e a b : Fin 4) :
    nabU m k e a b = ∑ j : Fin 3, Gam m k j e * Uh m.i j a b := by
  have h2 := hi2 m
  have h3 := hi3 m
  have h4 := hi4 m
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
  (simp only [nabU, Gam, om, omu, eta, Uh, Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
   <;> ring_nf <;> simp only [h2, h3, h4] <;> ring_nf)

set_option maxHeartbeats 8000000 in
/-- FS (Gamma_antisymmetric) -/
theorem Gam_anti (m : Model K) (k j : Fin 3) (e : Fin 4) : Gam m k j e = - Gam m j k e := by
  have h2 := hi2 m
  fin_cases k <;> fin_cases j <;>
  (simp only [Gam, nabU, om, omu, eta, Uh, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
   <;> ring_nf <;> simp only [h2] <;> ring_nf)

theorem Gam_self_aux (m : Model K) (k : Fin 3) (e : Fin 4) (h : Gam m k k e = - Gam m k k e) : Gam m k k e = 0 := by
  linear_combination (1 / 2) * h

theorem Gam_self (m : Model K) (k : Fin 3) (e : Fin 4) : Gam m k k e = 0 :=
  Gam_self_aux m k e (Gam_anti m k k e)

set_option maxHeartbeats 8000000 in
/-- the contraction of the tensor equation with the basis, component j (coefficient of Uh_j(p,q)) -/
theorem Rcoef_eq (m : Model K) (j : Fin 3) (b : Fin 4) :
    Rcoef m j b = (-1 / 4) * ∑ e : Fin 4, eta e * Uh m.i j b e * Fk m j e := by
  have h2 := hi2 m
  have h3 := hi3 m
  have h4 := hi4 m
  have g10 := Gam_anti m 1 0
  have g20 := Gam_anti m 2 0
  have g21 := Gam_anti m 2 1
  have s0 := Gam_self m 0
  have s1 := Gam_self m 1
  have s2 := Gam_self m 2
  fin_cases j <;> fin_cases b <;>
  (simp only [Rcoef, Fk, lam, delta, es1a, eta, Uh, Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, g10, g20, g21, s0, s1, s2]
   <;> ring_nf <;> simp only [h2, h3, h4] <;> ring_nf)

set_option maxHeartbeats 8000000 in
theorem tensor_decomp (m : Model K) (b p q : Fin 4) :
    tensorEq m b p q = ∑ j : Fin 3, Uh m.i j p q * Rcoef m j b := by
  simp only [tensorEq, nabD, Cst, Dst, Rcoef, es1a, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

theorem tensorEq_eq (m : Model K) (b p q : Fin 4) :
    tensorEq m b p q = (-1 / 4) * ∑ k : Fin 3, Uh m.i k p q * ∑ e : Fin 4, eta e * Uh m.i k b e * Fk m k e := by
  rw [tensor_decomp]; simp only [Fin.sum_univ_three, Rcoef_eq]; ring

set_option maxHeartbeats 8000000 in
/-- the chain-rule eigenvalue functions of the tensor model agree with fs1's transcription in the eigenframe equations -/
theorem Fk_eq_Fe (m : Model K) (k : Fin 3) (e : Fin 4) : Fk m k e = Fe k (slice m e) := by
  fin_cases k <;>
  (simp only [Fk, Fe, slice, Y1, Y2, Y3, dd1, dd2, dd3, dsum, d1, d2, d3, Iv, ssum, mu3, dval, ddval, dI, Ival, mu, dmu,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
   <;> ring)

omit [CharZero K] in
theorem hypE1_iff (c : Sym K) : hypE1 c ↔ Fe 0 c = 0 := Iff.rfl
omit [CharZero K] in
theorem hypE2_iff (c : Sym K) : hypE2 c ↔ Fe 1 c = 0 := Iff.rfl
omit [CharZero K] in
theorem hypE3_iff (c : Sym K) : hypE3 c ↔ Fe 2 c = 0 := Iff.rfl

omit [CharZero K] in
theorem Uh_diag (i : K) (k : Fin 3) (p : Fin 4) : Uh i k p p = 0 := by
  fin_cases k <;> fin_cases p <;> simp [Uh]

/-- the 16 components with p = q are identically satisfied -/
theorem tensorEq_diag (m : Model K) (b p : Fin 4) : tensorEq m b p p = 0 := by
  rw [tensorEq_eq]; simp [Uh_diag]

set_option maxHeartbeats 8000000 in
/-- (Uh_k eta)^2 = 1 on covectors -/
theorem Minv (m : Model K) (j : Fin 3) (F : Fin 4 → K) (e : Fin 4) :
    F e = ∑ b : Fin 4, eta b * Uh m.i j e b * ∑ e' : Fin 4, eta e' * Uh m.i j b e' * F e' := by
  have h2 := hi2 m
  fin_cases j <;> fin_cases e <;>
  (simp only [eta, Uh, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
   <;> ring_nf <;> simp only [h2] <;> ring_nf)

set_option maxHeartbeats 8000000 in
theorem V_zero (m : Model K) (hT : TensorSystem m) (j : Fin 3) (b : Fin 4) :
    ∑ e : Fin 4, eta e * Uh m.i j b e * Fk m j e = 0 := by
  fin_cases j
  · have h := tensorEq_eq m b 0 1
    rw [hT b 0 1] at h
    simp only [Fin.sum_univ_three, Uh, Fin.isValue, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢
    linear_combination (-4) * h
  · have h := tensorEq_eq m b 0 2
    rw [hT b 0 2] at h
    simp only [Fin.sum_univ_three, Uh, Fin.isValue, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢
    linear_combination (-4) * h
  · have h := tensorEq_eq m b 0 3
    rw [hT b 0 3] at h
    simp only [Fin.sum_univ_three, Uh, Fin.isValue, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢
    linear_combination (-4) * h

/-- MAIN THEOREM: the 64-component tensor defining system is equivalent, on the eigenframe, to the three eigenframe
equations (for every covector component); the 16 components with p = q are identically satisfied (`tensorEq_diag`). -/
theorem tensor_system_iff_eigenframe (m : Model K) : TensorSystem m ↔ EigenframeSystem m := by
  constructor
  · intro hT e
    have hF : ∀ (j : Fin 3), Fk m j e = 0 := by
      intro j
      rw [Minv m j (fun e' => Fk m j e') e]
      simp only [V_zero m hT j, mul_zero, Finset.sum_const_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hypE1_iff, ← Fk_eq_Fe]; exact hF 0
    · rw [hypE2_iff, ← Fk_eq_Fe]; exact hF 1
    · rw [hypE3_iff, ← Fk_eq_Fe]; exact hF 2
  · intro hE b p q
    have hF : ∀ (j : Fin 3) (e : Fin 4), Fk m j e = 0 := by
      intro j e
      obtain ⟨h1, h2, h3⟩ := hE e
      rw [Fk_eq_Fe]
      fin_cases j
      · exact h1
      · exact h2
      · exact h3
    rw [tensorEq_eq]
    simp only [hF, mul_zero, Finset.sum_const_zero]

/-! ### Checks of the model: the basis, C* and D* as diagonal operators -/

set_option maxHeartbeats 8000000 in
/-- the basis is orthogonal: <Uh_j, Uh_k> = sum_cd eta_c eta_d Uh_j(cd) Uh_k(cd) = -4 delta_jk -/
theorem Uh_orth (m : Model K) (j k : Fin 3) :
    ∑ c : Fin 4, ∑ d : Fin 4, eta c * eta d * Uh m.i j c d * Uh m.i k c d = if j = k then -4 else 0 := by
  have h2 := hi2 m
  fin_cases j <;> fin_cases k <;>
  (simp [eta, Uh, Fin.sum_univ_four] <;> ring_nf <;> simp [h2] <;> ring_nf)

set_option maxHeartbeats 8000000 in
/-- C* is the diagonal operator with eigenvalues mu_j on the basis: C*_ab^cd Uh_j,cd = mu_j Uh_j,ab -/
theorem Cst_eigen (m : Model K) (j : Fin 3) (a b : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4, Cst m a b c d * eta c * eta d * Uh m.i j c d = mu m j * Uh m.i j a b := by
  have h2 := hi2 m
  fin_cases j <;>
  (simp only [Cst, eta, Uh, Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mu]
   <;> ring_nf <;> simp only [h2] <;> ring_nf)

set_option maxHeartbeats 8000000 in
/-- D* is the diagonal operator with eigenvalues dval j on the basis -/
theorem Dst_eigen (m : Model K) (j : Fin 3) (a b : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4, Dst m a b c d * eta c * eta d * Uh m.i j c d = dval m j * Uh m.i j a b := by
  have h2 := hi2 m
  fin_cases j <;>
  (simp only [Dst, eta, Uh, Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
   <;> ring_nf <;> simp only [h2] <;> ring_nf)

/-- the D* eigenvalues are trace-free: 16 I - (3/2) mu_k^2 summed over k is 0 (I = sum mu^2 / 32) -/
theorem Dst_trace (m : Model K) : ∑ k : Fin 3, dval m k = 0 := by
  simp only [dval, Ival, Fin.sum_univ_three]
  ring

/-- Levi-Civita symbol eps_0123 = 1 in the vanishing/Vandermonde form (valid on 0..3) -/
def eps4 (a b c d : Fin 4) : K :=
  (((b : ℕ) : K) - ((a : ℕ) : K)) * (((c : ℕ) : K) - ((a : ℕ) : K)) * (((d : ℕ) : K) - ((a : ℕ) : K)) *
    (((c : ℕ) : K) - ((b : ℕ) : K)) * (((d : ℕ) : K) - ((b : ℕ) : K)) * (((d : ℕ) : K) - ((c : ℕ) : K)) / 12

set_option maxHeartbeats 8000000 in
/-- self-duality of the basis: *_FS Uh = i Uh with *_FS X_ab = -(1/2) eps_abef eta_e eta_f X_ef (eta_FS = -eps, g_FS = -eta) -/
theorem Uh_selfdual (m : Model K) (k : Fin 3) (a b : Fin 4) :
    (1 / 2) * ∑ e : Fin 4, ∑ f : Fin 4, (-(eps4 a b e f)) * eta e * eta f * Uh m.i k e f = m.i * Uh m.i k a b := by
  have h2 := hi2 m
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
  (simp [eps4, eta, Uh, Fin.sum_univ_four] <;> norm_num <;> ring_nf <;> simp [h2])

end

end GSWeyl.LT26
