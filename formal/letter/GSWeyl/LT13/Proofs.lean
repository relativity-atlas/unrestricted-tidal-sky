import Mathlib
import GSWeyl.LT13.Statements

/-!
# GSWeyl.LT13: proofs of the statements of `GSWeyl/LT13/Statements.lean` (no statement is retyped)

Written by hand after the statements were fixed.
Each theorem `X` has as its type the `Prop` definition `X_statement`.  Dependencies:
V1_chain uses V1_real, V1_ker, V1_pf (and lam2_antisym); V2_lemmaV uses V2_stepi, V2_chain, V1_chain; V2_exclusion uses V2_lemmaV;
D3 uses D1_core (the universe-polymorphic content of D1_open).  V3a/V3b/V3c_nonvac compute with `MvPolynomial.pderiv` on explicit polynomials.
-/

universe u

namespace GSWeyl.LT13

/-! ## V1 -/

theorem V1_sq : V1_sq_statement.{u} := by
  intro W _ _ V hV θ hθ
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hmem : θ * θ ∈ ⋀[ℂ]^4 V := by
    have h22 : (LinearMap.range (ExteriorAlgebra.ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V)) ^ 4
        = (LinearMap.range (ExteriorAlgebra.ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V)) ^ 2
          * (LinearMap.range (ExteriorAlgebra.ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V)) ^ 2 :=
      Submodule.pow_add (m := 2) (n := 2) _ (by norm_num)
    show θ * θ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V)) ^ 4
    rw [h22]
    exact Submodule.mul_mem_mul hθ hθ
  have hbot : ⋀[ℂ]^4 V = ⊥ := by
    rw [← Submodule.finrank_eq_zero, exteriorPower.finrank_eq, hV]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hbot, Submodule.mem_bot] at hmem
  rw [← map_mul, hmem, map_zero]

/-- the evaluation functional `α ↦ ∑ α_i w_i` on `V`, as a function of `w` -/
noncomputable def pairL (V : Submodule ℂ (Fin 4 → ℂ)) : (Fin 4 → ℂ) →ₗ[ℂ] Module.Dual ℂ V where
  toFun w :=
    { toFun := fun α => dotv α.1 w
      map_add' := fun a b => by simp [dotv, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [dotv, Finset.mul_sum, mul_assoc] }
  map_add' a b := by
    ext α
    simp [dotv, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext α
    simp [dotv, Finset.mul_sum, mul_left_comm]

theorem V1_real : V1_real_statement := by
  intro V hV hc
  have hlt : Module.finrank ℂ (Module.Dual ℂ V) < Module.finrank ℂ (Fin 4 → ℂ) := by
    rw [Subspace.dual_finrank_eq, hV]; simp
  have hne : LinearMap.ker (pairL V) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨w, hwk, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hw : ∀ α ∈ V, dotv α w = 0 := by
    intro α hα
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hwk) ⟨α, hα⟩
    exact h
  have hw' : ∀ α ∈ V, dotv α (conjv w) = 0 := by
    intro α hα
    have h := hw (conjv α) (hc α hα)
    have : dotv α (conjv w) = starRingEnd ℂ (dotv (conjv α) w) := by
      simp [dotv, conjv, map_sum]
    rw [this, h, map_zero]
  by_cases h1 : (fun i => (w i).re) = 0
  · have h2 : (fun i => (w i).im) ≠ 0 := by
      intro h2
      apply hw0
      funext i
      apply Complex.ext
      · simpa using congrFun h1 i
      · simpa using congrFun h2 i
    refine ⟨fun i => (w i).im, h2, ?_⟩
    intro α hα
    have e : ∀ i, α i * rv (fun i => (w i).im) i = (α i * w i - α i * conjv w i) / (2 * Complex.I) := by
      intro i
      simp only [rv, conjv]
      rw [Complex.im_eq_sub_conj]
      ring
    simp only [dotv] at hw hw' ⊢
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_div, Finset.sum_sub_distrib]
    have := hw α hα
    have := hw' α hα
    simp only [dotv, conjv] at *
    simp_all
  · refine ⟨fun i => (w i).re, h1, ?_⟩
    intro α hα
    have e : ∀ i, α i * rv (fun i => (w i).re) i = (α i * w i + α i * conjv w i) / 2 := by
      intro i
      simp only [rv, conjv]
      rw [Complex.re_eq_add_conj]
      ring
    simp only [dotv] at hw hw' ⊢
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_div, Finset.sum_add_distrib]
    have := hw α hα
    have := hw' α hα
    simp only [dotv, conjv] at *
    simp_all

theorem V1_ker : V1_ker_statement := by
  intro V x hx θ hθ
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hθ
  · rintro θ ⟨α, hα, β, hβ, rfl⟩
    funext j
    have h1 := hx α hα
    have h2 := hx β hβ
    have key : ∑ i, x i * w11 α β i j = dotv α x * β j - dotv β x * α j := by
      simp only [dotv, w11, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [contr]
    rw [key, h1, h2]; simp
  · funext j; simp [contr]
  · intro a b _ _ ha hb
    funext j
    have ha' := congrFun ha j
    have hb' := congrFun hb j
    simp only [contr, Pi.zero_apply] at ha' hb' ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha', hb', add_zero]
  · intro c a _ ha
    funext j
    have ha' := congrFun ha j
    simp only [contr, Pi.zero_apply] at ha' ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha', mul_zero]

theorem V1_pf : V1_pf_statement := by
  intro θ x hθ hx hc
  have h00 : θ 0 0 = 0 := by linear_combination (1/2 : ℂ) * hθ 0 0
  have h11 : θ 1 1 = 0 := by linear_combination (1/2 : ℂ) * hθ 1 1
  have h22 : θ 2 2 = 0 := by linear_combination (1/2 : ℂ) * hθ 2 2
  have h33 : θ 3 3 = 0 := by linear_combination (1/2 : ℂ) * hθ 3 3
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  have e3 := congrFun hc 3
  simp only [contr, Fin.sum_univ_four, Pi.zero_apply] at e0 e1 e2 e3
  rw [hθ 1 0, hθ 2 0, hθ 3 0, h00] at e0
  rw [hθ 2 1, hθ 3 1, h11] at e1
  rw [hθ 3 2, h22] at e2
  rw [h33] at e3
  have hP0 : (θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2) * x 0 = 0 := by
    linear_combination (θ 2 3) * e1 + (-(θ 1 3)) * e2 + (θ 1 2) * e3
  have hP1 : (θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2) * x 1 = 0 := by
    linear_combination (-(θ 2 3)) * e0 + (θ 0 3) * e2 + (-(θ 0 2)) * e3
  have hP2 : (θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2) * x 2 = 0 := by
    linear_combination (θ 1 3) * e0 + (-(θ 0 3)) * e1 + (θ 0 1) * e3
  have hP3 : (θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2) * x 3 = 0 := by
    linear_combination (-(θ 1 2)) * e0 + (θ 0 2) * e1 + (-(θ 0 1)) * e2
  have hP : ∀ l, (θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2) * x l = 0 := by
    intro l
    fin_cases l
    exacts [hP0, hP1, hP2, hP3]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hx
  have hPf : θ 0 1 * θ 2 3 - θ 0 2 * θ 1 3 + θ 0 3 * θ 1 2 = 0 := by
    rcases mul_eq_zero.mp (hP l) with h | h
    · exact h
    · exact absurd h hl
  simp only [w22]
  linear_combination 2 * hPf

lemma lam2_antisym (V : Submodule ℂ (Fin 4 → ℂ)) (θ : Fin 4 → Fin 4 → ℂ) (hθ : θ ∈ lam2 V) :
    ∀ i j, θ i j = - θ j i := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hθ
  · rintro θ ⟨α, hα, β, hβ, rfl⟩ i j
    simp only [w11]; ring
  · intro i j; simp
  · intro a b _ _ ha hb i j
    simp only [Pi.add_apply]; rw [ha i j, hb i j]; ring
  · intro c a _ ha i j
    simp only [Pi.smul_apply, smul_eq_mul]; rw [ha i j]; ring

theorem V1_chain : V1_chain_statement := by
  intro V hV hc
  obtain ⟨x, hx0, hxV⟩ := V1_real V hV hc
  refine ⟨x, hx0, hxV, fun θ hθ => ?_⟩
  have hk := V1_ker V (rv x) hxV θ hθ
  have hrv : rv x ≠ 0 := by
    intro h
    apply hx0
    funext i
    have := congrFun h i
    simpa [rv] using this
  exact ⟨hk, V1_pf θ (rv x) (lam2_antisym V θ hθ) hrv hk⟩

/-! ## V2 -/

theorem V2_stepi : V2_stepi_statement := by
  intro s dI dJ dpsi f hs hdim
  by_cases hf : f 2 = 0
  · exfalso
    have hs' : s = f 0 • dI + f 1 • dJ := by rw [hs, hf]; simp
    have hI : dI ∈ Submodule.span ℂ (Set.range ![dI, dJ]) := Submodule.subset_span ⟨0, by simp⟩
    have hJ : dJ ∈ Submodule.span ℂ (Set.range ![dI, dJ]) := Submodule.subset_span ⟨1, by simp⟩
    have hle : Submodule.span ℂ (Set.range ![s, dI, dJ]) ≤ Submodule.span ℂ (Set.range ![dI, dJ]) := by
      apply Submodule.span_le.mpr
      rintro v ⟨i, rfl⟩
      fin_cases i
      · show s ∈ _
        rw [hs']
        exact add_mem (Submodule.smul_mem _ _ hI) (Submodule.smul_mem _ _ hJ)
      · exact hI
      · exact hJ
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range ![dI, dJ])) ≤ 2 := by
      have := finrank_range_le_card (R := ℂ) ![dI, dJ]
      rw [Fintype.card_fin] at this
      exact this
    omega
  · refine ⟨hf, ?_⟩
    have hI : dI ∈ Submodule.span ℂ (Set.range ![s, dI, dJ]) := Submodule.subset_span ⟨1, by simp⟩
    have hJ : dJ ∈ Submodule.span ℂ (Set.range ![s, dI, dJ]) := Submodule.subset_span ⟨2, by simp⟩
    have hS : s ∈ Submodule.span ℂ (Set.range ![s, dI, dJ]) := Submodule.subset_span ⟨0, by simp⟩
    have hd : dpsi = (f 2)⁻¹ • (s - f 0 • dI - f 1 • dJ) := by
      rw [hs, show f 0 • dI + f 1 • dJ + f 2 • dpsi - f 0 • dI - f 1 • dJ = f 2 • dpsi by abel,
        smul_smul, inv_mul_cancel₀ hf, one_smul]
    rw [hd]
    exact Submodule.smul_mem _ _
      (sub_mem (sub_mem hS (Submodule.smul_mem _ _ hI)) (Submodule.smul_mem _ _ hJ))

theorem V2_chain : V2_chain_statement.{u} := by
  intro R _ D ev c Phi F A B S V hVO hΦ hV
  obtain ⟨hcD, hev, hS, hF, hcomm⟩ := hVO
  have hdF : ∀ k, (fun a => ev (D a (F k))) ∈ V := by
    intro k
    have : (fun a => ev (D a (F k))) =
        ∑ j, (A k j • (fun a => ev (D a (Phi j))) + B k j • conjv (fun a => ev (D a (Phi j)))) := by
      funext a
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, conjv]
      rw [hF k a]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcD, hev]
    rw [this]
    exact Submodule.sum_mem _ (fun j _ =>
      add_mem (Submodule.smul_mem _ _ (hΦ j)) (Submodule.smul_mem _ _ (hV _ (hΦ j))))
  have heq : (fun a b => ev (d1 D S a b)) =
      ∑ k, w11 (fun a => ev (D a (F k))) (fun a => ev (D a (Phi k))) := by
    funext a b
    simp only [Finset.sum_apply, d1, w11, hS, map_sum, Derivation.leibniz, smul_eq_mul, map_add,
      map_mul, map_sub]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hcomm k a b]
    ring
  rw [heq]
  exact Submodule.sum_mem _ (fun k _ => Submodule.subset_span ⟨_, hdF k, _, hΦ k, rfl⟩)

theorem V2_lemmaV : V2_lemmaV_statement.{u} := by
  intro R _ D ev c Phi F A B S hVO hdim hcs
  have hVO' := hVO
  obtain ⟨hcD, hev, hS, hF, hcomm⟩ := hVO'
  have hs : (fun a => ev (S a)) = ev (F 0) • (fun a => ev (D a (Phi 0))) + ev (F 1) • (fun a => ev (D a (Phi 1)))
      + ev (F 2) • (fun a => ev (D a (Phi 2))) := by
    funext a
    simp [hS a, Fin.sum_univ_three]
  have h3 := V2_stepi (fun a => ev (S a)) (fun a => ev (D a (Phi 0))) (fun a => ev (D a (Phi 1)))
    (fun a => ev (D a (Phi 2))) (fun k => ev (F k)) hs hdim
  have hΦ : ∀ j, (fun a => ev (D a (Phi j))) ∈ VP D ev S (Phi 0) (Phi 1) := by
    intro j
    fin_cases j
    · exact Submodule.subset_span ⟨1, by simp⟩
    · exact Submodule.subset_span ⟨2, by simp⟩
    · exact h3.2
  have hmem := V2_chain R D ev c Phi F A B S _ hVO hΦ hcs
  obtain ⟨x, _, _, hx⟩ := V1_chain _ hdim hcs
  exact (hx _ hmem).2

theorem V2_exclusion : V2_exclusion_statement.{u} := by
  intro R _ D ev c S I J h1 h2 h3 ⟨psi, F, A, B, hVO⟩
  exact h3 (V2_lemmaV R D ev c ![I, J, psi] F A B S hVO h1 h2)

/-! ## D -/

lemma D1_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (hU : IsOpen U) (hconn : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (x₀ : E) (hx₀ : x₀ ∈ U) (hfx₀ : f x₀ ≠ 0) :
    IsOpen {x | x ∈ U ∧ f x ≠ 0} ∧ U ⊆ closure {x | x ∈ U ∧ f x ≠ 0} := by
  have hcont : ContinuousOn f U := hf.continuousOn
  refine ⟨hcont.isOpen_inter_preimage hU isOpen_compl_singleton, ?_⟩
  intro x hxU
  by_contra hx
  rw [mem_closure_iff_nhds] at hx
  push Not at hx
  obtain ⟨N, hN, hNe⟩ := hx
  have hev : f =ᶠ[nhds x] 0 := by
    filter_upwards [Filter.inter_mem hN (hU.mem_nhds hxU)] with y hy
    by_contra hne
    have hm : y ∈ N ∩ {x | x ∈ U ∧ f x ≠ 0} := ⟨hy.1, hy.2, hne⟩
    rw [hNe] at hm
    exact hm
  exact hfx₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hxU hev hx₀)

theorem D1_open : D1_open_statement.{u} := by
  intro E _ _ F _ _ U f hU hconn hf x₀ hx₀ hfx₀
  exact D1_core U f hU hconn hf x₀ hx₀ hfx₀

theorem D1_nonvac : D1_nonvac_statement :=
  ⟨id, analyticOnNhd_id, by norm_num, rfl⟩

theorem D2 : D2_statement.{u} := by
  intro X Y _ _ g hg hs s hd
  exact hs.denseRange.dense_image hg hd

theorem D3 : D3_statement.{u} := by
  intro E _ _ Y _ U f₁ f₂ Ψ T W hU hc ha1 ha2 ⟨x1, hx1, h1⟩ ⟨x2, hx2, h2⟩ hΨ hT hW ⟨t, htW, htT⟩
  obtain ⟨hO1, hD1⟩ := D1_core U f₁ hU hc ha1 x1 hx1 h1
  obtain ⟨hO2, hD2⟩ := D1_core U f₂ hU hc ha2 x2 hx2 h2
  rw [← hT] at htT
  obtain ⟨u, huU, rfl⟩ := htT
  have hV : IsOpen (U ∩ Ψ ⁻¹' W) := hΨ.isOpen_inter_preimage hU hW
  have huV : u ∈ U ∩ Ψ ⁻¹' W := ⟨huU, htW⟩
  obtain ⟨y1, hy1V, hy1N⟩ := mem_closure_iff.mp (hD1 huU) _ hV huV
  have hV1 : IsOpen ((U ∩ Ψ ⁻¹' W) ∩ {x | x ∈ U ∧ f₁ x ≠ 0}) := hV.inter hO1
  obtain ⟨z, hz, hz2⟩ := mem_closure_iff.mp (hD2 hy1V.1) _ hV1 ⟨hy1V, hy1N⟩
  exact ⟨z, hz.1.1, hz.2.2, hz2.2, hz.1.2⟩


/-! ## V3 -/

lemma DX_apply (a : Fin 4) (f : RX) : DX a f = MvPolynomial.pderiv a f := rfl

lemma d1_DX (S : Fin 4 → RX) (a b : Fin 4) :
    d1 DX S a b = MvPolynomial.pderiv a (S b) - MvPolynomial.pderiv b (S a) := rfl

lemma evX_conj {p : Fin 4 → ℂ} (hp : ∀ i, starRingEnd ℂ (p i) = p i) (f : RX) :
    evX p (cX f) = starRingEnd ℂ (evX p f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evX, cX]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    simp only [evX, cX] at hf ⊢
    simp [hf, hp]

lemma cX_DX (a : Fin 4) (f : RX) : DX a (cX f) = cX (DX a f) := by
  simp [DX_apply, cX, MvPolynomial.pderiv_map]

lemma real_span_conj_stable (v : Fin 3 → Fin 4 → ℂ) (hv : ∀ i a, starRingEnd ℂ (v i a) = v i a) :
    ∀ α ∈ Submodule.span ℂ (Set.range v), conjv α ∈ Submodule.span ℂ (Set.range v) := by
  intro α hα
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hα
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => starRingEnd ℂ (c i), ?_⟩
  funext a
  simp only [conjv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  exact Finset.sum_congr rfl (fun i _ => by rw [hv i a])

/-! ### ex1 (without P2) -/

lemma ex1_chain_raw : ∀ (k : Fin 3) (a : Fin 4), (evX ex1_pt) (MvPolynomial.pderiv a (ex1_F k)) =
    ∑ j, (ex1_A k j * (evX ex1_pt) (MvPolynomial.pderiv a (ex1_Phi j)) +
      ex1_B k j * (evX ex1_pt) (MvPolynomial.pderiv a (cX (ex1_Phi j)))) := by
  intro k a
  fin_cases k <;> fin_cases a <;>
    simp [evX, cX, ex1_F, ex1_Phi, ex1_A, ex1_B, ex1_pt, Fin.sum_univ_three,
      MvPolynomial.pderiv_X, Pi.single_apply, Complex.I_mul_I] <;> norm_num <;> (try (ring_nf; simp [Complex.I_sq]))

lemma ex1_comm_raw : ∀ (k : Fin 3) (a b : Fin 4), MvPolynomial.pderiv a (MvPolynomial.pderiv b (ex1_Phi k)) =
    MvPolynomial.pderiv b (MvPolynomial.pderiv a (ex1_Phi k)) := by
  intro k a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [ex1_Phi, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex1_valueOnly : ValueOnly DX (evX ex1_pt) cX ex1_Phi ex1_F ex1_A ex1_B ex1_S :=
  ⟨fun f a => cX_DX a f, evX_conj (by intro i; fin_cases i <;> simp [ex1_pt]), fun a => rfl,
    fun k a => ex1_chain_raw k a, fun k a b => ex1_comm_raw k a b⟩

lemma ex1_s0 : (fun a => evX ex1_pt (ex1_S a)) = ![0, 0, 1, 1] := by
  funext a
  fin_cases a <;> simp [evX, ex1_S, ex1_F, ex1_Phi, ex1_pt, DX_apply, Fin.sum_univ_three, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex1_dI0 : (fun a => evX ex1_pt (DX a (ex1_Phi 0))) = ![Complex.I, 1, 0, 0] := by
  funext a
  fin_cases a <;> simp [evX, ex1_Phi, DX_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex1_dJ0 : (fun a => evX ex1_pt (DX a (ex1_Phi 1))) = ![0, 0, 1, 0] := by
  funext a
  fin_cases a <;> simp [evX, ex1_Phi, DX_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex1_VP : VP DX (evX ex1_pt) ex1_S (ex1_Phi 0) (ex1_Phi 1) =
    Submodule.span ℂ (Set.range ![(![0, 0, 1, 1] : Fin 4 → ℂ), ![Complex.I, 1, 0, 0], ![0, 0, 1, 0]]) := by
  show Submodule.span ℂ (Set.range ![fun a => evX ex1_pt (ex1_S a), fun a => evX ex1_pt (DX a (ex1_Phi 0)),
    fun a => evX ex1_pt (DX a (ex1_Phi 1))]) = _
  rw [ex1_s0, ex1_dI0, ex1_dJ0]

theorem V3a : V3a_statement := by
  refine ⟨ex1_valueOnly, ?_, ?_, ?_, by norm_num [ex1_w22]⟩
  · rw [ex1_VP]
    have hli : LinearIndependent ℂ ![(![0, 0, 1, 1] : Fin 4 → ℂ), ![Complex.I, 1, 0, 0], ![0, 0, 1, 0]] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      have h2 := congrFun hg 2
      have h3 := congrFun hg 3
      simp [Fin.sum_univ_three] at h0 h1 h2 h3
      intro i
      fin_cases i
      · simpa using h3
      · simpa using h1
      · simp
        linear_combination h2 - h3
    rw [finrank_span_eq_card hli]; simp
  · rw [ex1_VP]
    intro h
    have hmem : (![Complex.I, 1, 0, 0] : Fin 4 → ℂ) ∈
        Submodule.span ℂ (Set.range ![(![0, 0, 1, 1] : Fin 4 → ℂ), ![Complex.I, 1, 0, 0], ![0, 0, 1, 0]]) :=
      Submodule.subset_span ⟨1, by simp⟩
    have h' := h _ hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [conjv, Fin.sum_univ_three] at h0 h1
    have : -Complex.I = Complex.I := by
      have e : c 1 = 1 := by simpa using h1
      rw [e] at h0
      simpa using h0.symm
    exact Complex.I_ne_zero (by linear_combination (-1/2 : ℂ) * this)
  · simp [w22, d1_DX, evX, ex1_S, ex1_F, ex1_Phi, ex1_pt, ex1_w22, DX_apply, Fin.sum_univ_three,
      MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num


/-! ### ex2 (without P1) -/

lemma ex2_chain_raw : ∀ (k : Fin 3) (a : Fin 4), (evX ex2_pt) (MvPolynomial.pderiv a (ex2_F k)) =
    ∑ j, (ex2_A k j * (evX ex2_pt) (MvPolynomial.pderiv a (ex2_Phi j)) +
      ex2_B k j * (evX ex2_pt) (MvPolynomial.pderiv a (cX (ex2_Phi j)))) := by
  intro k a
  fin_cases k <;> fin_cases a <;>
    simp [evX, cX, ex2_F, ex2_Phi, ex2_A, ex2_B, ex2_pt, Fin.sum_univ_three,
      MvPolynomial.pderiv_X, Pi.single_apply, Complex.I_mul_I] <;> norm_num <;> (try (ring_nf; simp [Complex.I_sq]))

lemma ex2_comm_raw : ∀ (k : Fin 3) (a b : Fin 4), MvPolynomial.pderiv a (MvPolynomial.pderiv b (ex2_Phi k)) =
    MvPolynomial.pderiv b (MvPolynomial.pderiv a (ex2_Phi k)) := by
  intro k a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [ex2_Phi, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex2_valueOnly : ValueOnly DX (evX ex2_pt) cX ex2_Phi ex2_F ex2_A ex2_B ex2_S :=
  ⟨fun f a => cX_DX a f, evX_conj (by intro i; fin_cases i <;> simp [ex2_pt]), fun a => rfl,
    fun k a => ex2_chain_raw k a, fun k a b => ex2_comm_raw k a b⟩

lemma ex2_s0 : (fun a => evX ex2_pt (ex2_S a)) = ![0, 0, 0, 0] := by
  funext a
  fin_cases a <;> simp [evX, ex2_S, ex2_F, ex2_Phi, ex2_pt, DX_apply, Fin.sum_univ_three, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex2_dI0 : (fun a => evX ex2_pt (DX a (ex2_Phi 0))) = ![1, 0, 0, 0] := by
  funext a
  fin_cases a <;> simp [evX, ex2_Phi, DX_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex2_dJ0 : (fun a => evX ex2_pt (DX a (ex2_Phi 1))) = ![0, 1, 0, 0] := by
  funext a
  fin_cases a <;> simp [evX, ex2_Phi, DX_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex2_dpsi0 : (fun a => evX ex2_pt (DX a (ex2_Phi 2))) = ![0, 0, 1, Complex.I] := by
  funext a
  fin_cases a <;> simp [evX, ex2_Phi, DX_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex2_VP : VP DX (evX ex2_pt) ex2_S (ex2_Phi 0) (ex2_Phi 1) =
    Submodule.span ℂ (Set.range ![(![0, 0, 0, 0] : Fin 4 → ℂ), ![1, 0, 0, 0], ![0, 1, 0, 0]]) := by
  show Submodule.span ℂ (Set.range ![fun a => evX ex2_pt (ex2_S a), fun a => evX ex2_pt (DX a (ex2_Phi 0)),
    fun a => evX ex2_pt (DX a (ex2_Phi 1))]) = _
  rw [ex2_s0, ex2_dI0, ex2_dJ0]

theorem V3b : V3b_statement := by
  refine ⟨ex2_valueOnly, ?_, ?_, ?_, ?_, by norm_num [ex2_w22]⟩
  · rw [ex2_VP]
    exact real_span_conj_stable _ (by intro i a; fin_cases i <;> fin_cases a <;> simp)
  · rw [ex2_VP]
    intro hdim
    have h : Fintype.card (Fin 3) =
        (Set.range ![(![0, 0, 0, 0] : Fin 4 → ℂ), ![1, 0, 0, 0], ![0, 1, 0, 0]]).finrank ℂ := by
      rw [Fintype.card_fin]; exact hdim.symm
    have hli := linearIndependent_iff_card_eq_finrank_span.mpr h
    apply hli.ne_zero 0
    funext a
    fin_cases a <;> simp
  · rw [ex2_VP, ex2_dpsi0]
    intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    have h2 := congrFun hc 2
    simp [Fin.sum_univ_three] at h2
  · simp [w22, d1_DX, evX, ex2_S, ex2_F, ex2_Phi, ex2_pt, ex2_w22, DX_apply, Fin.sum_univ_three,
      MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num

/-! ### ex3 (non-vacuity of the value-only lemma) -/

lemma ex3_chain_raw : ∀ (k : Fin 3) (a : Fin 4), (evX ex3_pt) (MvPolynomial.pderiv a (ex3_F k)) =
    ∑ j, (ex3_A k j * (evX ex3_pt) (MvPolynomial.pderiv a (ex3_Phi j)) +
      ex3_B k j * (evX ex3_pt) (MvPolynomial.pderiv a (cX (ex3_Phi j)))) := by
  intro k a
  fin_cases k <;> fin_cases a <;>
    simp [evX, cX, ex3_F, ex3_Phi, ex3_A, ex3_B, ex3_pt, Fin.sum_univ_three,
      MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex3_comm_raw : ∀ (k : Fin 3) (a b : Fin 4), MvPolynomial.pderiv a (MvPolynomial.pderiv b (ex3_Phi k)) =
    MvPolynomial.pderiv b (MvPolynomial.pderiv a (ex3_Phi k)) := by
  intro k a b
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [ex3_Phi, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex3_valueOnly : ValueOnly DX (evX ex3_pt) cX ex3_Phi ex3_F ex3_A ex3_B ex3_S :=
  ⟨fun f a => cX_DX a f, evX_conj (by intro i; fin_cases i <;> simp [ex3_pt]), fun a => rfl,
    fun k a => ex3_chain_raw k a, fun k a b => ex3_comm_raw k a b⟩

lemma ex3_s0 : (fun a => evX ex3_pt (ex3_S a)) = ![0, 0, 0, 1] := by
  funext a
  fin_cases a <;> simp [evX, ex3_S, ex3_F, ex3_Phi, ex3_pt, DX_apply, Fin.sum_univ_three, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex3_dI0 : (fun a => evX ex3_pt (DX a (ex3_Phi 0))) = ![0, 1, 0, 0] := by
  funext a
  fin_cases a <;> simp [evX, ex3_Phi, DX_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex3_dJ0 : (fun a => evX ex3_pt (DX a (ex3_Phi 1))) = ![0, 0, 1, 0] := by
  funext a
  fin_cases a <;> simp [evX, ex3_Phi, DX_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma ex3_VP : VP DX (evX ex3_pt) ex3_S (ex3_Phi 0) (ex3_Phi 1) =
    Submodule.span ℂ (Set.range ![(![0, 0, 0, 1] : Fin 4 → ℂ), ![0, 1, 0, 0], ![0, 0, 1, 0]]) := by
  show Submodule.span ℂ (Set.range ![fun a => evX ex3_pt (ex3_S a), fun a => evX ex3_pt (DX a (ex3_Phi 0)),
    fun a => evX ex3_pt (DX a (ex3_Phi 1))]) = _
  rw [ex3_s0, ex3_dI0, ex3_dJ0]

theorem V3c_nonvac : V3c_nonvac_statement := by
  refine ⟨ex3_valueOnly, ?_, ?_, ⟨1, 2, ?_⟩⟩
  · rw [ex3_VP]
    have hli : LinearIndependent ℂ ![(![0, 0, 0, 1] : Fin 4 → ℂ), ![0, 1, 0, 0], ![0, 0, 1, 0]] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 := congrFun hg 1
      have h2 := congrFun hg 2
      have h3 := congrFun hg 3
      simp [Fin.sum_univ_three] at h1 h2 h3
      intro i
      fin_cases i
      · simpa using h3
      · simpa using h1
      · simpa using h2
    rw [finrank_span_eq_card hli]; simp
  · rw [ex3_VP]
    exact real_span_conj_stable _ (by intro i a; fin_cases i <;> fin_cases a <;> simp)
  · simp [d1_DX, evX, ex3_S, ex3_F, ex3_Phi, DX_apply, Fin.sum_univ_three,
      MvPolynomial.pderiv_X, Pi.single_apply]

end GSWeyl.LT13
