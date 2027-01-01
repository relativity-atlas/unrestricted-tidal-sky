import Mathlib
import GSWeyl.LT12.Statements

/-!
# GSWeyl.LT12: proofs of the statements of `GSWeyl/LT12/Statements.lean` (no statement is retyped)

Written by hand AFTER the statements were frozen
Each theorem `X` has as its type the frozen `Prop` definition `X_statement`.
No identity coefficients are needed: the polynomial identities close by `ring` / `linear_combination` with the commutation
hypotheses as the only certificates.

Dependencies (used for the must-fail predictions): L1_diff uses L1_coord; L3_not_pullback uses L1_diff, L3_dSdS_consistency,
L3_dSdS_nonzero; L3_dmuS_nonzero uses frob_diff, L3_SdS_consistency, L3_SdS_nonzero; L3_no_integrating_factor uses
frob_integrating_factor, L3_SdS_consistency, L3_SdS_nonzero; frob_integrating_factor uses frob_diff; L2_reduction uses L2_pointwise.
-/

universe u

namespace GSWeyl.LT12

/-! ## L1 -/

theorem L1_alt : L1_alt_statement.{u} := by
  intro K V W N _ _ _ _ _ _ _ _ hW Om L
  ext v
  rw [AlternatingMap.compLinearMap_apply, AlternatingMap.zero_apply]
  apply AlternatingMap.map_linearDependent
  intro hli
  have h := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h
  omega

theorem L1_ext : L1_ext_statement.{u} := by
  intro K V W _ _ _ _ _ _ hW L beta hbeta
  have hmem : beta * beta ∈ ⋀[K]^4 (Module.Dual K W) := by
    have h22 : (LinearMap.range (ExteriorAlgebra.ι K : Module.Dual K W →ₗ[K] ExteriorAlgebra K (Module.Dual K W))) ^ 4
        = (LinearMap.range (ExteriorAlgebra.ι K : Module.Dual K W →ₗ[K] ExteriorAlgebra K (Module.Dual K W))) ^ 2
          * (LinearMap.range (ExteriorAlgebra.ι K : Module.Dual K W →ₗ[K] ExteriorAlgebra K (Module.Dual K W))) ^ 2 :=
      Submodule.pow_add (m := 2) (n := 2) _ (by norm_num)
    show beta * beta ∈ (LinearMap.range (ExteriorAlgebra.ι K : Module.Dual K W →ₗ[K] ExteriorAlgebra K (Module.Dual K W))) ^ 4
    rw [h22]
    exact Submodule.mul_mem_mul hbeta hbeta
  have hbot : ⋀[K]^4 (Module.Dual K W) = ⊥ := by
    rw [← Submodule.finrank_eq_zero, exteriorPower.finrank_eq, Subspace.dual_finrank_eq]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hbot, Submodule.mem_bot] at hmem
  rw [← map_mul, hmem, map_zero]

theorem L1_coord : L1_coord_statement.{u} := by
  intro R _ l beta
  simp only [w22, pull2, w11, Fin.sum_univ_three]
  ring

theorem L1_diff : L1_diff_statement.{u} := by
  intro R _ D Phi F G S hS hF hc
  have key : d1 D S = pull2 (fun l a => D a (Phi l)) (fun l k => G k l) := by
    funext a b
    simp only [d1, pull2, w11, hS, Fin.sum_univ_three, map_add, Derivation.leibniz, smul_eq_mul, hF]
    linear_combination F 0 * hc 0 a b + F 1 * hc 1 a b + F 2 * hc 2 a b
  rw [key]
  exact L1_coord R _ _

theorem L1_dim4_sharp : L1_dim4_sharp_statement := by
  refine ⟨fun i a => if i = a then 1 else 0, fun i j => if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0, ?_⟩
  simp [w22, pull2, w11, Fin.sum_univ_four]

/-! ## L2 -/

theorem L2_pointwise : L2_pointwise_statement.{u} := by
  intro R _ H h s B
  refine ⟨?_, ?_⟩
  · simp only [w22, w11]
    ring
  · funext a c e
    simp only [w12, w11]
    ring

theorem L2_reduction : L2_reduction_statement.{u} := by
  intro R _ D H chi b Sh SN hchi hSh hSN
  have hd : d1 D Sh = d1 D b := by
    funext a c
    simp only [d1, hSh, map_add]
    rw [hchi a c]
    ring
  have hdSN : d1 D SN = fun a c => w11 (grad D H) Sh a c + H * d1 D Sh a c := by
    funext a c
    simp only [d1, hSN, w11, grad, Derivation.leibniz, smul_eq_mul]
    ring
  have hg : grad D (H ^ 2) = fun a => 2 * H * grad D H a := by
    funext a
    simp only [grad, pow_two, Derivation.leibniz, smul_eq_mul]
    ring
  have hSN' : SN = fun a => H * Sh a := funext hSN
  refine ⟨hd, ?_, ?_⟩
  · rw [hdSN, hg, hd]
    exact (L2_pointwise R H (grad D H) Sh (d1 D b)).1
  · rw [hdSN, hSN']
    exact (L2_pointwise R H (grad D H) Sh (d1 D Sh)).2

/-! ## Frobenius -/

theorem frob_pointwise : frob_pointwise_statement.{u} := by
  intro R _ mu m s X
  funext a c e
  simp only [w12, w11]
  ring

theorem frob_diff : frob_diff_statement.{u} := by
  intro R _ D mu S
  funext a c e
  simp only [w12, d1, Derivation.leibniz, smul_eq_mul]
  ring

theorem frob_integrating_factor : frob_integrating_factor_statement.{u} := by
  intro R _ D mu f S hmu hf a c e
  have hz : d1 D (fun i => mu * S i) = fun _ _ => 0 := by
    funext i j
    simp only [d1, hmu]
    rw [hf i j]
    ring
  have h := frob_diff R D mu S
  rw [hz] at h
  have h' := congrFun (congrFun (congrFun h a) c) e
  simp only [w12] at h' ⊢
  linear_combination -h'

/-! ## L3 -/

lemma rq_ne_zero (q : ℚ) (hq : q ≠ 0) : rq q ≠ 0 := by
  simp only [rq]; exact_mod_cast hq

lemma iq_ne_zero (q : ℚ) (hq : q ≠ 0) : iq q ≠ 0 := by
  simp only [iq]; exact mul_ne_zero (by exact_mod_cast hq) Complex.I_ne_zero

theorem L3_SdS_nonzero : L3_SdS_nonzero_statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact iq_ne_zero _ (by norm_num)
  · exact iq_ne_zero _ (by norm_num)
  · exact iq_ne_zero _ (by norm_num)
  · exact rq_ne_zero _ (by norm_num)

theorem L3_dSdS_nonzero : L3_dSdS_nonzero_statement := by
  exact iq_ne_zero _ (by norm_num)

theorem L3_SdS_consistency : L3_SdS_consistency_statement := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [w12, BL_S, BL_dS, BL_dSu, BL_SdS_012, BL_SdS_013, BL_SdS_023, BL_SdS_123, rq, iq]
    ring_nf

theorem L3_dSdS_consistency : L3_dSdS_consistency_statement := by
  simp [L3_dSdS_consistency_statement, w22, BL_dS, BL_dSu, BL_dSdS, rq, iq]
  ring_nf

/-- evaluation commutes with the 3-form wedge -/
lemma ev_w12 {R : Type u} [CommRing R] (ev : R →+* ℂ) (s : Fin 4 → R) (X : Fin 4 → Fin 4 → R) (a c e : Fin 4) :
    ev (w12 s X a c e) = w12 (fun i => ev (s i)) (fun i j => ev (X i j)) a c e := by
  simp only [w12, map_add, map_mul]

/-- evaluation commutes with the 4-form wedge -/
lemma ev_w22 {R : Type u} [CommRing R] (ev : R →+* ℂ) (X Y : Fin 4 → Fin 4 → R) :
    ev (w22 X Y) = w22 (fun i j => ev (X i j)) (fun i j => ev (Y i j)) := by
  simp only [w22, map_add, map_sub, map_mul]

theorem L3_dmuS_nonzero : L3_dmuS_nonzero_statement.{u} := by
  intro R _ ev D S hS hdS mu hmu
  by_contra hall
  push Not at hall
  have h := congrArg ev (congrFun (congrFun (congrFun (frob_diff R D mu S) 1) 2) 3)
  rw [ev_w12] at h
  simp only [hall] at h
  rw [map_mul, ev_w12] at h
  have e1 : (fun i => ev (S i)) = BL_S := funext hS
  have e2 : (fun i j => ev (d1 D S i j)) = BL_dS := funext fun i => funext fun j => hdS i j
  rw [e1, e2, L3_SdS_consistency.2.2.2] at h
  simp only [w12, mul_zero, add_zero] at h
  exact mul_ne_zero hmu L3_SdS_nonzero.2.2.2 h.symm

theorem L3_no_integrating_factor : L3_no_integrating_factor_statement.{u} := by
  intro R _ ev D S hS hdS ⟨mu, f, hmu, hf, hc⟩
  have h := congrArg ev (frob_integrating_factor R D mu f S hf hc 1 2 3)
  rw [map_mul, ev_w12, map_zero] at h
  have e1 : (fun i => ev (S i)) = BL_S := funext hS
  have e2 : (fun i j => ev (d1 D S i j)) = BL_dS := funext fun i => funext fun j => hdS i j
  rw [e1, e2, L3_SdS_consistency.2.2.2] at h
  exact mul_ne_zero hmu L3_SdS_nonzero.2.2.2 h

theorem L3_not_pullback : L3_not_pullback_statement.{u} := by
  intro R _ ev D S hdS ⟨Phi, F, G, hS, hF, hc⟩
  have h := congrArg ev (L1_diff R D Phi F G S hS hF hc)
  rw [ev_w22, map_zero] at h
  have e2 : (fun i j => ev (d1 D S i j)) = BL_dS := funext fun i => funext fun j => hdS i j
  rw [e2, L3_dSdS_consistency] at h
  exact L3_dSdS_nonzero h

end GSWeyl.LT12
