import GSWeyl.LT12.Statements
import GSWeyl.LT12.Proofs
import GSWeyl.LT13.Statements
import GSWeyl.LT13.Proofs
import GSWeyl.LT13.StatementsD1M
import GSWeyl.LT13.ProofsD1M
import GSWeyl.LT14.Statements
import GSWeyl.LT14.Proofs
import GSWeyl.LT15.Statements
import GSWeyl.LT15.Proofs
import GSWeyl.LT16.Statements
import GSWeyl.LT16.Proofs
import GSWeyl.LT22.All
import GSWeyl.LT24.All
import GSWeyl.LT25.All
import GSWeyl.LT26.All
import GSWeyl.LT27.All
import GSWeyl.LT28.All

/-!
# check_axioms.lean

Prints the axioms of every theorem of the package (207 theorems: 17 in `GSWeyl.LT12`, 16 in `GSWeyl.LT13`, 2 in the `GSWeyl.LT13` addendum, 14 in `GSWeyl.LT14`, 14 in `GSWeyl.LT15`, 22 in `GSWeyl.LT16`, 3 in `GSWeyl.LT22`, 74 in `GSWeyl.LT24`, 4 in `GSWeyl.LT25`, 24 in `GSWeyl.LT26`, 5 in `GSWeyl.LT27`, 12 in `GSWeyl.LT28`).
Run it after `lake build` with `sh check_axioms.sh` (which also checks the output), or by hand with `lake env lean check_axioms.lean`.
Every line must read `depends on axioms: [...]` with a list drawn from `propext`, `Classical.choice`, `Quot.sound`; the axiom `sorryAx` (an unproved goal) or any other name means the theorem is not proved from the standard axioms.
-/

#print axioms GSWeyl.LT12.L1_alt
#print axioms GSWeyl.LT12.L1_ext
#print axioms GSWeyl.LT12.L1_coord
#print axioms GSWeyl.LT12.L1_diff
#print axioms GSWeyl.LT12.L1_dim4_sharp
#print axioms GSWeyl.LT12.L2_reduction
#print axioms GSWeyl.LT12.L2_pointwise
#print axioms GSWeyl.LT12.frob_pointwise
#print axioms GSWeyl.LT12.frob_diff
#print axioms GSWeyl.LT12.frob_integrating_factor
#print axioms GSWeyl.LT12.L3_SdS_nonzero
#print axioms GSWeyl.LT12.L3_dSdS_nonzero
#print axioms GSWeyl.LT12.L3_SdS_consistency
#print axioms GSWeyl.LT12.L3_dSdS_consistency
#print axioms GSWeyl.LT12.L3_dmuS_nonzero
#print axioms GSWeyl.LT12.L3_no_integrating_factor
#print axioms GSWeyl.LT12.L3_not_pullback
#print axioms GSWeyl.LT13.V1_sq
#print axioms GSWeyl.LT13.V1_real
#print axioms GSWeyl.LT13.V1_ker
#print axioms GSWeyl.LT13.V1_pf
#print axioms GSWeyl.LT13.V1_chain
#print axioms GSWeyl.LT13.V2_stepi
#print axioms GSWeyl.LT13.V2_chain
#print axioms GSWeyl.LT13.V2_lemmaV
#print axioms GSWeyl.LT13.V2_exclusion
#print axioms GSWeyl.LT13.V3a
#print axioms GSWeyl.LT13.V3b
#print axioms GSWeyl.LT13.V3c_nonvac
#print axioms GSWeyl.LT13.D1_open
#print axioms GSWeyl.LT13.D1_nonvac
#print axioms GSWeyl.LT13.D2
#print axioms GSWeyl.LT13.D3
#print axioms GSWeyl.LT13.D1_mfd
#print axioms GSWeyl.LT13.D1_mfd_nonvac
#print axioms GSWeyl.LT14.T1_tensor
#print axioms GSWeyl.LT14.T1_coeff
#print axioms GSWeyl.LT14.T1_lin
#print axioms GSWeyl.LT14.T2_abs
#print axioms GSWeyl.LT14.T2_grad
#print axioms GSWeyl.LT14.T2_kill
#print axioms GSWeyl.LT14.T2_indep
#print axioms GSWeyl.LT14.T2_conc
#print axioms GSWeyl.LT14.T2_nonvac
#print axioms GSWeyl.LT14.T3_span
#print axioms GSWeyl.LT14.T3_pull
#print axioms GSWeyl.LT14.T3_real
#print axioms GSWeyl.LT14.T3_end
#print axioms GSWeyl.LT14.T3_nonvac
#print axioms GSWeyl.LT15.w11_self
#print axioms GSWeyl.LT15.leibniz
#print axioms GSWeyl.LT15.wedge_sq
#print axioms GSWeyl.LT15.wedge_sq_grad
#print axioms GSWeyl.LT15.mid_identity
#print axioms GSWeyl.LT15.sq_lemma_nounit
#print axioms GSWeyl.LT15.sq_lemma
#print axioms GSWeyl.LT15.corollary
#print axioms GSWeyl.LT15.cor_nounit_false
#print axioms GSWeyl.LT15.nonvac
#print axioms GSWeyl.LT15.odd_sq_abstract
#print axioms GSWeyl.LT15.ext_wedge_sq
#print axioms GSWeyl.LT15.abstract_sq
#print axioms GSWeyl.LT15.abstract_cor
#print axioms GSWeyl.LT16.factor_abstract
#print axioms GSWeyl.LT16.factor_cases
#print axioms GSWeyl.LT16.nij_tensorial
#print axioms GSWeyl.LT16.nij_frame
#print axioms GSWeyl.LT16.nij_mixed
#print axioms GSWeyl.LT16.T1_frame
#print axioms GSWeyl.LT16.T1_named
#print axioms GSWeyl.LT16.T1_full
#print axioms GSWeyl.LT16.T1_b_components
#print axioms GSWeyl.LT16.table_satisfiable
#print axioms GSWeyl.LT16.nonvac
#print axioms GSWeyl.LT16.metric_inverse
#print axioms GSWeyl.LT16.T2
#print axioms GSWeyl.LT16.T2_chain
#print axioms GSWeyl.LT16.T2_contractions
#print axioms GSWeyl.LT16.T3
#print axioms GSWeyl.LT16.T3_inv
#print axioms GSWeyl.LT16.T4_forward
#print axioms GSWeyl.LT16.T4_back_inverse
#print axioms GSWeyl.LT16.T4_back_domain
#print axioms GSWeyl.LT16.T4_iff
#print axioms GSWeyl.LT16.T4_halves
#print axioms GSWeyl.LT22.H2_branch1
#print axioms GSWeyl.LT22.H2_branch2
#print axioms GSWeyl.LT22.H2_branch3
#print axioms GSWeyl.LT24.s_inv
#print axioms GSWeyl.LT24.wl_antisymm
#print axioms GSWeyl.LT24.gFS_mul_gFSi
#print axioms GSWeyl.LT24.eta_mul_etaI
#print axioms GSWeyl.LT24.gFS_eq_neg_eta
#print axioms GSWeyl.LT24.U_build1
#print axioms GSWeyl.LT24.U_build2
#print axioms GSWeyl.LT24.U_build3
#print axioms GSWeyl.LT24.H2_branch1
#print axioms GSWeyl.LT24.H2_branch2
#print axioms GSWeyl.LT24.H2_branch3
#print axioms GSWeyl.LT24.cmp_U1_01
#print axioms GSWeyl.LT24.cmp_U1_23
#print axioms GSWeyl.LT24.cmp_dU1_0
#print axioms GSWeyl.LT24.cmp_dU1_1
#print axioms GSWeyl.LT24.cmp_dU1_2
#print axioms GSWeyl.LT24.cmp_dU1_3
#print axioms GSWeyl.LT24.cmp_lamFS1_0
#print axioms GSWeyl.LT24.cmp_lamFS1_1
#print axioms GSWeyl.LT24.cmp_lamFS1_2
#print axioms GSWeyl.LT24.cmp_lamFS1_3
#print axioms GSWeyl.LT24.cmp_kap1
#print axioms GSWeyl.LT24.cmp_sig1
#print axioms GSWeyl.LT24.cmp_nu1
#print axioms GSWeyl.LT24.cmp_lamNP1
#print axioms GSWeyl.LT24.cmp_bC1_0
#print axioms GSWeyl.LT24.cmp_bC1_1
#print axioms GSWeyl.LT24.cmp_bC1_2
#print axioms GSWeyl.LT24.cmp_bC1_3
#print axioms GSWeyl.LT24.cmp_U2_02
#print axioms GSWeyl.LT24.cmp_U2_13
#print axioms GSWeyl.LT24.cmp_dU2_0
#print axioms GSWeyl.LT24.cmp_dU2_1
#print axioms GSWeyl.LT24.cmp_dU2_2
#print axioms GSWeyl.LT24.cmp_dU2_3
#print axioms GSWeyl.LT24.cmp_lamFS2_0
#print axioms GSWeyl.LT24.cmp_lamFS2_1
#print axioms GSWeyl.LT24.cmp_lamFS2_2
#print axioms GSWeyl.LT24.cmp_lamFS2_3
#print axioms GSWeyl.LT24.cmp_kap2
#print axioms GSWeyl.LT24.cmp_sig2
#print axioms GSWeyl.LT24.cmp_nu2
#print axioms GSWeyl.LT24.cmp_lamNP2
#print axioms GSWeyl.LT24.cmp_bC2_0
#print axioms GSWeyl.LT24.cmp_bC2_1
#print axioms GSWeyl.LT24.cmp_bC2_2
#print axioms GSWeyl.LT24.cmp_bC2_3
#print axioms GSWeyl.LT24.cmp_U3_03
#print axioms GSWeyl.LT24.cmp_U3_12
#print axioms GSWeyl.LT24.cmp_dU3_0
#print axioms GSWeyl.LT24.cmp_dU3_1
#print axioms GSWeyl.LT24.cmp_dU3_2
#print axioms GSWeyl.LT24.cmp_dU3_3
#print axioms GSWeyl.LT24.cmp_lamFS3_0
#print axioms GSWeyl.LT24.cmp_lamFS3_1
#print axioms GSWeyl.LT24.cmp_lamFS3_2
#print axioms GSWeyl.LT24.cmp_lamFS3_3
#print axioms GSWeyl.LT24.cmp_kap3
#print axioms GSWeyl.LT24.cmp_sig3
#print axioms GSWeyl.LT24.cmp_nu3
#print axioms GSWeyl.LT24.cmp_lamNP3
#print axioms GSWeyl.LT24.cmp_bC3_0
#print axioms GSWeyl.LT24.cmp_bC3_1
#print axioms GSWeyl.LT24.cmp_bC3_2
#print axioms GSWeyl.LT24.cmp_bC3_3
#print axioms GSWeyl.LT24.compare_H2_1
#print axioms GSWeyl.LT24.LT22_of_LT24_1
#print axioms GSWeyl.LT24.LT24_of_LT22_1
#print axioms GSWeyl.LT24.compare_H2_2
#print axioms GSWeyl.LT24.LT22_of_LT24_2
#print axioms GSWeyl.LT24.LT24_of_LT22_2
#print axioms GSWeyl.LT24.compare_H2_3
#print axioms GSWeyl.LT24.LT22_of_LT24_3
#print axioms GSWeyl.LT24.LT24_of_LT22_3
#print axioms GSWeyl.LT25.dictionary_all
#print axioms GSWeyl.LT25.dictionary_branch1
#print axioms GSWeyl.LT25.dictionary_branch2
#print axioms GSWeyl.LT25.dictionary_branch3
#print axioms GSWeyl.LT26.hi2
#print axioms GSWeyl.LT26.hi3
#print axioms GSWeyl.LT26.hi4
#print axioms GSWeyl.LT26.es1a
#print axioms GSWeyl.LT26.Gam_anti
#print axioms GSWeyl.LT26.Gam_self_aux
#print axioms GSWeyl.LT26.Gam_self
#print axioms GSWeyl.LT26.Rcoef_eq
#print axioms GSWeyl.LT26.tensor_decomp
#print axioms GSWeyl.LT26.tensorEq_eq
#print axioms GSWeyl.LT26.Fk_eq_Fe
#print axioms GSWeyl.LT26.hypE1_iff
#print axioms GSWeyl.LT26.hypE2_iff
#print axioms GSWeyl.LT26.hypE3_iff
#print axioms GSWeyl.LT26.Uh_diag
#print axioms GSWeyl.LT26.tensorEq_diag
#print axioms GSWeyl.LT26.Minv
#print axioms GSWeyl.LT26.V_zero
#print axioms GSWeyl.LT26.tensor_system_iff_eigenframe
#print axioms GSWeyl.LT26.Uh_orth
#print axioms GSWeyl.LT26.Cst_eigen
#print axioms GSWeyl.LT26.Dst_eigen
#print axioms GSWeyl.LT26.Dst_trace
#print axioms GSWeyl.LT26.Uh_selfdual
#print axioms GSWeyl.LT27.ident_toLT25
#print axioms GSWeyl.LT27.transfer_hypE1
#print axioms GSWeyl.LT27.transfer_hypE2
#print axioms GSWeyl.LT27.transfer_hypE3
#print axioms GSWeyl.LT27.tensor_system_implies_dictionary
#print axioms GSWeyl.LT28.Y1_eq_YY
#print axioms GSWeyl.LT28.Y2_eq_YY
#print axioms GSWeyl.LT28.Y3_eq_YY
#print axioms GSWeyl.LT28.elim_ST
#print axioms GSWeyl.LT28.renormalisation_law
#print axioms GSWeyl.LT28.renormalisation_law_converse
#print axioms GSWeyl.LT28.renormalisation_law_iff
#print axioms GSWeyl.LT28.T_relation
#print axioms GSWeyl.LT28.renormalisation_S_form
#print axioms GSWeyl.LT28.hypC_of_LT25
#print axioms GSWeyl.LT28.degenerate_member
#print axioms GSWeyl.LT28.nonvacuous
