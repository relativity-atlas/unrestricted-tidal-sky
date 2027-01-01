import Mathlib
import GSWeyl.LT13.StatementsD1M

/-!
# GSWeyl.LT13 addendum: proof of `D1_mfd_statement` (the manifold version of the identity-theorem core of Theorem 1(i)) and its non-vacuity

Written after `StatementsD1M.lean` was fixed.  Proof: the set `Z` of points
near which `f` vanishes identically is open (by definition), closed (in a chart ball the pulled-back function is real-analytic, `ContDiffAt.analyticAt`,
and the identity theorem `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` spreads the vanishing from a point of `Z` in the ball to the
whole ball) and not everything (it misses `x₀`); `M` is connected, so `Z = ∅`; an open set on which `f` vanished would lie in `Z`.
-/

universe u

namespace GSWeyl.LT13

open scoped ContDiff Manifold

theorem D1_mfd : D1_mfd_statement.{u} := by
  intro E _ _ F _ _ M _ _ _ _ f hf x₀ hx₀
  have hopen : IsOpen {x | f x ≠ 0} := isOpen_compl_singleton.preimage hf.continuous
  refine ⟨hopen, ?_⟩
  set I : ModelWithCorners ℝ E E := modelWithCornersSelf ℝ E with hI
  -- Z = the points near which f vanishes identically
  let Z : Set M := {x | f =ᶠ[nhds x] 0}
  have hZopen : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hZclosed : IsClosed Z := by
    refine isClosed_of_closure_subset ?_
    intro x hx
    have hsrc : IsOpen (extChartAt I x).source := isOpen_extChartAt_source x
    have htgt : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
    have hy0 : extChartAt I x x ∈ (extChartAt I x).target :=
      (extChartAt I x).map_source (mem_extChartAt_source x)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp htgt _ hy0
    -- f in the chart is real-analytic on the target
    have hcd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ω (f ∘ (extChartAt I x).symm) (extChartAt I x).target :=
      hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
    have hcd' : ContDiffOn ℝ ω (f ∘ (extChartAt I x).symm) (extChartAt I x).target :=
      contMDiffOn_iff_contDiffOn.mp hcd
    have han : AnalyticOnNhd ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x).target := fun y hy =>
      ((hcd'.contDiffAt (htgt.mem_nhds hy))).analyticAt
    have hanb : AnalyticOnNhd ℝ (f ∘ (extChartAt I x).symm) (Metric.ball (extChartAt I x x) r) := han.mono hball
    -- a neighbourhood N of x mapped into the ball
    have hNopen : IsOpen ((extChartAt I x).source ∩ (extChartAt I x) ⁻¹' (Metric.ball (extChartAt I x x) r)) :=
      (continuousOn_extChartAt x).isOpen_inter_preimage hsrc Metric.isOpen_ball
    have hxN : x ∈ (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' (Metric.ball (extChartAt I x x) r) :=
      ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
    obtain ⟨z, hzN, hzZ⟩ := mem_closure_iff_nhds.mp hx _ (hNopen.mem_nhds hxN)
    -- f vanishes near the chart image of z
    have hzt : extChartAt I x z ∈ (extChartAt I x).target := (extChartAt I x).map_source hzN.1
    have hcont : ContinuousAt (extChartAt I x).symm (extChartAt I x z) :=
      (continuousOn_extChartAt_symm x).continuousAt (htgt.mem_nhds hzt)
    have hback : (extChartAt I x).symm (extChartAt I x z) = z := (extChartAt I x).left_inv hzN.1
    have hten : Filter.Tendsto (extChartAt I x).symm (nhds (extChartAt I x z)) (nhds z) := by
      have := hcont.tendsto
      rwa [hback] at this
    have hev : (f ∘ (extChartAt I x).symm) =ᶠ[nhds (extChartAt I x z)] 0 := hten.eventually hzZ
    have h0 : Set.EqOn (f ∘ (extChartAt I x).symm) 0 (Metric.ball (extChartAt I x x) r) :=
      hanb.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ r).isPreconnected hzN.2 hev
    -- hence f vanishes near x
    show f =ᶠ[nhds x] 0
    filter_upwards [hNopen.mem_nhds hxN] with w hw
    have hl : (extChartAt I x).symm (extChartAt I x w) = w := (extChartAt I x).left_inv hw.1
    have := h0 hw.2
    simpa only [Function.comp_apply, hl, Pi.zero_apply] using this
  have hZne : Z ≠ Set.univ := fun h => hx₀ (by
    have hx0 : x₀ ∈ Z := by rw [h]; trivial
    exact hx0.self_of_nhds)
  have hZempty : Z = ∅ := (isClopen_iff.mp ⟨hZclosed, hZopen⟩).resolve_right hZne
  rw [dense_iff_inter_open]
  intro U hU ⟨z, hzU⟩
  by_contra hne
  have hzZ : z ∈ Z := by
    filter_upwards [hU.mem_nhds hzU] with y hy
    by_contra hy0
    exact hne ⟨y, hy, hy0⟩
  rw [hZempty] at hzZ
  exact hzZ

theorem D1_mfd_nonvac : D1_mfd_nonvac_statement :=
  ⟨id, contMDiff_id, by norm_num, rfl⟩

end GSWeyl.LT13
