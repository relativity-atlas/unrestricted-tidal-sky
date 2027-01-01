import Mathlib

/-!
# GSWeyl.LT13 addendum: D1 on a connected real-analytic manifold - statement, no proof here

The main statement set (`Statements.lean`) states the density core of Theorem 1(i) (the analytic dichotomy) for functions that are
real-analytic on an open connected subset of a real normed space (`D1_open_statement`) and does not state the manifold version.
This addendum states the manifold version.  It was written after the main statement set and the main proofs were complete and
before any proof of it existed; it is a separate file so that the main statement set stays unchanged.

Reading.  A real-analytic manifold is a charted space over a real normed space `E` with the self model (no boundary) whose charts are
`C^ω` related (`IsManifold (modelWithCornersSelf ℝ E) ω M`); a real-analytic function is `ContMDiff (modelWithCornersSelf ℝ E)
(modelWithCornersSelf ℝ F) ω f` with values in a real normed space `F` (a section of a trivialised vector bundle; components or all of `F`).
-/

universe u

namespace GSWeyl.LT13

open scoped ContDiff Manifold

/-- D1 (manifold version of the identity-theorem core of Theorem 1(i)): a real-analytic map `f : M → F` on a connected real-analytic manifold `M` (boundaryless, modelled on
a real normed space `E`) that is nonzero at one point has an open dense nonzero set. -/
def D1_mfd_statement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ω M] [ConnectedSpace M]
    (f : M → F), ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ω f →
    ∀ x₀ : M, f x₀ ≠ 0 → IsOpen {x | f x ≠ 0} ∧ Dense {x | f x ≠ 0}

/-- non-vacuity of D1 (manifold version): `M = E = ℝ` (the self chart), `f = id`: real-analytic, `f 1 ≠ 0`, `f 0 = 0`. -/
def D1_mfd_nonvac_statement : Prop :=
  ∃ f : ℝ → ℝ, ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ω f ∧ f 1 ≠ 0 ∧ f 0 = 0

end GSWeyl.LT13
