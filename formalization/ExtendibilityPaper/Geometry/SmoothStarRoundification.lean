import ExtendibilityPaper.Geometry.SmoothStarRadialDiffeomorph
import ExtendibilityPaper.Geometry.CompactDiffeomorphicBallShrink

/-! # Exact supported roundification from radial transversality

The scalar function determines an actual ambient diffeomorphism with a
linear core. Conjugated radial shrinking then gives a smooth isotopy to
an exactly round ball. No parametrization or isotopy is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothStarRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
  (hcompact : IsCompact {x | f x≤0}) (hzero : f 0<0)
  (hrad : ∀ x, f x=0 → 0<fderiv ℝ f x x)

include hf hcompact hzero hrad in
/-- The support radius is chosen before the desired terminal size. Both
the closed hole and its literal open interior have exact round images. -/
theorem exists_arbitrarily_small_round_isotopy :
    ∃ B : ℝ, 0<B ∧ ∀ ε : ℝ, 0<ε →
      ∃ r : ℝ, 0<r ∧ r<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧
        H 1 '' {x | f x≤0}=closedBall (0:E) r ∧
        H 1 '' {x | f x<0}=ball (0:E) r ∧
        (∀ u x, x∉ball (0:E) B → H u x=x) := by
  have hcore : ∀ x∈closedBall (0:E) (1/2),
      diffeomorph hf hcompact hzero hrad x=0+coreRadius hf hcompact hzero hrad • x := by
    intro x hx
    simpa only [zero_add] using diffeomorph_linear_core hf hcompact hzero hrad
      (show ‖x‖≤1/2 by simpa using hx)
  obtain ⟨B,hB,_,h⟩ := CompactDiffeomorphicBallShrink.exists_arbitrarily_small_round_isotopy
    (diffeomorph hf hcompact hzero hrad) (coreRadius_pos hf hcompact hzero hrad)
    hcore (by norm_num : (0:ℝ)<1/2)
  refine ⟨B,hB,?_⟩
  intro ε hε
  simpa only [image_closedBall hf hcompact hzero hrad,image_ball hf hcompact hzero hrad]
    using h ε hε

end ExtendibilityPaper.Geometry.SmoothStarRadial

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothStarRadial.exists_arbitrarily_small_round_isotopy
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
