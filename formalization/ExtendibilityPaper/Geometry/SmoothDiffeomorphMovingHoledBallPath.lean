import ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallFixedSource
import ExtendibilityPaper.Geometry.TameClampedAmbientFamily

/-! # Actual continuous tame paths for confined motions of a smooth hole

The positive radius and the continuous tame family are derived from the
original regular hole and the actual ambient motion. All parameter values
use the same original source and boundary manifolds.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable (H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
variable (g : Ambient d → ℝ)
variable (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2))
variable (hg : ContDiff ℝ ∞ g) {w L : ℝ} {c : Ambient d} (hL : 0<L)
variable (hhole : {z | g z≤w} ⊆ ball c L)
variable (hreg : ∀ z, g z=w → 0<‖fderiv ℝ g z‖)
variable (hfix : ∀ t∈Icc (0:ℝ) 1, ∀ z, z∉ball c L → H t z=z)

include hH hfix in
/-- A continuous family of genuinely tame points on the one original
source, with an explicitly identified physical map at every real time. -/
theorem exists_continuous_fixedSource_family :
    let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
    ∃ R : ℝ, 0<R ∧ R≤L ∧
      ∃ p : ℝ → Point (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary R,
        Continuous p ∧ ∀ u x, (p u).f.map x=H (Real.smoothTransition u) x.val := by
  let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  let f₀ := SmoothHoledBall.immersedRegion hg hL hhole reg₀
  obtain ⟨R,hR,hRL,htame⟩ := exists_uniform_fixedSource_tame_radius
    H g hg hL hhole hreg hfix hH isCompact_Icc
  have ht : ∀ t∈Icc (0:ℝ) 1, (f₀.postcompose (H t)).IsTame R := htame
  refine ⟨R,hR,hRL,TameClampedAmbientFamily.point f₀ H ht,
    TameClampedAmbientFamily.continuous_point f₀ H hH ht,?_⟩
  exact fun _ _ => rfl

include hH hfix in
/-- Both endpoint immersions are connected by an actual continuous path
in the genuine tame parameter space at one derived positive radius. -/
theorem exists_fixedSource_tame_path :
    let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
    letI := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
    letI := SmoothHoledBall.source_isManifold hg hL hhole reg₀
    letI := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
    ∃ R : ℝ, 0<R ∧
      ∃ p₀ p₁ : Point (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary R,
        (∀ x, p₀.f.map x=H 0 x.val) ∧
        (∀ x, p₁.f.map x=H 1 x.val) ∧ Nonempty (Path p₀ p₁) := by
  let reg₀ := fun z : {z : Ambient d | g z=w} => hreg z.val z.property
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let := SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let := SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  let f₀ := SmoothHoledBall.immersedRegion hg hL hhole reg₀
  obtain ⟨R,hR,_,htame⟩ := exists_uniform_fixedSource_tame_radius
    H g hg hL hhole hreg hfix hH isCompact_Icc
  have ht : ∀ t∈Icc (0:ℝ) 1, (f₀.postcompose (H t)).IsTame R := htame
  refine ⟨R,hR,TameClampedAmbientFamily.point f₀ H ht 0,
    TameClampedAmbientFamily.point f₀ H ht 1,?_,?_,
    ⟨TameClampedAmbientFamily.path f₀ H hH ht⟩⟩
  · intro x
    rw [TameClampedAmbientFamily.point_zero_f]
    rfl
  · intro x
    rw [TameClampedAmbientFamily.point_one_f]
    rfl

end ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_continuous_fixedSource_family,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBall.exists_fixedSource_tame_path] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
