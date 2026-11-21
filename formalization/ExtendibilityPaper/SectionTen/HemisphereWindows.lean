import ExtendibilityPaper.Quantum.MicroRecipeAmbient
import ExtendibilityPaper.Geometry.HalfLipschitzPairBoundedness
import ExtendibilityPaper.Geometry.HalfLipschitzPairThickness

/-! Geometric assumptions of 10.16 on two thicknesses of the same
standard hemisphere pair. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.MicroRecipe

variable {n : ℕ} {R : ℝ} (f : HalfLipschitzPair n R)

theorem discarded_isBounded (a : ℝ) : Bornology.IsBounded (f.configuration a).discardedSide := by
  rw [HalfLipschitzPair.configuration, Configuration.fromRegions_discardedSide]
  exact f.isCompact_upperSheet.isBounded.thickening

/-- Two successive open thickenings of the upper sheet fit into the
discarded side of the target whenever `2a ≤ r₀`. -/
theorem hemisphere_discarded_collar {a r₀ : ℝ} (h : 2*a ≤ r₀) :
    Metric.thickening a (f.configuration a).discardedSide ⊆ (f.configuration r₀).discardedSide := by
  simp only [HalfLipschitzPair.configuration, Configuration.fromRegions_discardedSide]
  exact (Metric.thickening_thickening_subset a a f.upperSheet).trans
    (Metric.thickening_mono (by linarith) _)

/-- The literal thin pair is stronger, its discarded collar lies in
the target discarded side, and a sufficiently large outer neighborhood
contains the full original support. -/
theorem hemisphere_window_geometry (S : AmbientSpinSystem (Ambient (n+1)))
    {a r₀ : ℝ} (ha : 0 < a) (h : 2*a ≤ r₀) :
    let p := (f.configuration a).ambientConfiguration S (f.configuration_isBounded a)
    let q := (f.configuration r₀).ambientConfiguration S (f.configuration_isBounded r₀)
    let T := (f.configuration a).discardedSide
    p.Stronger q ∧ S.regionSites (Metric.thickening a T) (discarded_isBounded f a).thickening ⊆ q.D ∪ q.E ∧
      ∃ z > 0, ∀ t ≥ z, q.support ⊆ S.regionSites (Metric.thickening t T) (discarded_isBounded f a).thickening := by
  intro p q T
  refine ⟨(f.configuration_stronger (show a ≤ r₀ by linarith)).ambientConfiguration S _ _, ?_, ?_⟩
  · intro i hi
    exact ((f.configuration r₀).mem_ambientConfiguration_discardedSide S _ i).mpr
      (hemisphere_discarded_collar f h ((S.mem_regionSites _ _ i).mp hi))
  · have ht : f.upper 0 ∈ T := by
      change f.upper 0 ∈ (f.configuration a).discardedSide
      rw [HalfLipschitzPair.configuration, Configuration.fromRegions_discardedSide]
      apply Metric.self_subset_thickening ha
      exact ⟨0, Metric.mem_closedBall_self (by norm_num), rfl⟩
    obtain ⟨z,hz,hB⟩ := (f.configuration_isBounded r₀).subset_ball_lt 0 (f.upper 0)
    refine ⟨z,hz,fun t hzt => (f.configuration r₀).ambientConfiguration_support_subset S _ _ ?_⟩
    intro y hy
    exact Metric.mem_thickening_iff.mpr ⟨f.upper 0, ht, (hB hy).trans_le hzt⟩

end ExtendibilityPaper.SectionTen
