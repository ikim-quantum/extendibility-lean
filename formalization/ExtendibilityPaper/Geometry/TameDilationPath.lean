import ExtendibilityPaper.Geometry.TamePointSimilarity
import ExtendibilityPaper.Geometry.RoundBallFixedScale
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Path

/-! Positive dilations by factors at least one give actual paths in the
fixed-radius tame parameter space. The source and its boundary are unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Dilate the physical immersion and retain the original geometric control
radius, using the genuine rescaled collar. -/
def dilationAt (p : Point b R) (s : ℝ) (hs : 1 ≤ s) : Point b R :=
  (similarity 0 s (lt_of_lt_of_le zero_lt_one hs)
    (LinearIsometryEquiv.refl ℝ (Ambient d)) p).restrictScale p.positive
    (by nlinarith [p.positive])

@[simp] theorem dilationAt_map (p : Point b R) (s : ℝ) (hs : 1 ≤ s) (x : M) :
    (p.dilationAt s hs).f.map x = s • p.f.map x := by
  simp [dilationAt, restrictScale, similarity, ImmersedRegion.similarity_map]

@[simp] theorem dilationAt_normal (p : Point b R) (s : ℝ) (hs : 1 ≤ s) (x : N) :
    (p.dilationAt s hs).normal.map x = p.normal.map x := rfl

theorem dilationAt_one (p : Point b R) : p.dilationAt 1 le_rfl = p := by
  apply eq_of_immersion_eq
  have hm : (p.dilationAt 1 le_rfl).f.map = p.f.map := by
    ext x
    simp
  have hb : (p.dilationAt 1 le_rfl).f.boundary = p.f.boundary := rfl
  cases h₁ : (p.dilationAt 1 le_rfl).f
  cases h₂ : p.f
  simp only [h₁, h₂] at hm hb
  cases hb
  cases hm
  rfl

/-- The linear scale factor on the actual closed unit interval. -/
def dilationFactor (s : ℝ) (t : unitInterval) : ℝ := 1 + (t : ℝ) * (s - 1)

theorem one_le_dilationFactor (s : ℝ) (hs : 1 ≤ s) (t : unitInterval) :
    1 ≤ dilationFactor s t := by
  dsimp [dilationFactor]
  nlinarith [t.property.1]

theorem dilationFactor_le (s : ℝ) (hs : 1 ≤ s) (t : unitInterval) :
    dilationFactor s t ≤ s := by
  dsimp [dilationFactor]
  nlinarith [t.property.2]

@[simp] theorem dilationFactor_zero (s : ℝ) : dilationFactor s 0 = 1 := by
  simp [dilationFactor]

@[simp] theorem dilationFactor_one (s : ℝ) : dilationFactor s 1 = s := by
  simp [dilationFactor]

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]

/-- Continuity is derived from the actual jointly smooth immersion family;
there is no assumed continuity of a chosen collar. -/
theorem continuous_dilation (p : Point b R) (s : ℝ) (hs : 1 ≤ s) :
    Continuous (fun t : unitInterval =>
      p.dilationAt (dilationFactor s t) (one_le_dilationFactor s hs t)) := by
  apply continuous_of_jointly_smooth_immersion (IP := 𝓡∂ 1)
  have hfactor : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) 𝓘(ℝ, ℝ) ∞
      (fun q : unitInterval × M => dilationFactor s q.1) :=
    contMDiff_const.add ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
      contMDiff_const)
  apply (hfactor.smul (p.f.map.contMDiff.comp contMDiff_snd)).congr
  intro q
  exact dilationAt_map p (dilationFactor s q.1) (one_le_dilationFactor s hs q.1) q.2

/-- An actual path of tame immersions at the fixed scale `R`. -/
def dilationPath (p : Point b R) (s : ℝ) (hs : 1 ≤ s) : Path p (p.dilationAt s hs) where
  toFun t := p.dilationAt (dilationFactor s t) (one_le_dilationFactor s hs t)
  continuous_toFun := continuous_dilation p s hs
  source' := by simpa only [dilationFactor_zero] using dilationAt_one p
  target' := by simp only [dilationFactor_one]

@[simp] theorem dilationPath_map (p : Point b R) (s : ℝ) (hs : 1 ≤ s)
    (t : unitInterval) (x : M) :
    (p.dilationPath s hs t).f.map x = (1 + (t : ℝ) * (s - 1)) • p.f.map x :=
  dilationAt_map p (dilationFactor s t) (one_le_dilationFactor s hs t) x

@[simp] theorem dilationPath_normal (p : Point b R) (s : ℝ) (hs : 1 ≤ s)
    (t : unitInterval) (x : N) :
    (p.dilationPath s hs t).normal.map x = p.normal.map x := rfl

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationAt_one,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_dilation,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationPath,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationPath_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.dilationPath_normal] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
