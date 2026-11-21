import ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift
import Mathlib.Topology.Connected.PathConnected

/-! # Continuous tame parameters for a smooth ambient motion on a compact interval

A genuine common tame radius on the unit interval is retained by the smooth
time reparametrization. The existing normal-family theorem then proves
continuity in the actual C¹ tame parameter topology.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.TameClampedAmbientFamily
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable (f : ImmersedRegion d M N)
variable (H : ℝ → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
variable (hH : ContDiff ℝ ∞ (fun p : ℝ×Ambient d => H p.1 p.2))
variable {R : ℝ} (htame : ∀ t∈Icc (0:ℝ) 1, (f.postcompose (H t)).IsTame R)

def point (u : ℝ) : Point f.boundary R :=
  Point.ofTame (f.postcompose (SmoothDiffeomorphClampedFamily.family H u)) rfl
    (htame _ (SmoothDiffeomorphClampedFamily.parameter_mem u))

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem point_f (u : ℝ) :
    (point f H htame u).f=f.postcompose (H (Real.smoothTransition u)) := rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem point_map (u : ℝ) (x : M) :
    (point f H htame u).f.map x=H (Real.smoothTransition u) (f.map x) := rfl

include hH in
theorem continuous_point : Continuous (point f H htame) :=
  Point.continuous_of_jointly_smooth_immersion _
    (f.contMDiff_postcompose_family (SmoothDiffeomorphClampedFamily.family H)
      (SmoothDiffeomorphClampedFamily.contDiff_family H hH))

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem point_zero_f : (point f H htame 0).f=f.postcompose (H 0) := by
  rw [point_f,Real.smoothTransition.zero_of_nonpos le_rfl]

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem point_one_f : (point f H htame 1).f=f.postcompose (H 1) := by
  rw [point_f,Real.smoothTransition.one_of_one_le le_rfl]

/-- The actual continuous path has the original endpoint immersions. -/
def path : Path (point f H htame 0) (point f H htame 1) where
  toFun u := point f H htame u.val
  continuous_toFun := (continuous_point f H hH htame).comp continuous_subtype_val
  source' := rfl
  target' := rfl

@[simp] theorem path_map (u : unitInterval) (x : M) :
    (path f H hH htame u).f.map x=H (Real.smoothTransition u.val) (f.map x) := rfl

end ExtendibilityPaper.Geometry.TameClampedAmbientFamily

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.point,
      ``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.point_f,
      ``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.point_map,
      ``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.continuous_point,
      ``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.point_zero_f,
      ``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.point_one_f,
      ``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.path,
      ``ExtendibilityPaper.Geometry.TameClampedAmbientFamily.path_map] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
