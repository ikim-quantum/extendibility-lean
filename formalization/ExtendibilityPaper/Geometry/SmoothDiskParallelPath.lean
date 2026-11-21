import ExtendibilityPaper.Geometry.SmoothDiskParallelFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Path

/-!
# Actual smooth parallel-disk paths at one uniform tame scale

A smooth scalar transition interpolates any two admissible signed offsets.
The resulting path lives in the genuine C¹ tame-parameter topology at radius
R/2; its source maps have a jointly smooth extension in the real parameter.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

/-- A globally smooth interpolation, constant before zero and after one. -/
def parallelOffset (a₀ a₁ t : ℝ) : ℝ :=
  (1-Real.smoothTransition t)*a₀+Real.smoothTransition t*a₁

@[simp] theorem parallelOffset_zero (a₀ a₁ : ℝ) : parallelOffset a₀ a₁ 0 = a₀ := by
  simp [parallelOffset,Real.smoothTransition.zero]

@[simp] theorem parallelOffset_one (a₀ a₁ : ℝ) : parallelOffset a₀ a₁ 1 = a₁ := by
  simp [parallelOffset,Real.smoothTransition.one]

theorem parallelOffset_eq_left (a₀ a₁ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    parallelOffset a₀ a₁ t = a₀ := by
  simp [parallelOffset,Real.smoothTransition.zero_of_nonpos ht]

theorem parallelOffset_eq_right (a₀ a₁ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    parallelOffset a₀ a₁ t = a₁ := by
  simp [parallelOffset,Real.smoothTransition.one_of_one_le ht]

theorem contDiff_parallelOffset (a₀ a₁ : ℝ) : ContDiff ℝ ∞ (parallelOffset a₀ a₁) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

theorem abs_parallelOffset_le {R a₀ a₁ : ℝ} (ha₀ : |a₀| ≤ R/4) (ha₁ : |a₁| ≤ R/4) (t : ℝ) :
    |parallelOffset a₀ a₁ t| ≤ R/4 := by
  have ht0 := Real.smoothTransition.nonneg t
  have ht1 := Real.smoothTransition.le_one t
  calc
    _ ≤ |(1-Real.smoothTransition t)*a₀| + |Real.smoothTransition t*a₁| := abs_add_le _ _
    _ = (1-Real.smoothTransition t)*|a₀|+Real.smoothTransition t*|a₁| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-Real.smoothTransition t),
        abs_of_nonneg ht0]
    _ ≤ (1-Real.smoothTransition t)*(R/4)+Real.smoothTransition t*(R/4) :=
      add_le_add (mul_le_mul_of_nonneg_left ha₀ (by linarith))
        (mul_le_mul_of_nonneg_left ha₁ ht0)
    _ = R/4 := by ring

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (a₀ a₁ : ℝ) (ha₀ : |a₀| ≤ R/4) (ha₁ : |a₁| ≤ R/4)

/-- The actual tame-point family has a real parameter, so endpoint
smoothness is witnessed by a genuine extension across both endpoints. -/
def parallelPointFamily (t : ℝ) : TameParameterSpace.Point (RoundBall.boundary d) (R/2) :=
  F.smoothParallelPoint normal hR hTube (parallelOffset a₀ a₁ t)
    (abs_parallelOffset_le ha₀ ha₁ t) hc

theorem continuous_parallelPointFamily :
    Continuous (F.parallelPointFamily normal hR hTube hc a₀ a₁ ha₀ ha₁) :=
  F.continuous_smoothParallelPoint normal hR hTube hc (parallelOffset a₀ a₁)
    (abs_parallelOffset_le ha₀ ha₁) (contDiff_parallelOffset a₀ a₁).contMDiff

theorem contMDiff_parallelPointFamily_map :
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : ℝ × RoundBall.Source d =>
        (F.parallelPointFamily normal hR hTube hc a₀ a₁ ha₀ ha₁ p.1).f.map p.2) :=
  F.contMDiff_smoothParallelPoint_map normal hR hTube hc (parallelOffset a₀ a₁)
    (abs_parallelOffset_le ha₀ ha₁) (contDiff_parallelOffset a₀ a₁).contMDiff

@[simp] theorem parallelPointFamily_zero :
    F.parallelPointFamily normal hR hTube hc a₀ a₁ ha₀ ha₁ 0 =
      F.smoothParallelPoint normal hR hTube a₀ ha₀ hc := by
  simp only [parallelPointFamily,parallelOffset_zero]

@[simp] theorem parallelPointFamily_one :
    F.parallelPointFamily normal hR hTube hc a₀ a₁ ha₀ ha₁ 1 =
      F.smoothParallelPoint normal hR hTube a₁ ha₁ hc := by
  simp only [parallelPointFamily,parallelOffset_one]

/-- A concrete path of genuine tame points between any two admissible offsets. -/
def smoothParallelPath :
    Path (F.smoothParallelPoint normal hR hTube a₀ ha₀ hc)
      (F.smoothParallelPoint normal hR hTube a₁ ha₁ hc) where
  toFun t := F.parallelPointFamily normal hR hTube hc a₀ a₁ ha₀ ha₁ t.val
  continuous_toFun := (F.continuous_parallelPointFamily normal hR hTube hc a₀ a₁ ha₀ ha₁).comp
    continuous_subtype_val
  source' := F.parallelPointFamily_zero normal hR hTube hc a₀ a₁ ha₀ ha₁
  target' := F.parallelPointFamily_one normal hR hTube hc a₀ a₁ ha₀ ha₁

theorem smoothParallelPath_map (t : unitInterval) (x : RoundBall.Source d) :
    (F.smoothParallelPath normal hR hTube hc a₀ a₁ ha₀ ha₁ t).f.map x =
      F.map x+parallelOffset a₀ a₁ t.val • F.outwardDisplacementField normal hR hTube (F.map x) :=
  F.smoothOutwardMotion_eq_affine normal hR hTube _ _ _

theorem smoothParallelPath_boundaryMap (t : unitInterval) (x : RoundBall.Boundary d) :
    (F.smoothParallelPath normal hR hTube hc a₀ a₁ ha₀ ha₁ t).f.boundaryMap x =
      F.boundaryMap x+parallelOffset a₀ a₁ t.val • (F.outwardNormal normal hR hTube).map x :=
  F.smoothOuterDisk_boundaryMap normal hR hTube _ _ hc x

/-- At zero offset the actual immersion is exactly the original raw disk map. -/
@[simp] theorem smoothParallelPoint_zero_map :
    (F.smoothParallelPoint normal hR hTube 0 (by simp; positivity) hc).f.map = F.map := by
  apply DFunLike.ext
  intro x
  exact F.smoothOutwardMotion_zero normal hR hTube (F.map x)

/-- A concrete path starting at the original immersion, with its canonical
tame-point data supplied by the constructed normal collar. -/
def smoothParallelPathFromZero :
    Path (F.smoothParallelPoint normal hR hTube 0 (by simp; positivity) hc)
      (F.smoothParallelPoint normal hR hTube a₁ ha₁ hc) :=
  F.smoothParallelPath normal hR hTube hc 0 a₁ (by simp; positivity) ha₁

@[simp] theorem smoothParallelPathFromZero_source_map :
    (F.smoothParallelPathFromZero normal hR hTube hc a₁ ha₁ 0).f.map = F.map := by
  rw [Path.source]
  exact F.smoothParallelPoint_zero_map normal hR hTube hc

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.abs_parallelOffset_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_parallelPointFamily,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiff_parallelPointFamily_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelPath,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelPath_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelPath_boundaryMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelPoint_zero_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelPathFromZero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelPathFromZero_source_map] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
