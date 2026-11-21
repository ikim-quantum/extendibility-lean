import ExtendibilityPaper.Geometry.TameGrowthGlobalChart
import ExtendibilityPaper.Geometry.TameGrowthOffsetPerturbation

/-!
# A global homeomorphism agreeing with each actual collar chart

The displacement estimate is obtained from curvature and the constructed
source graph. The global homeomorphism is obtained by the explicit
nonexpansive box projection, and agrees with the normal-offset formula
throughout the smaller parameter box. Its inverse is two-Lipschitz.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The physical ambient homeomorphism extending an actual offset chart. -/
def offsetAmbientHomeomorph (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) : Ambient d ≃ₜ Ambient d :=
  globalNormalChartHomeomorph (normal.map y) (normal.norm_one y)
    (f.projectedBoundary normal y y) (radius:=R/32) (depth:=R/32)
    (by positivity) (by positivity) g.offsetMap (c:=11/24) (by norm_num)
    (by simpa only [neg_div] using g.offset_displacement_lipschitzOnWith hc hR)

/-- A genuine global coordinate homeomorphism with the original local
normal-offset formula. -/
def offsetCoordinateHomeomorph (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    (normalHyperplane (normal.map y) × ℝ) ≃ₜ Ambient d :=
  (normalFrame (normal.map y) (normal.norm_one y)).toHomeomorph.trans
    (g.offsetAmbientHomeomorph hc hR)

theorem offsetCoordinateHomeomorph_eq (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {z : normalHyperplane (normal.map y) × ℝ}
    (hz : z ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32)) :
    g.offsetCoordinateHomeomorph hc hR z = g.offsetMap z :=
  globalNormalChartHomeomorph_eq (normal.map y) (normal.norm_one y)
    (f.projectedBoundary normal y y) (by positivity) (by positivity) g.offsetMap
    (by norm_num : (11/24:ℝ≥0)<1) (by simpa only [neg_div] using g.offset_displacement_lipschitzOnWith hc hR) (by simpa only [neg_div] using hz)

theorem offsetCoordinateHomeomorph_center (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    g.offsetCoordinateHomeomorph hc hR (f.projectedBoundary normal y y,0) = f.boundaryMap y := by
  rw [g.offsetCoordinateHomeomorph_eq hc hR, g.offsetMap_center]
  exact ⟨mem_closedBall_self (by positivity), by constructor <;> linarith⟩

theorem offsetAmbientHomeomorph_symm_lipschitz (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    LipschitzWith 2 (g.offsetAmbientHomeomorph hc hR).symm := by
  apply (globalNormalChartHomeomorph_symm_lipschitz (normal.map y) (normal.norm_one y)
    (f.projectedBoundary normal y y) (by positivity) (by positivity) g.offsetMap
    (by norm_num : (11/24:ℝ≥0)<1) (by simpa only [neg_div] using g.offset_displacement_lipschitzOnWith hc hR)).weaken
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_inv, NNReal.coe_sub (show (11/24:ℝ≥0) ≤ 1 from le_of_lt (by norm_num))]
  norm_num

/-- No point outside the local patch is used in obtaining the local
formula: the global inverse is quantitative everywhere. -/
theorem offsetCoordinateHomeomorph_symm_lipschitz (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    LipschitzWith 2 (g.offsetCoordinateHomeomorph hc hR).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  exact (normalFrame_symm_dist_le (normal.map y) (normal.norm_one y) _ _).trans
    ((g.offsetAmbientHomeomorph_symm_lipschitz hc hR).dist_le_mul x z)

theorem offsetCoordinateHomeomorph_symm_apply (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {z : normalHyperplane (normal.map y) × ℝ}
    (hz : z ∈ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32)) :
    (g.offsetCoordinateHomeomorph hc hR).symm (g.offsetMap z) = z := by
  rw [← g.offsetCoordinateHomeomorph_eq hc hR hz, Homeomorph.symm_apply_apply]

/-- The global extension transports any locally supported set by the
actual normal-offset map, including the complete microscopic lens. -/
theorem offsetCoordinateHomeomorph_image (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {S : Set (normalHyperplane (normal.map y) × ℝ)}
    (hS : S ⊆ closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32)) :
    (g.offsetCoordinateHomeomorph hc hR) '' S = g.offsetMap '' S :=
  Set.image_congr (fun _ hz ↦ g.offsetCoordinateHomeomorph_eq hc hR (hS hz))

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetCoordinateHomeomorph,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetCoordinateHomeomorph_eq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetCoordinateHomeomorph_symm_lipschitz,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offsetCoordinateHomeomorph_image] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
