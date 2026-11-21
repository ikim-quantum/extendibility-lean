import ExtendibilityPaper.Geometry.TameGrowthStandardRecipe
import ExtendibilityPaper.Geometry.MicroRecipePointPushforward

/-!
# Actual physical microscopic recipes with a point horizontal disk

For ambient dimension one the horizontal space is a point. Its disk has
no boundary sphere, and horizontal Lipschitz conditions are automatic.
The actual endpoint distance is the unscaled height gap, since the normal
is unit. That gap gives a standard point recipe whose configuration is
exactly the original physical graph gate.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

namespace MicroRecipe.GraphLens

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Subsingleton E]

omit [InnerProductSpace ℝ E] in
private theorem point_half_lipschitz (w : E → ℝ) (s : Set E) :
    LipschitzOnWith (1/2 : ℝ≥0) w s := by
  intro x hx y hy
  rw [Subsingleton.elim x y]
  simp

/-- The local disk lens when the horizontal space consists of one point. -/
def ofPointDisk (base : E) (s : ℝ) (hs : 0 < s) (lower upper : E → ℝ)
    (hgap : 0 < upper base - lower base) : GraphLens E :=
  ofLocalDisk base s hs lower upper (point_half_lipschitz _ _) (point_half_lipschitz _ _)
    (by
      intro v hv
      have hv0 : dist v base = 0 := by rw [Subsingleton.elim v base, dist_self]
      exact False.elim (by linarith))
    (by
      intro v _
      rw [Subsingleton.elim v base]
      linarith)

theorem ofPointDisk_lower_on_disk (base : E) (s : ℝ) (hs : 0 < s)
    (lower upper : E → ℝ) (hgap : 0 < upper base - lower base)
    (u : E) (hu : ‖u‖ ≤ 1) :
    (ofPointDisk base s hs lower upper hgap).lower u = rescaledHeight base s lower u :=
  ofLocalDisk_lower_on_disk _ _ _ _ _ _ _ _ _ u hu

theorem ofPointDisk_upper_on_disk (base : E) (s : ℝ) (hs : 0 < s)
    (lower upper : E → ℝ) (hgap : 0 < upper base - lower base)
    (u : E) (hu : ‖u‖ ≤ 1) :
    (ofPointDisk base s hs lower upper hgap).upper u = rescaledHeight base s upper u :=
  ofLocalDisk_upper_on_disk _ _ _ _ _ _ _ _ _ u hu

end MicroRecipe.GraphLens

namespace ImmersedRegion.LocalBoundaryGraph

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}
variable [Subsingleton (normalHyperplane (normal.map y))]

section Recipe

variable (g : f.LocalBoundaryGraph normal y (R/8))
variable (hc : f.CurvatureBound normal R) (hR : 0 < R)
variable {s micro : ℝ} (hs : 0 < s) (hsR : s ≤ R/32)
variable (hmicro : 0 < micro)
variable (lower upper : normalHyperplane (normal.map y) → ℝ)
variable (hlheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |lower v| ≤ R/32)
variable (huheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |upper v| ≤ R/32)
variable (hgap : 0 < upper (f.projectedBoundary normal y y) - lower (f.projectedBoundary normal y y))
variable (hgapEnclosed : upper (f.projectedBoundary normal y y) -
  lower (f.projectedBoundary normal y y) + micro ≤ 6*s)

local notation "ℓ" => GraphLens.ofPointDisk (f.projectedBoundary normal y y) s hs lower upper hgap

include hsR hlheight huheight in
/-- The normalized chart's actual endpoint distance is the original height
gap, with no additional rescaling factor. -/
theorem pointLens_endpoint_dist :
    dist (g.normalizedOffsetChart hc hR hs (0,(ℓ).upper 0))
      (g.normalizedOffsetChart hc hR hs (0,(ℓ).lower 0)) =
      upper (f.projectedBoundary normal y y) - lower (f.projectedBoundary normal y y) := by
  rw [GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _ 0 (by simp),
    GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _ 0 (by simp),
    g.normalizedOffsetChart_sheet_eq hc hR hs hsR upper huheight (by simp),
    g.normalizedOffsetChart_sheet_eq hc hR hs hsR lower hlheight (by simp)]
  simp only [smul_zero, add_zero, offsetMap]
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hgap, normal.norm_one, mul_one]

/-- The actual offset sheets produce a standard point recipe at radius
`6*s`, using their proved endpoint gap in place of an equator. -/
def pointRecipe :
    StandardPointNearIdentityRecipe (normalHyperplane (normal.map y)) (Ambient d) micro (6*s) where
  lens := ℓ
  chart := g.normalizedOffsetChart hc hR hs
  localBase := fun u => f.boundaryMap (g.map (f.projectedBoundary normal y y + s • u))
  localNormal := fun u => s • normal.map (g.map (f.projectedBoundary normal y y + s • u))
  agrees := g.normalizedOffsetChart_agrees hc hR hs hsR lower upper hlheight huheight ℓ
    (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _)
    (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _)
  thickness_pos := hmicro
  gap_enclosed := by
    rw [g.pointLens_endpoint_dist hc hR hs hsR lower upper hlheight huheight hgap]
    exact hgapEnclosed

local notation "𝒫" => g.pointRecipe hc hR hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed

theorem pointRecipe_endpointGap_eq :
    (𝒫).endpointGap = upper (f.projectedBoundary normal y y) - lower (f.projectedBoundary normal y y) :=
  g.pointLens_endpoint_dist hc hR hs hsR lower upper hlheight huheight hgap

/-- The lower sheet is the unchanged original physical point-disk sheet. -/
theorem pointRecipe_lowerSheet :
    (𝒫).lowerSheet = (g.offsetCoordinateHomeomorph hc hR) ''
      graphSheet (closedBall (f.projectedBoundary normal y y) s) lower := by
  change ((g.offsetCoordinateHomeomorph hc hR) ∘
    (GraphLens.diskCoordinates (f.projectedBoundary normal y y) s hs.ne')) '' (ℓ).lowerSheet = _
  rw [Set.image_comp,
    (ℓ).lowerSheet_eq_rescaled_of_on_disk (f.projectedBoundary normal y y) s lower
      (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs lower]

/-- The upper sheet is the unchanged original physical point-disk sheet. -/
theorem pointRecipe_upperSheet :
    (𝒫).upperSheet = (g.offsetCoordinateHomeomorph hc hR) ''
      graphSheet (closedBall (f.projectedBoundary normal y y) s) upper := by
  change ((g.offsetCoordinateHomeomorph hc hR) ∘
    (GraphLens.diskCoordinates (f.projectedBoundary normal y y) s hs.ne')) '' (ℓ).upperSheet = _
  rw [Set.image_comp,
    (ℓ).upperSheet_eq_rescaled_of_on_disk (f.projectedBoundary normal y y) s upper
      (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs upper]

/-- The half-open physical filling interval is unchanged by normalization. -/
theorem pointRecipe_graphBand :
    (𝒫).chart '' graphBand (closedBall 0 1) (𝒫).lens.lower (𝒫).lens.upper =
      (g.offsetCoordinateHomeomorph hc hR) ''
        graphBand (closedBall (f.projectedBoundary normal y y) s) lower upper := by
  change ((g.offsetCoordinateHomeomorph hc hR) ∘
    (GraphLens.diskCoordinates (f.projectedBoundary normal y y) s hs.ne')) ''
      graphBand (closedBall 0 1) (ℓ).lower (ℓ).upper = _
  rw [Set.image_comp,
    (ℓ).graphBand_eq_rescaled_of_on_disk (f.projectedBoundary normal y y) s lower upper
      (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _)
      (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _),
    GraphLens.diskCoordinates_image_graphBand _ _ hs lower upper]

/-- Exact point-recipe provenance for the original physical graph gate,
including its actual metric sheet neighborhoods. -/
theorem pointRecipe_configuration_toGate :
    (𝒫).configuration.toGate = physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro := by
  rw [(𝒫).configuration_toGate_eq_graphBand,
    g.pointRecipe_lowerSheet hc hR hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed,
    g.pointRecipe_upperSheet hc hR hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed,
    g.pointRecipe_graphBand hc hR hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed]
  rfl

end Recipe

end ImmersedRegion.LocalBoundaryGraph
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ofPointDisk,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.pointLens_endpoint_dist,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.pointRecipe,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.pointRecipe_configuration_toGate] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
