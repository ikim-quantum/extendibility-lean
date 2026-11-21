import ExtendibilityPaper.Geometry.RoundSphereStandardRecipe
import ExtendibilityPaper.Geometry.TameGrowthPointRecipe

/-!
# Actual round-sphere recipes with a point horizontal disk

In ambient dimension one the horizontal space is a point. The two actual
normal-offset endpoints have distance exactly their height gap, so the
standard point recipe needs no equator. Normalization preserves the complete
physical graph gate, and the gap plus thickness controls its support.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere

open TameGrowth MicroRecipe

variable {d : ℕ} {S : ℝ}

section Recipe

variable (hS : 0 < S) (y : Sphere d S)
variable [Subsingleton (normalHyperplane (unitNormal hS y))]
variable {s micro : ℝ} (hs : 0 < s) (hsR : s ≤ 7*S/40)
variable (hmicro : 0 < micro)
variable (lower upper : normalHyperplane (unitNormal hS y) → ℝ)
variable (hlheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |lower v| ≤ S/128)
variable (huheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |upper v| ≤ S/128)
variable (hgap : 0 < upper (0 : normalHyperplane (unitNormal hS y)) - lower (0 : normalHyperplane (unitNormal hS y)))
variable (hgapEnclosed : upper (0 : normalHyperplane (unitNormal hS y)) -
  lower (0 : normalHyperplane (unitNormal hS y)) + micro ≤ 6*s)

local notation "ℓ" => GraphLens.ofPointDisk (0 : normalHyperplane (unitNormal hS y)) s hs lower upper hgap

include hsR hlheight huheight in
/-- The normalized chart's actual endpoint distance is the original height
gap, with no additional rescaling factor. -/
theorem pointLens_endpoint_dist :
    dist (normalizedOffsetChart hS y hs (0,(ℓ).upper 0))
      (normalizedOffsetChart hS y hs (0,(ℓ).lower 0)) =
      upper (0 : normalHyperplane (unitNormal hS y)) - lower (0 : normalHyperplane (unitNormal hS y)) := by
  rw [GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _ 0 (by simp),
    GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _ 0 (by simp),
    normalizedOffsetChart_sheet_eq hS y hs hsR upper huheight (by simp),
    normalizedOffsetChart_sheet_eq hS y hs hsR lower hlheight (by simp)]
  simp only [smul_zero, add_zero, offsetMap_zero_horizontal]
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hgap, norm_unitNormal, mul_one]

/-- The actual offset sheets produce a standard point recipe at radius
`6*s`, using their proved endpoint gap in place of an equator. -/
def pointRecipe :
    StandardPointNearIdentityRecipe (normalHyperplane (unitNormal hS y)) (Ambient d) micro (6*s) where
  lens := ℓ
  chart := normalizedOffsetChart hS y hs
  localBase := fun u => RoundBallGraph.spherePoint S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ
    (unitNormal hS y) (s • u)
  localNormal := fun u => s • RoundBallGraph.normalizedNormal S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ
    (unitNormal hS y) (s • u)
  agrees := normalizedOffsetChart_agrees hS y hs hsR lower upper hlheight huheight ℓ
    (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _)
    (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _)
  thickness_pos := hmicro
  gap_enclosed := by
    rw [pointLens_endpoint_dist hS y hs hsR lower upper hlheight huheight hgap]
    exact hgapEnclosed

local notation "𝒫" => pointRecipe hS y hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed

theorem pointRecipe_endpointGap_eq :
    (𝒫).endpointGap = upper (0 : normalHyperplane (unitNormal hS y)) - lower (0 : normalHyperplane (unitNormal hS y)) :=
  pointLens_endpoint_dist hS y hs hsR lower upper hlheight huheight hgap

/-- The normalized lower endpoint is the original offset of the sphere pole. -/
theorem pointRecipe_lowerEndpoint :
    (𝒫).lowerEndpoint = y.val + lower 0 • unitNormal hS y := by
  change normalizedOffsetChart hS y hs (0, (ℓ).lower 0) = _
  rw [GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _ 0 (by simp),
    normalizedOffsetChart_sheet_eq hS y hs hsR lower hlheight (by simp)]
  simpa only [smul_zero, add_zero] using offsetMap_zero_horizontal hS y (lower 0)

/-- The normalized upper endpoint is the original offset of the sphere pole. -/
theorem pointRecipe_upperEndpoint :
    (𝒫).upperEndpoint = y.val + upper 0 • unitNormal hS y := by
  change normalizedOffsetChart hS y hs (0, (ℓ).upper 0) = _
  rw [GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _ 0 (by simp),
    normalizedOffsetChart_sheet_eq hS y hs hsR upper huheight (by simp)]
  simpa only [smul_zero, add_zero] using offsetMap_zero_horizontal hS y (upper 0)

/-- Every BCDE set is exactly the one obtained from the actual affine normal
fiber through the sphere pole. This is equality of complete configurations. -/
theorem pointRecipe_configuration_eq_affine :
    (𝒫).configuration = (ℓ).configurationOfMap
      (fun z => y.val + (s*z.2) • unitNormal hS y) micro := by
  rw [(𝒫).configuration_eq_local]
  congr 1
  funext z
  change RoundBallGraph.spherePoint S _ _ (s • z.1) +
    z.2 • (s • RoundBallGraph.normalizedNormal S _ _ (s • z.1)) = _
  rw [Subsingleton.elim z.1 0]
  simp only [smul_zero, RoundBallGraph.spherePoint_zero hS.le,
    RoundBallGraph.normalizedNormal_zero hS, radius_smul_unitNormal,
    smul_smul, mul_comm s z.2]

/-- The exact gap-plus-thickness bound admits the entire support in an open
reference ball, with no clipping of sites or geometric regions. -/
theorem pointRecipe_support_subset_ball :
    (𝒫).configuration.support ⊆ Metric.ball
      (y.val + lower 0 • unitNormal hS y) (6*s) := by
  rw [← pointRecipe_lowerEndpoint hS y hs hsR hmicro lower upper
    hlheight huheight hgap hgapEnclosed]
  exact (𝒫).support_subset_ball

/-- The lower sheet is the unchanged original physical point-disk sheet. -/
theorem pointRecipe_lowerSheet :
    (𝒫).lowerSheet = (offsetCoordinateHomeomorph hS y) ''
      graphSheet (closedBall (0 : normalHyperplane (unitNormal hS y)) s) lower := by
  change ((offsetCoordinateHomeomorph hS y) ∘
    (GraphLens.diskCoordinates (0 : normalHyperplane (unitNormal hS y)) s hs.ne')) '' (ℓ).lowerSheet = _
  rw [Set.image_comp,
    (ℓ).lowerSheet_eq_rescaled_of_on_disk (0 : normalHyperplane (unitNormal hS y)) s lower
      (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs lower]

/-- The upper sheet is the unchanged original physical point-disk sheet. -/
theorem pointRecipe_upperSheet :
    (𝒫).upperSheet = (offsetCoordinateHomeomorph hS y) ''
      graphSheet (closedBall (0 : normalHyperplane (unitNormal hS y)) s) upper := by
  change ((offsetCoordinateHomeomorph hS y) ∘
    (GraphLens.diskCoordinates (0 : normalHyperplane (unitNormal hS y)) s hs.ne')) '' (ℓ).upperSheet = _
  rw [Set.image_comp,
    (ℓ).upperSheet_eq_rescaled_of_on_disk (0 : normalHyperplane (unitNormal hS y)) s upper
      (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs upper]

/-- The half-open physical filling interval is unchanged by normalization. -/
theorem pointRecipe_graphBand :
    (𝒫).chart '' graphBand (closedBall 0 1) (𝒫).lens.lower (𝒫).lens.upper =
      (offsetCoordinateHomeomorph hS y) ''
        graphBand (closedBall (0 : normalHyperplane (unitNormal hS y)) s) lower upper := by
  change ((offsetCoordinateHomeomorph hS y) ∘
    (GraphLens.diskCoordinates (0 : normalHyperplane (unitNormal hS y)) s hs.ne')) ''
      graphBand (closedBall 0 1) (ℓ).lower (ℓ).upper = _
  rw [Set.image_comp,
    (ℓ).graphBand_eq_rescaled_of_on_disk (0 : normalHyperplane (unitNormal hS y)) s lower upper
      (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _)
      (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _),
    GraphLens.diskCoordinates_image_graphBand _ _ hs lower upper]

/-- Exact point-recipe provenance for the original physical graph gate,
including its actual metric sheet neighborhoods. -/
theorem pointRecipe_configuration_toGate :
    (𝒫).configuration.toGate = physicalGraphGate (offsetCoordinateHomeomorph hS y)
      (closedBall (0 : normalHyperplane (unitNormal hS y)) s) lower upper micro := by
  rw [(𝒫).configuration_toGate_eq_graphBand,
    pointRecipe_lowerSheet hS y hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed,
    pointRecipe_upperSheet hS y hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed,
    pointRecipe_graphBand hS y hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed]
  rfl


end Recipe

section ConstantEndpoints

variable (hS : 0 < S) (y : Sphere d S)
variable [Subsingleton (normalHyperplane (unitNormal hS y))]
variable {s micro r1 : ℝ} (hs : 0 < s) (hsR : s ≤ 7*S/40)
variable (hmicro : 0 < micro) (lo hi : ℝ)
variable (hlo : |lo| ≤ S/128) (hhi : |hi| ≤ S/128)
variable (hgap : 0 < hi-lo) (henclosed : hi-lo+micro ≤ r1)

/-- At any prescribed reference radius `r1`, two constant endpoint heights
give an actual standard point recipe once gap plus thickness fits `r1`.
The normalization scale may be chosen independently because the horizontal
disk consists of a single point. -/
def constantPointRecipe :
    StandardPointNearIdentityRecipe (normalHyperplane (unitNormal hS y))
      (Ambient d) micro r1 where
  lens := GraphLens.ofPointDisk 0 s hs (fun _ => lo) (fun _ => hi) hgap
  chart := normalizedOffsetChart hS y hs
  localBase := fun u => RoundBallGraph.spherePoint S
    (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (unitNormal hS y) (s • u)
  localNormal := fun u => s • RoundBallGraph.normalizedNormal S
    (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (unitNormal hS y) (s • u)
  agrees := normalizedOffsetChart_agrees hS y hs hsR _ _
    (fun _ _ => hlo) (fun _ _ => hhi) _
    (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _)
    (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _)
  thickness_pos := hmicro
  gap_enclosed := by
    rw [pointLens_endpoint_dist hS y hs hsR _ _
      (fun _ _ => hlo) (fun _ _ => hhi) hgap]
    exact henclosed

local notation "𝒦" => constantPointRecipe hS y hs hsR hmicro lo hi hlo hhi hgap henclosed

theorem constantPointRecipe_endpointGap_eq : (𝒦).endpointGap = hi-lo :=
  pointLens_endpoint_dist hS y hs hsR _ _ (fun _ _ => hlo) (fun _ _ => hhi) hgap

theorem constantPointRecipe_lowerEndpoint :
    (𝒦).lowerEndpoint = y.val + lo • unitNormal hS y := by
  change normalizedOffsetChart hS y hs
    (0, (GraphLens.ofPointDisk 0 s hs (fun _ => lo) (fun _ => hi) hgap).lower 0) = _
  rw [GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _ 0 (by simp),
    normalizedOffsetChart_sheet_eq hS y hs hsR (fun _ => lo) (fun _ _ => hlo) (by simp)]
  simpa only [smul_zero, add_zero] using offsetMap_zero_horizontal hS y lo

theorem constantPointRecipe_upperEndpoint :
    (𝒦).upperEndpoint = y.val + hi • unitNormal hS y := by
  change normalizedOffsetChart hS y hs
    (0, (GraphLens.ofPointDisk 0 s hs (fun _ => lo) (fun _ => hi) hgap).upper 0) = _
  rw [GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _ 0 (by simp),
    normalizedOffsetChart_sheet_eq hS y hs hsR (fun _ => hi) (fun _ _ => hhi) (by simp)]
  simpa only [smul_zero, add_zero] using offsetMap_zero_horizontal hS y hi

theorem constantPointRecipe_configuration_eq_affine :
    (𝒦).configuration =
      (GraphLens.ofPointDisk (0 : normalHyperplane (unitNormal hS y)) s hs
        (fun _ => lo) (fun _ => hi) hgap).configurationOfMap
        (fun z => y.val + (s*z.2) • unitNormal hS y) micro := by
  rw [(𝒦).configuration_eq_local]
  congr 1
  funext z
  change RoundBallGraph.spherePoint S _ _ (s • z.1) +
    z.2 • (s • RoundBallGraph.normalizedNormal S _ _ (s • z.1)) = _
  rw [Subsingleton.elim z.1 0]
  simp only [smul_zero, RoundBallGraph.spherePoint_zero hS.le,
    RoundBallGraph.normalizedNormal_zero hS, radius_smul_unitNormal,
    smul_smul, mul_comm s z.2]

/-- The prescribed-radius point recipe has precisely the original physical
gate, with its complete metric neighborhoods and half-open filling interval. -/
theorem constantPointRecipe_configuration_toGate :
    (𝒦).configuration.toGate = physicalGraphGate (offsetCoordinateHomeomorph hS y)
      (closedBall (0 : normalHyperplane (unitNormal hS y)) s)
      (fun _ => lo) (fun _ => hi) micro := by
  let lens := GraphLens.ofPointDisk (0 : normalHyperplane (unitNormal hS y)) s hs
    (fun _ => lo) (fun _ => hi) hgap
  have hl : (𝒦).lowerSheet = (offsetCoordinateHomeomorph hS y) ''
      graphSheet (closedBall 0 s) (fun _ => lo) := by
    change ((offsetCoordinateHomeomorph hS y) ∘
      (GraphLens.diskCoordinates 0 s hs.ne')) '' lens.lowerSheet = _
    rw [Set.image_comp, lens.lowerSheet_eq_rescaled_of_on_disk 0 s (fun _ => lo)
      (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _),
      GraphLens.diskCoordinates_image_graphSheet _ _ hs (fun _ => lo)]
  have hu : (𝒦).upperSheet = (offsetCoordinateHomeomorph hS y) ''
      graphSheet (closedBall 0 s) (fun _ => hi) := by
    change ((offsetCoordinateHomeomorph hS y) ∘
      (GraphLens.diskCoordinates 0 s hs.ne')) '' lens.upperSheet = _
    rw [Set.image_comp, lens.upperSheet_eq_rescaled_of_on_disk 0 s (fun _ => hi)
      (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _),
      GraphLens.diskCoordinates_image_graphSheet _ _ hs (fun _ => hi)]
  have hb : (𝒦).chart '' graphBand (closedBall 0 1) (𝒦).lens.lower (𝒦).lens.upper =
      (offsetCoordinateHomeomorph hS y) ''
        graphBand (closedBall 0 s) (fun _ => lo) (fun _ => hi) := by
    change ((offsetCoordinateHomeomorph hS y) ∘
      (GraphLens.diskCoordinates 0 s hs.ne')) ''
        graphBand (closedBall 0 1) lens.lower lens.upper = _
    rw [Set.image_comp,
      lens.graphBand_eq_rescaled_of_on_disk 0 s (fun _ => lo) (fun _ => hi)
        (GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _)
        (GraphLens.ofPointDisk_upper_on_disk _ _ _ _ _ _),
      GraphLens.diskCoordinates_image_graphBand _ _ hs (fun _ => lo) (fun _ => hi)]
  rw [(𝒦).configuration_toGate_eq_graphBand, hl, hu, hb]
  rfl

theorem constantPointRecipe_support_subset_ball :
    (𝒦).configuration.support ⊆ Metric.ball (y.val + lo • unitNormal hS y) r1 := by
  rw [← constantPointRecipe_lowerEndpoint hS y hs hsR hmicro lo hi hlo hhi hgap henclosed]
  exact (𝒦).support_subset_ball

end ConstantEndpoints

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.pointLens_endpoint_dist,
      ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe,
      ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_endpointGap_eq,
      ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_configuration_eq_affine,
      ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_configuration_toGate,
      ``ExtendibilityPaper.Geometry.RoundSphere.pointRecipe_support_subset_ball,
      ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe,
      ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_endpointGap_eq,
      ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_configuration_eq_affine,
      ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_configuration_toGate,
      ``ExtendibilityPaper.Geometry.RoundSphere.constantPointRecipe_support_subset_ball] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
