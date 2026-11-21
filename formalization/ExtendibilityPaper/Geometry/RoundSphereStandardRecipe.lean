import ExtendibilityPaper.Geometry.RoundSphereOffsetChart
import ExtendibilityPaper.Geometry.NormalChartSheets
import ExtendibilityPaper.Geometry.TameGrowthSourceGate
import ExtendibilityPaper.Geometry.MicroRecipeLocal
import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity

/-!
# Standard microscopic recipes from actual normal-offset sheets

The normalized lens and its global chart are constructed from the explicit
round-sphere graph, for sphere radii as small as the reference scale. The chart has the original variable-normal formula on the
lens, and its physical configuration gives exactly the original graph gate.
An equator point is supplied explicitly, separating the positive-dimensional
horizontal case from the one-dimensional ambient case.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere

open TameGrowth MicroRecipe

variable {d : ℕ} {S : ℝ}

/-- Undo the unit-disk normalization and apply the actual global collar chart. -/
def normalizedOffsetChart (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hs : 0 < s) :
    (normalHyperplane (unitNormal hS y) × ℝ) ≃ₜ Ambient d :=
  (GraphLens.diskCoordinates (0 : normalHyperplane (unitNormal hS y)) s hs.ne').trans
    (offsetCoordinateHomeomorph hS y)

@[simp]
theorem normalizedOffsetChart_apply (hS : 0 < S) (y : Sphere d S) {s : ℝ} (hs : 0 < s)
    (p : normalHyperplane (unitNormal hS y) × ℝ) :
    normalizedOffsetChart hS y hs p = offsetCoordinateHomeomorph hS y
      (0 + s • p.1, s*p.2) := rfl

/-- On a normalized sheet with bounded actual height, the chart is literally
the original immersed normal-offset sheet. -/
theorem normalizedOffsetChart_sheet_eq
    (hS : 0 < S) (y : Sphere d S)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ 7*S/40)
    (w : normalHyperplane (unitNormal hS y) → ℝ)
    (hheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |w v| ≤ S/128)
    {u : normalHyperplane (unitNormal hS y)} (hu : u ∈ closedBall 0 1) :
    normalizedOffsetChart hS y hs
        (u, GraphLens.rescaledHeight (0 : normalHyperplane (unitNormal hS y)) s w u) =
      offsetMap hS y (0 + s • u,
        w (0 + s • u)) := by
  have hu' : 0 + s • u ∈
      closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40) :=
    (closedBall_subset_closedBall hsR) (add_smul_mem_closedBall hs hu)
  rw [normalizedOffsetChart_apply]
  simp only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]
  apply offsetCoordinateHomeomorph_eq hS y
  exact ⟨hu', by simpa only [Set.mem_Icc, neg_div] using abs_le.mp (hheight _ hu')⟩

/-- The physical normalized endpoint deviation has the required half-Lipschitz
constant. Its sharper proved constant is `23/48`. -/
theorem normalizedOffsetChart_sheet_nearflat
    (hS : 0 < S) (y : Sphere d S)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ 7*S/40)
    (w : normalHyperplane (unitNormal hS y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40)))
    (hheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |w v| ≤ S/128) :
    LipschitzOnWith (1/2 : ℝ≥0)
      (normalizedSheetDeviation s
        (fun u => normalizedOffsetChart hS y hs
          (u, GraphLens.rescaledHeight (0 : normalHyperplane (unitNormal hS y)) s w u))
        (normalHyperplane (unitNormal hS y)).subtypeₗᵢ) (closedBall 0 1) := by
  have h := normalChart_normalized_sheet_nearflat
    (unitNormal hS y) (norm_unitNormal hS y) (offsetMap hS y)
    (offsetMap_displacement_lipschitzOnWith hS y) hs hsR w hw hheight
  intro u hu v hv
  simpa only [normalizedSheetDeviation,
    normalizedOffsetChart_sheet_eq hS y hs hsR w hheight hu,
    normalizedOffsetChart_sheet_eq hS y hs hsR w hheight hv,
    zero_add, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] using h hu hv

/-- On the complete closed lens the normalized chart has the genuine
variable-normal affine-fiber formula. -/
theorem normalizedOffsetChart_agrees
    (hS : 0 < S) (y : Sphere d S)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ 7*S/40)
    (lower upper : normalHyperplane (unitNormal hS y) → ℝ)
    (hlheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |lower v| ≤ S/128)
    (huheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |upper v| ≤ S/128)
    (lens : GraphLens (normalHyperplane (unitNormal hS y)))
    (hlower : ∀ u, ‖u‖ ≤ 1 → lens.lower u =
      GraphLens.rescaledHeight (0 : normalHyperplane (unitNormal hS y)) s lower u)
    (hupper : ∀ u, ‖u‖ ≤ 1 → lens.upper u =
      GraphLens.rescaledHeight (0 : normalHyperplane (unitNormal hS y)) s upper u) :
    EqOn (normalizedOffsetChart hS y hs)
      (fun z => RoundBallGraph.spherePoint S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (unitNormal hS y) (s • z.1) +
        z.2 • (s • RoundBallGraph.normalizedNormal S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (unitNormal hS y) (s • z.1)))
      lens.closedLens := by
  intro z hz
  have hu : z.1 ∈ closedBall 0 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hz.1
  have hbase : 0 + s • z.1 ∈
      closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40) :=
    closedBall_subset_closedBall hsR (add_smul_mem_closedBall hs hu)
  have hlo : lower (0 + s • z.1) ≤ s*z.2 := by
    have h := mul_le_mul_of_nonneg_left hz.2.1 hs.le
    rw [hlower z.1 hz.1] at h
    simpa only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul] using h
  have hhi : s*z.2 ≤ upper (0 + s • z.1) := by
    have h := mul_le_mul_of_nonneg_left hz.2.2 hs.le
    rw [hupper z.1 hz.1] at h
    simpa only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul] using h
  have hbox : (0 + s • z.1, s*z.2) ∈
      closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40) ×ˢ Icc (-(S/128)) (S/128) := by
    refine ⟨hbase, ?_, ?_⟩
    · linarith [(abs_le.mp (hlheight _ hbase)).1]
    · linarith [(abs_le.mp (huheight _ hbase)).2]
  rw [normalizedOffsetChart_apply, offsetCoordinateHomeomorph_eq hS y hbox]
  simp only [offsetMap, zero_add, smul_smul, mul_comm s z.2]

private theorem half_lipschitz_subdisk
    {E : Type*} [PseudoMetricSpace E] {w : E → ℝ} {base : E} {s radius : ℝ}
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall base radius)) (hs : s ≤ radius) :
    LipschitzOnWith (1/2 : ℝ≥0) w (closedBall base s) :=
  (hw.mono (closedBall_subset_closedBall hs)).weaken (by
    apply NNReal.coe_le_coe.mp
    norm_num)

section Recipe

variable (hS : 0 < S) (y : Sphere d S)
variable {s micro : ℝ} (hs : 0 < s) (hsR : s ≤ 7*S/40)
variable (hmicro : 0 < micro) (hmicros : micro ≤ 3*s)
variable (lower upper : normalHyperplane (unitNormal hS y) → ℝ)
variable (hlower : LipschitzOnWith (1/48 : ℝ≥0) lower
  (closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40)))
variable (hupper : LipschitzOnWith (1/48 : ℝ≥0) upper
  (closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40)))
variable (hlheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |lower v| ≤ S/128)
variable (huheight : ∀ v ∈ closedBall (0 : normalHyperplane (unitNormal hS y)) (7*S/40), |upper v| ≤ S/128)
variable (hboundary : ∀ v, dist v (0 : normalHyperplane (unitNormal hS y)) = s → lower v = upper v)
variable (hinterior : ∀ v, dist v (0 : normalHyperplane (unitNormal hS y)) < s → lower v < upper v)
variable (equator : normalHyperplane (unitNormal hS y)) (hequator : ‖equator‖ = 1)

local notation "ℓ" => GraphLens.ofLocalDisk (0 : normalHyperplane (unitNormal hS y)) s hs lower upper
  (half_lipschitz_subdisk hlower hsR) (half_lipschitz_subdisk hupper hsR) hboundary hinterior

private theorem local_lens_lower (u : normalHyperplane (unitNormal hS y)) (hu : ‖u‖ ≤ 1) :
    (ℓ).lower u = GraphLens.rescaledHeight (0 : normalHyperplane (unitNormal hS y)) s lower u :=
  GraphLens.ofLocalDisk_lower_on_disk _ _ _ _ _ _ _ _ _ u hu

private theorem local_lens_upper (u : normalHyperplane (unitNormal hS y)) (hu : ‖u‖ ≤ 1) :
    (ℓ).upper u = GraphLens.rescaledHeight (0 : normalHyperplane (unitNormal hS y)) s upper u :=
  GraphLens.ofLocalDisk_upper_on_disk _ _ _ _ _ _ _ _ _ u hu

/-- A standard radius-`6s` microscopic recipe constructed from the original
local offset sheets and their actual physical homeomorphism. -/
def standardRecipe :
    StandardNearIdentityRecipe (normalHyperplane (unitNormal hS y)) (Ambient d) micro (6*s) where
  lens := ℓ
  chart := normalizedOffsetChart hS y hs
  horizontal := (normalHyperplane (unitNormal hS y)).subtypeₗᵢ
  localBase := fun u => RoundBallGraph.spherePoint S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (unitNormal hS y) (s • u)
  localNormal := fun u => s • RoundBallGraph.normalizedNormal S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (unitNormal hS y) (s • u)
  agrees := normalizedOffsetChart_agrees hS y hs hsR lower upper hlheight huheight ℓ
    (local_lens_lower hS y hs hsR lower upper hlower hupper hboundary hinterior)
    (local_lens_upper hS y hs hsR lower upper hlower hupper hboundary hinterior)
  equator := equator
  equator_norm := hequator
  radius_pos := by positivity
  thickness_pos := hmicro
  thickness_le := by linarith
  lower_nearflat := by
    have h := normalizedOffsetChart_sheet_nearflat hS y hs hsR lower hlower hlheight
    intro u hu v hv
    have hun : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hvn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [normalizedSheetDeviation, show 6*s/6 = s by ring,
      local_lens_lower hS y hs hsR lower upper hlower hupper hboundary hinterior u hun,
      local_lens_lower hS y hs hsR lower upper hlower hupper hboundary hinterior v hvn] using h hu hv
  upper_nearflat := by
    have h := normalizedOffsetChart_sheet_nearflat hS y hs hsR upper hupper huheight
    intro u hu v hv
    have hun : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hvn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [normalizedSheetDeviation, show 6*s/6 = s by ring,
      local_lens_upper hS y hs hsR lower upper hlower hupper hboundary hinterior u hun,
      local_lens_upper hS y hs hsR lower upper hlower hupper hboundary hinterior v hvn] using h hu hv

local notation "𝒫" => standardRecipe hS y hs hsR hmicro hmicros lower upper
  hlower hupper hlheight huheight hboundary hinterior equator hequator

/-- The recipe's lower sheet is exactly the original physical lower sheet
over the radius-`s` disk, including its boundary. -/
theorem standardRecipe_lowerSheet :
    (𝒫).lowerSheet = (offsetCoordinateHomeomorph hS y) ''
      graphSheet (closedBall (0 : normalHyperplane (unitNormal hS y)) s) lower := by
  change ((offsetCoordinateHomeomorph hS y) ∘
    (GraphLens.diskCoordinates (0 : normalHyperplane (unitNormal hS y)) s hs.ne')) '' (ℓ).lowerSheet = _
  rw [Set.image_comp,
    (ℓ).lowerSheet_eq_rescaled_of_on_disk (0 : normalHyperplane (unitNormal hS y)) s lower
      (local_lens_lower hS y hs hsR lower upper hlower hupper hboundary hinterior),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs lower]

/-- The recipe's upper sheet is exactly the original physical upper sheet. -/
theorem standardRecipe_upperSheet :
    (𝒫).upperSheet = (offsetCoordinateHomeomorph hS y) ''
      graphSheet (closedBall (0 : normalHyperplane (unitNormal hS y)) s) upper := by
  change ((offsetCoordinateHomeomorph hS y) ∘
    (GraphLens.diskCoordinates (0 : normalHyperplane (unitNormal hS y)) s hs.ne')) '' (ℓ).upperSheet = _
  rw [Set.image_comp,
    (ℓ).upperSheet_eq_rescaled_of_on_disk (0 : normalHyperplane (unitNormal hS y)) s upper
      (local_lens_upper hS y hs hsR lower upper hlower hupper hboundary hinterior),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs upper]

/-- The half-open filling band is likewise unchanged by normalization. -/
theorem standardRecipe_graphBand :
    (𝒫).chart '' graphBand (closedBall 0 1) (𝒫).lens.lower (𝒫).lens.upper =
      (offsetCoordinateHomeomorph hS y) ''
        graphBand (closedBall (0 : normalHyperplane (unitNormal hS y)) s) lower upper := by
  change ((offsetCoordinateHomeomorph hS y) ∘
    (GraphLens.diskCoordinates (0 : normalHyperplane (unitNormal hS y)) s hs.ne')) ''
      graphBand (closedBall 0 1) (ℓ).lower (ℓ).upper = _
  rw [Set.image_comp,
    (ℓ).graphBand_eq_rescaled_of_on_disk (0 : normalHyperplane (unitNormal hS y)) s lower upper
      (local_lens_lower hS y hs hsR lower upper hlower hupper hboundary hinterior)
      (local_lens_upper hS y hs hsR lower upper hlower hupper hboundary hinterior),
    GraphLens.diskCoordinates_image_graphBand _ _ hs lower upper]

/-- The actual physical graph gate has literal standard microscopic-recipe
provenance, with the same physical sheet neighborhoods and filling band. -/
theorem standardRecipe_configuration_toGate :
    (𝒫).configuration.toGate = physicalGraphGate (offsetCoordinateHomeomorph hS y)
      (closedBall (0 : normalHyperplane (unitNormal hS y)) s) lower upper micro := by
  rw [(𝒫).configuration_toGate_eq_graphBand,
    standardRecipe_lowerSheet hS y hs hsR hmicro hmicros lower upper
      hlower hupper hlheight huheight hboundary hinterior equator hequator,
    standardRecipe_upperSheet hS y hs hsR hmicro hmicros lower upper
      hlower hupper hlheight huheight hboundary hinterior equator hequator,
    standardRecipe_graphBand hS y hs hsR hmicro hmicros lower upper
      hlower hupper hlheight huheight hboundary hinterior equator hequator]
  rfl

end Recipe

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.normalizedOffsetChart_sheet_nearflat,
      ``ExtendibilityPaper.Geometry.RoundSphere.normalizedOffsetChart_agrees,
      ``ExtendibilityPaper.Geometry.RoundSphere.standardRecipe,
      ``ExtendibilityPaper.Geometry.RoundSphere.standardRecipe_configuration_toGate] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
