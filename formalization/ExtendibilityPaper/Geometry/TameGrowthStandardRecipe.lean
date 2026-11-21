import ExtendibilityPaper.Geometry.TameGrowthPhysicalSheets
import ExtendibilityPaper.Geometry.TameGrowthSourceGate
import ExtendibilityPaper.Geometry.MicroRecipeLocal
import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity

/-!
# Standard microscopic recipes from actual normal-offset sheets

The normalized lens and its global chart are constructed from the actual
local graph. The chart has the original variable-normal formula on the
lens, and its physical configuration gives exactly the original graph gate.
An equator point is supplied explicitly, separating the positive-dimensional
horizontal case from the one-dimensional ambient case.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- Undo the unit-disk normalization and apply the actual global collar chart. -/
def normalizedOffsetChart (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {s : ℝ} (hs : 0 < s) :
    (normalHyperplane (normal.map y) × ℝ) ≃ₜ Ambient d :=
  (GraphLens.diskCoordinates (f.projectedBoundary normal y y) s hs.ne').trans
    (g.offsetCoordinateHomeomorph hc hR)

@[simp]
theorem normalizedOffsetChart_apply (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) {s : ℝ} (hs : 0 < s)
    (p : normalHyperplane (normal.map y) × ℝ) :
    g.normalizedOffsetChart hc hR hs p = g.offsetCoordinateHomeomorph hc hR
      (f.projectedBoundary normal y y + s • p.1, s*p.2) := rfl

/-- On a normalized sheet with bounded actual height, the chart is literally
the original immersed normal-offset sheet. -/
theorem normalizedOffsetChart_sheet_eq
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R/32)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |w v| ≤ R/32)
    {u : normalHyperplane (normal.map y)} (hu : u ∈ closedBall 0 1) :
    g.normalizedOffsetChart hc hR hs
        (u, GraphLens.rescaledHeight (f.projectedBoundary normal y y) s w u) =
      g.offsetMap (f.projectedBoundary normal y y + s • u,
        w (f.projectedBoundary normal y y + s • u)) := by
  have hu' : f.projectedBoundary normal y y + s • u ∈
      closedBall (f.projectedBoundary normal y y) (R/32) :=
    (closedBall_subset_closedBall hsR) (add_smul_mem_closedBall hs hu)
  rw [normalizedOffsetChart_apply]
  simp only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]
  apply g.offsetCoordinateHomeomorph_eq hc hR
  exact ⟨hu', by simpa only [Set.mem_Icc, neg_div] using abs_le.mp (hheight _ hu')⟩

/-- The physical normalized endpoint deviation has the required half-Lipschitz
constant. Its sharper proved constant is `23/48`. -/
theorem normalizedOffsetChart_sheet_nearflat
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R/32)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (f.projectedBoundary normal y y) (R/32)))
    (hheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |w v| ≤ R/32) :
    LipschitzOnWith (1/2 : ℝ≥0)
      (normalizedSheetDeviation s
        (fun u => g.normalizedOffsetChart hc hR hs
          (u, GraphLens.rescaledHeight (f.projectedBoundary normal y y) s w u))
        (normalHyperplane (normal.map y)).subtypeₗᵢ) (closedBall 0 1) := by
  have h := normalizedDiskMap_displacement_lipschitzOnWith
    (fun v => g.offsetMap (v,w v)) (normalHyperplane (normal.map y)).subtypeL
    (f.projectedBoundary normal y y) (0 : Ambient d) hs
    (g.physicalSheet_displacement_lipschitzOnWith_subdisk hc hR w hw hheight hsR)
  have hhalf := h.weaken (show (23/48 : ℝ≥0) ≤ (1/2 : ℝ≥0) from by
    apply NNReal.coe_le_coe.mp
    norm_num)
  intro u hu v hv
  simpa only [normalizedDiskMap, sub_zero, normalizedSheetDeviation,
    g.normalizedOffsetChart_sheet_eq hc hR hs hsR w hheight hu,
    g.normalizedOffsetChart_sheet_eq hc hR hs hsR w hheight hv,
    Submodule.subtypeL_apply, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] using hhalf hu hv

/-- On the complete closed lens the normalized chart has the genuine
variable-normal affine-fiber formula. -/
theorem normalizedOffsetChart_agrees
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R/32)
    (lower upper : normalHyperplane (normal.map y) → ℝ)
    (hlheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |lower v| ≤ R/32)
    (huheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |upper v| ≤ R/32)
    (lens : GraphLens (normalHyperplane (normal.map y)))
    (hlower : ∀ u, ‖u‖ ≤ 1 → lens.lower u =
      GraphLens.rescaledHeight (f.projectedBoundary normal y y) s lower u)
    (hupper : ∀ u, ‖u‖ ≤ 1 → lens.upper u =
      GraphLens.rescaledHeight (f.projectedBoundary normal y y) s upper u) :
    EqOn (g.normalizedOffsetChart hc hR hs)
      (fun z => f.boundaryMap (g.map (f.projectedBoundary normal y y + s • z.1)) +
        z.2 • (s • normal.map (g.map (f.projectedBoundary normal y y + s • z.1))))
      lens.closedLens := by
  intro z hz
  have hu : z.1 ∈ closedBall 0 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hz.1
  have hbase : f.projectedBoundary normal y y + s • z.1 ∈
      closedBall (f.projectedBoundary normal y y) (R/32) :=
    closedBall_subset_closedBall hsR (add_smul_mem_closedBall hs hu)
  have hlo : lower (f.projectedBoundary normal y y + s • z.1) ≤ s*z.2 := by
    have h := mul_le_mul_of_nonneg_left hz.2.1 hs.le
    rw [hlower z.1 hz.1] at h
    simpa only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul] using h
  have hhi : s*z.2 ≤ upper (f.projectedBoundary normal y y + s • z.1) := by
    have h := mul_le_mul_of_nonneg_left hz.2.2 hs.le
    rw [hupper z.1 hz.1] at h
    simpa only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul] using h
  have hbox : (f.projectedBoundary normal y y + s • z.1, s*z.2) ∈
      closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32) := by
    refine ⟨hbase, ?_, ?_⟩
    · linarith [(abs_le.mp (hlheight _ hbase)).1]
    · linarith [(abs_le.mp (huheight _ hbase)).2]
  rw [normalizedOffsetChart_apply, g.offsetCoordinateHomeomorph_eq hc hR hbox]
  simp only [offsetMap, smul_smul, mul_comm s z.2]

private theorem half_lipschitz_subdisk
    {E : Type*} [PseudoMetricSpace E] {w : E → ℝ} {base : E} {s radius : ℝ}
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall base radius)) (hs : s ≤ radius) :
    LipschitzOnWith (1/2 : ℝ≥0) w (closedBall base s) :=
  (hw.mono (closedBall_subset_closedBall hs)).weaken (by
    apply NNReal.coe_le_coe.mp
    norm_num)

section Recipe

variable (g : f.LocalBoundaryGraph normal y (R/8))
variable (hc : f.CurvatureBound normal R) (hR : 0 < R)
variable {s micro : ℝ} (hs : 0 < s) (hsR : s ≤ R/32)
variable (hmicro : 0 < micro) (hmicros : micro ≤ 3*s)
variable (lower upper : normalHyperplane (normal.map y) → ℝ)
variable (hlower : LipschitzOnWith (1/48 : ℝ≥0) lower
  (closedBall (f.projectedBoundary normal y y) (R/32)))
variable (hupper : LipschitzOnWith (1/48 : ℝ≥0) upper
  (closedBall (f.projectedBoundary normal y y) (R/32)))
variable (hlheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |lower v| ≤ R/32)
variable (huheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |upper v| ≤ R/32)
variable (hboundary : ∀ v, dist v (f.projectedBoundary normal y y) = s → lower v = upper v)
variable (hinterior : ∀ v, dist v (f.projectedBoundary normal y y) < s → lower v < upper v)
variable (equator : normalHyperplane (normal.map y)) (hequator : ‖equator‖ = 1)

local notation "ℓ" => GraphLens.ofLocalDisk (f.projectedBoundary normal y y) s hs lower upper
  (half_lipschitz_subdisk hlower hsR) (half_lipschitz_subdisk hupper hsR) hboundary hinterior

private theorem local_lens_lower (u : normalHyperplane (normal.map y)) (hu : ‖u‖ ≤ 1) :
    (ℓ).lower u = GraphLens.rescaledHeight (f.projectedBoundary normal y y) s lower u :=
  GraphLens.ofLocalDisk_lower_on_disk _ _ _ _ _ _ _ _ _ u hu

private theorem local_lens_upper (u : normalHyperplane (normal.map y)) (hu : ‖u‖ ≤ 1) :
    (ℓ).upper u = GraphLens.rescaledHeight (f.projectedBoundary normal y y) s upper u :=
  GraphLens.ofLocalDisk_upper_on_disk _ _ _ _ _ _ _ _ _ u hu

/-- A standard radius-`6s` microscopic recipe constructed from the original
local offset sheets and their actual physical homeomorphism. -/
def standardRecipe :
    StandardNearIdentityRecipe (normalHyperplane (normal.map y)) (Ambient d) micro (6*s) where
  lens := ℓ
  chart := g.normalizedOffsetChart hc hR hs
  horizontal := (normalHyperplane (normal.map y)).subtypeₗᵢ
  localBase := fun u => f.boundaryMap (g.map (f.projectedBoundary normal y y + s • u))
  localNormal := fun u => s • normal.map (g.map (f.projectedBoundary normal y y + s • u))
  agrees := g.normalizedOffsetChart_agrees hc hR hs hsR lower upper hlheight huheight ℓ
    (local_lens_lower hs hsR lower upper hlower hupper hboundary hinterior)
    (local_lens_upper hs hsR lower upper hlower hupper hboundary hinterior)
  equator := equator
  equator_norm := hequator
  radius_pos := by positivity
  thickness_pos := hmicro
  thickness_le := by linarith
  lower_nearflat := by
    have h := g.normalizedOffsetChart_sheet_nearflat hc hR hs hsR lower hlower hlheight
    intro u hu v hv
    have hun : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hvn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [normalizedSheetDeviation, show 6*s/6 = s by ring,
      local_lens_lower hs hsR lower upper hlower hupper hboundary hinterior u hun,
      local_lens_lower hs hsR lower upper hlower hupper hboundary hinterior v hvn] using h hu hv
  upper_nearflat := by
    have h := g.normalizedOffsetChart_sheet_nearflat hc hR hs hsR upper hupper huheight
    intro u hu v hv
    have hun : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hvn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [normalizedSheetDeviation, show 6*s/6 = s by ring,
      local_lens_upper hs hsR lower upper hlower hupper hboundary hinterior u hun,
      local_lens_upper hs hsR lower upper hlower hupper hboundary hinterior v hvn] using h hu hv

local notation "𝒫" => g.standardRecipe hc hR hs hsR hmicro hmicros lower upper
  hlower hupper hlheight huheight hboundary hinterior equator hequator

/-- The recipe's lower sheet is exactly the original physical lower sheet
over the radius-`s` disk, including its boundary. -/
theorem standardRecipe_lowerSheet :
    (𝒫).lowerSheet = (g.offsetCoordinateHomeomorph hc hR) ''
      graphSheet (closedBall (f.projectedBoundary normal y y) s) lower := by
  change ((g.offsetCoordinateHomeomorph hc hR) ∘
    (GraphLens.diskCoordinates (f.projectedBoundary normal y y) s hs.ne')) '' (ℓ).lowerSheet = _
  rw [Set.image_comp,
    (ℓ).lowerSheet_eq_rescaled_of_on_disk (f.projectedBoundary normal y y) s lower
      (local_lens_lower hs hsR lower upper hlower hupper hboundary hinterior),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs lower]

/-- The recipe's upper sheet is exactly the original physical upper sheet. -/
theorem standardRecipe_upperSheet :
    (𝒫).upperSheet = (g.offsetCoordinateHomeomorph hc hR) ''
      graphSheet (closedBall (f.projectedBoundary normal y y) s) upper := by
  change ((g.offsetCoordinateHomeomorph hc hR) ∘
    (GraphLens.diskCoordinates (f.projectedBoundary normal y y) s hs.ne')) '' (ℓ).upperSheet = _
  rw [Set.image_comp,
    (ℓ).upperSheet_eq_rescaled_of_on_disk (f.projectedBoundary normal y y) s upper
      (local_lens_upper hs hsR lower upper hlower hupper hboundary hinterior),
    GraphLens.diskCoordinates_image_graphSheet _ _ hs upper]

/-- The half-open filling band is likewise unchanged by normalization. -/
theorem standardRecipe_graphBand :
    (𝒫).chart '' graphBand (closedBall 0 1) (𝒫).lens.lower (𝒫).lens.upper =
      (g.offsetCoordinateHomeomorph hc hR) ''
        graphBand (closedBall (f.projectedBoundary normal y y) s) lower upper := by
  change ((g.offsetCoordinateHomeomorph hc hR) ∘
    (GraphLens.diskCoordinates (f.projectedBoundary normal y y) s hs.ne')) ''
      graphBand (closedBall 0 1) (ℓ).lower (ℓ).upper = _
  rw [Set.image_comp,
    (ℓ).graphBand_eq_rescaled_of_on_disk (f.projectedBoundary normal y y) s lower upper
      (local_lens_lower hs hsR lower upper hlower hupper hboundary hinterior)
      (local_lens_upper hs hsR lower upper hlower hupper hboundary hinterior),
    GraphLens.diskCoordinates_image_graphBand _ _ hs lower upper]

/-- The actual physical graph gate has literal standard microscopic-recipe
provenance, with the same physical sheet neighborhoods and filling band. -/
theorem standardRecipe_configuration_toGate :
    (𝒫).configuration.toGate = physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro := by
  rw [(𝒫).configuration_toGate_eq_graphBand,
    g.standardRecipe_lowerSheet hc hR hs hsR hmicro hmicros lower upper
      hlower hupper hlheight huheight hboundary hinterior equator hequator,
    g.standardRecipe_upperSheet hc hR hs hsR hmicro hmicros lower upper
      hlower hupper hlheight huheight hboundary hinterior equator hequator,
    g.standardRecipe_graphBand hc hR hs hsR hmicro hmicros lower upper
      hlower hupper hlheight huheight hboundary hinterior equator hequator]
  rfl

end Recipe

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.normalizedOffsetChart_sheet_nearflat,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.normalizedOffsetChart_agrees,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.standardRecipe,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.standardRecipe_configuration_toGate] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
