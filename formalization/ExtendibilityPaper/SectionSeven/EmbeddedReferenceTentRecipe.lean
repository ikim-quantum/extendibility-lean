import ExtendibilityPaper.Geometry.RoundSphereScheduleProvenance

/-!
# Standard bump gates from a normal offset chart

Manuscript reference: the gates `λ(r₀, r g)` in the proof of Theorem
`thm:geom_circuit`, Definition `def:Lambda-micro`.

A normal offset chart about a unit normal `n` is a map
`(v, t) ↦ base v + t • normal v` on a disc times an interval of the tangent
coordinates, whose difference from `(v, t) ↦ v + t • n` has Lipschitz constant
`11/24`. Two height functions of slope at most `1/48` over the disc of radius
`s`, equal on its rim and ordered inside, then give a lens whose image is a
gate of the fixed standard family at radius `6s`. The construction is the
one used for round spheres, for an arbitrary chart; in particular `6s` may
equal the radius at which the chart was built.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe

variable {d : ℕ}

/-- A variable-normal chart on a box of tangent coordinates, close to the
affine frame of the unit normal `n`. -/
structure NormalOffsetChart (n : Ambient d) (radius depth : ℝ) where
  unit : ‖n‖ = 1
  radius_pos : 0 < radius
  depth_nonneg : 0 ≤ depth
  map : normalHyperplane n × ℝ → Ambient d
  base : normalHyperplane n → Ambient d
  normal : normalHyperplane n → Ambient d
  affine : ∀ z ∈ closedBall (0 : normalHyperplane n) radius ×ˢ Icc (-depth) depth,
    map z = base z.1 + z.2 • normal z.1
  displacement : LipschitzOnWith (11/24 : ℝ≥0) (fun z => map z - normalFrame n unit z)
    (closedBall (0 : normalHyperplane n) radius ×ˢ Icc (-depth) depth)

namespace NormalOffsetChart

variable {n : Ambient d} {radius depth : ℝ} (c : NormalOffsetChart n radius depth)

/-- The global coordinate homeomorphism extending the chart. -/
def homeo : (normalHyperplane n × ℝ) ≃ₜ Ambient d :=
  (normalFrame n c.unit).toHomeomorph.trans
    (globalNormalChartHomeomorph n c.unit 0 c.radius_pos c.depth_nonneg c.map
      (c := 11/24) (by norm_num) c.displacement)

theorem homeo_eq {z : normalHyperplane n × ℝ}
    (hz : z ∈ closedBall (0 : normalHyperplane n) radius ×ˢ Icc (-depth) depth) :
    c.homeo z = c.map z :=
  globalNormalChartHomeomorph_eq n c.unit 0 c.radius_pos c.depth_nonneg c.map
    (by norm_num : (11/24 : ℝ≥0) < 1) c.displacement hz

/-- Undo the unit-disc normalization and apply the global chart. -/
def normalizedChart {s : ℝ} (hs : 0 < s) : (normalHyperplane n × ℝ) ≃ₜ Ambient d :=
  (GraphLens.diskCoordinates (0 : normalHyperplane n) s hs.ne').trans c.homeo

theorem normalizedChart_apply {s : ℝ} (hs : 0 < s) (p : normalHyperplane n × ℝ) :
    c.normalizedChart hs p = c.homeo (0 + s • p.1, s * p.2) := rfl

theorem normalizedChart_sheet_eq {s : ℝ} (hs : 0 < s) (hsR : s ≤ radius)
    (w : normalHyperplane n → ℝ)
    (hheight : ∀ v ∈ closedBall (0 : normalHyperplane n) radius, |w v| ≤ depth)
    {u : normalHyperplane n} (hu : u ∈ closedBall 0 1) :
    c.normalizedChart hs (u, GraphLens.rescaledHeight (0 : normalHyperplane n) s w u) =
      c.map (0 + s • u, w (0 + s • u)) := by
  have hu' : 0 + s • u ∈ closedBall (0 : normalHyperplane n) radius :=
    (closedBall_subset_closedBall hsR) (add_smul_mem_closedBall hs hu)
  rw [normalizedChart_apply]
  simp only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]
  apply c.homeo_eq
  exact ⟨hu', by simpa only [Set.mem_Icc] using abs_le.mp (hheight _ hu')⟩

/-- The normalized sheet deviates from the tangent isometry with Lipschitz
constant `1/2`. -/
theorem normalizedChart_sheet_nearflat {s : ℝ} (hs : 0 < s) (hsR : s ≤ radius)
    (w : normalHyperplane n → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (0 : normalHyperplane n) radius))
    (hheight : ∀ v ∈ closedBall (0 : normalHyperplane n) radius, |w v| ≤ depth) :
    LipschitzOnWith (1/2 : ℝ≥0)
      (normalizedSheetDeviation s
        (fun u => c.normalizedChart hs
          (u, GraphLens.rescaledHeight (0 : normalHyperplane n) s w u))
        (normalHyperplane n).subtypeₗᵢ) (closedBall 0 1) := by
  have h := normalChart_normalized_sheet_nearflat n c.unit c.map c.displacement hs hsR w hw
    hheight
  intro u hu v hv
  simpa only [normalizedSheetDeviation,
    c.normalizedChart_sheet_eq hs hsR w hheight hu,
    c.normalizedChart_sheet_eq hs hsR w hheight hv,
    zero_add, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] using h hu hv

/-- On the closed lens the normalized chart has the variable-normal formula. -/
theorem normalizedChart_agrees {s : ℝ} (hs : 0 < s) (hsR : s ≤ radius)
    (lower upper : normalHyperplane n → ℝ)
    (hlheight : ∀ v ∈ closedBall (0 : normalHyperplane n) radius, |lower v| ≤ depth)
    (huheight : ∀ v ∈ closedBall (0 : normalHyperplane n) radius, |upper v| ≤ depth)
    (lens : GraphLens (normalHyperplane n))
    (hlower : ∀ u, ‖u‖ ≤ 1 → lens.lower u =
      GraphLens.rescaledHeight (0 : normalHyperplane n) s lower u)
    (hupper : ∀ u, ‖u‖ ≤ 1 → lens.upper u =
      GraphLens.rescaledHeight (0 : normalHyperplane n) s upper u) :
    EqOn (c.normalizedChart hs)
      (fun z => c.base (s • z.1) + z.2 • (s • c.normal (s • z.1))) lens.closedLens := by
  intro z hz
  have hu : z.1 ∈ closedBall (0 : normalHyperplane n) 1 := by
    simpa only [mem_closedBall, dist_zero_right] using hz.1
  have hbase : 0 + s • z.1 ∈ closedBall (0 : normalHyperplane n) radius :=
    closedBall_subset_closedBall hsR (add_smul_mem_closedBall hs hu)
  have hlo : lower (0 + s • z.1) ≤ s * z.2 := by
    have h := mul_le_mul_of_nonneg_left hz.2.1 hs.le
    rw [hlower z.1 hz.1] at h
    simpa only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul] using h
  have hhi : s * z.2 ≤ upper (0 + s • z.1) := by
    have h := mul_le_mul_of_nonneg_left hz.2.2 hs.le
    rw [hupper z.1 hz.1] at h
    simpa only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul] using h
  have hbox : (0 + s • z.1, s * z.2) ∈
      closedBall (0 : normalHyperplane n) radius ×ˢ Icc (-depth) depth := by
    refine ⟨hbase, ?_, ?_⟩
    · linarith [(abs_le.mp (hlheight _ hbase)).1]
    · linarith [(abs_le.mp (huheight _ hbase)).2]
  rw [normalizedChart_apply, c.homeo_eq hbox, c.affine _ hbox]
  simp only [zero_add, smul_smul, mul_comm s z.2]

end NormalOffsetChart

private theorem half_lipschitz_subdisk
    {E : Type*} [PseudoMetricSpace E] {w : E → ℝ} {base : E} {s radius : ℝ}
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall base radius)) (hs : s ≤ radius) :
    LipschitzOnWith (1/2 : ℝ≥0) w (closedBall base s) :=
  (hw.mono (closedBall_subset_closedBall hs)).weaken (by
    apply NNReal.coe_le_coe.mp
    norm_num)

/-- Two height sheets over the disc of radius `s` in the chart: slope at most
`1/48`, inside the chart depth, equal on the rim and ordered inside. -/
structure BumpData {n : Ambient d} {radius depth : ℝ} (c : NormalOffsetChart n radius depth)
    (s micro : ℝ) where
  s_pos : 0 < s
  s_le : s ≤ radius
  micro_pos : 0 < micro
  micro_le : micro ≤ 3*s
  lower : normalHyperplane n → ℝ
  upper : normalHyperplane n → ℝ
  lower_lip : LipschitzOnWith (1/48 : ℝ≥0) lower (closedBall (0 : normalHyperplane n) radius)
  upper_lip : LipschitzOnWith (1/48 : ℝ≥0) upper (closedBall (0 : normalHyperplane n) radius)
  lower_height : ∀ v ∈ closedBall (0 : normalHyperplane n) radius, |lower v| ≤ depth
  upper_height : ∀ v ∈ closedBall (0 : normalHyperplane n) radius, |upper v| ≤ depth
  boundary : ∀ v, dist v (0 : normalHyperplane n) = s → lower v = upper v
  interior : ∀ v, dist v (0 : normalHyperplane n) < s → lower v < upper v

namespace BumpData

variable {n : Ambient d} {radius depth s micro : ℝ} {c : NormalOffsetChart n radius depth}
  (b : BumpData c s micro)

/-- The normalized lens of the two sheets. -/
def lens : GraphLens (normalHyperplane n) :=
  GraphLens.ofLocalDisk (0 : normalHyperplane n) s b.s_pos b.lower b.upper
    (half_lipschitz_subdisk b.lower_lip b.s_le) (half_lipschitz_subdisk b.upper_lip b.s_le)
    b.boundary b.interior

theorem lens_lower (u : normalHyperplane n) (hu : ‖u‖ ≤ 1) :
    b.lens.lower u = GraphLens.rescaledHeight (0 : normalHyperplane n) s b.lower u :=
  GraphLens.ofLocalDisk_lower_on_disk _ _ _ _ _ _ _ _ _ u hu

theorem lens_upper (u : normalHyperplane n) (hu : ‖u‖ ≤ 1) :
    b.lens.upper u = GraphLens.rescaledHeight (0 : normalHyperplane n) s b.upper u :=
  GraphLens.ofLocalDisk_upper_on_disk _ _ _ _ _ _ _ _ _ u hu

/-- The standard radius-`6s` recipe of the two sheets in the chart. -/
def recipe (equator : normalHyperplane n) (hequator : ‖equator‖ = 1) :
    StandardNearIdentityRecipe (normalHyperplane n) (Ambient d) micro (6*s) where
  lens := b.lens
  chart := c.normalizedChart b.s_pos
  horizontal := (normalHyperplane n).subtypeₗᵢ
  localBase := fun u => c.base (s • u)
  localNormal := fun u => s • c.normal (s • u)
  agrees := c.normalizedChart_agrees b.s_pos b.s_le b.lower b.upper b.lower_height
    b.upper_height b.lens b.lens_lower b.lens_upper
  equator := equator
  equator_norm := hequator
  radius_pos := by have := b.s_pos; positivity
  thickness_pos := b.micro_pos
  thickness_le := by have := b.micro_le; linarith
  lower_nearflat := by
    have h := c.normalizedChart_sheet_nearflat b.s_pos b.s_le b.lower b.lower_lip b.lower_height
    intro u hu v hv
    have hun : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hvn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [normalizedSheetDeviation, show 6*s/6 = s by ring,
      b.lens_lower u hun, b.lens_lower v hvn] using h hu hv
  upper_nearflat := by
    have h := c.normalizedChart_sheet_nearflat b.s_pos b.s_le b.upper b.upper_lip b.upper_height
    intro u hu v hv
    have hun : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hvn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [normalizedSheetDeviation, show 6*s/6 = s by ring,
      b.lens_upper u hun, b.lens_upper v hvn] using h hu hv

variable (equator : normalHyperplane n) (hequator : ‖equator‖ = 1)

theorem recipe_lowerSheet :
    (b.recipe equator hequator).lowerSheet = c.homeo ''
      graphSheet (closedBall (0 : normalHyperplane n) s) b.lower := by
  change (c.homeo ∘ (GraphLens.diskCoordinates (0 : normalHyperplane n) s b.s_pos.ne')) ''
    b.lens.lowerSheet = _
  rw [Set.image_comp,
    b.lens.lowerSheet_eq_rescaled_of_on_disk (0 : normalHyperplane n) s b.lower b.lens_lower,
    GraphLens.diskCoordinates_image_graphSheet _ _ b.s_pos b.lower]

theorem recipe_upperSheet :
    (b.recipe equator hequator).upperSheet = c.homeo ''
      graphSheet (closedBall (0 : normalHyperplane n) s) b.upper := by
  change (c.homeo ∘ (GraphLens.diskCoordinates (0 : normalHyperplane n) s b.s_pos.ne')) ''
    b.lens.upperSheet = _
  rw [Set.image_comp,
    b.lens.upperSheet_eq_rescaled_of_on_disk (0 : normalHyperplane n) s b.upper b.lens_upper,
    GraphLens.diskCoordinates_image_graphSheet _ _ b.s_pos b.upper]

theorem recipe_graphBand :
    (b.recipe equator hequator).chart ''
        graphBand (closedBall 0 1) (b.recipe equator hequator).lens.lower
          (b.recipe equator hequator).lens.upper =
      c.homeo '' graphBand (closedBall (0 : normalHyperplane n) s) b.lower b.upper := by
  change (c.homeo ∘ (GraphLens.diskCoordinates (0 : normalHyperplane n) s b.s_pos.ne')) ''
    graphBand (closedBall 0 1) b.lens.lower b.lens.upper = _
  rw [Set.image_comp,
    b.lens.graphBand_eq_rescaled_of_on_disk (0 : normalHyperplane n) s b.lower b.upper
      b.lens_lower b.lens_upper,
    GraphLens.diskCoordinates_image_graphBand _ _ b.s_pos b.lower b.upper]

/-- The gate of the recipe is the physical graph gate of the two sheets: the
image of the band between them, with the `micro`-neighbourhoods of the two
sheet images. -/
theorem recipe_configuration_toGate :
    (b.recipe equator hequator).configuration.toGate =
      physicalGraphGate c.homeo (closedBall (0 : normalHyperplane n) s) b.lower b.upper micro := by
  rw [(b.recipe equator hequator).configuration_toGate_eq_graphBand,
    b.recipe_lowerSheet equator hequator, b.recipe_upperSheet equator hequator,
    b.recipe_graphBand equator hequator]
  rfl

end BumpData

/-- **Standard family membership.** In ambient dimension at least two, the
physical graph gate of bump data over the disc of radius `s` is the gate of a
configuration of the fixed standard family at radius `6s`, and that
configuration lies in a ball of radius `6s` about one of its points. -/
theorem physicalGate_has_canonical_configuration [NeZero d] (hd : 2 ≤ d)
    {n : Ambient d} {radius depth s micro : ℝ} {c : NormalOffsetChart n radius depth}
    (b : BumpData c s micro) :
    ∃ cfg ∈ standardScheduledConfigurations d micro (6*s),
      cfg.toGate = physicalGraphGate c.homeo (closedBall (0 : normalHyperplane n) s)
        b.lower b.upper micro ∧
      ∃ x ∈ cfg.support, cfg.support ⊆ ball x (6*s) := by
  have hd1 : d ≠ 1 := by omega
  obtain ⟨equator, hequator⟩ := exists_unit_normalHyperplane hd n c.unit
  let canonical := (b.recipe equator hequator).reparametrize
    (normalHyperplaneCoordinates n c.unit).symm
  have hmem : canonical.configuration ∈ standardScheduledConfigurations d micro (6*s) := by
    simp only [standardScheduledConfigurations, ite_eq_right hd1]
    exact ⟨canonical, rfl⟩
  refine ⟨canonical.configuration, hmem, ?_,
    standardScheduledConfigurations_support_bounded hmem⟩
  simpa only [canonical, StandardNearIdentityRecipe.configuration_reparametrize] using
    b.recipe_configuration_toGate equator hequator

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.NormalOffsetChart.homeo_eq,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.NormalOffsetChart.normalizedChart_sheet_nearflat,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.BumpData.recipe,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.BumpData.recipe_configuration_toGate,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.physicalGate_has_canonical_configuration] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
