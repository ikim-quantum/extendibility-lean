import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity

/-! # Literal thickness reduction for standard near-identity recipes

The graph lens, physical chart, horizontal isometry, normal data and scale
are retained exactly. Only the two metric neighborhood radii change.
-/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe

namespace GraphLens
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Thinner open neighborhoods give the exact four-set stronger relation,
with unchanged interior and unchanged physical sheet images. -/
theorem configurationOfMap_stronger (g : GraphLens E) (Φ : E×ℝ → F)
    {b a : ℝ} (hba : b≤a) :
    Configuration.Stronger (g.configurationOfMap Φ b) (g.configurationOfMap Φ a) := by
  constructor
  · rw [configurationOfMap_input,configurationOfMap_input]
    exact thickening_mono hba _
  · rw [configurationOfMap_discardedSide,configurationOfMap_discardedSide]
    exact thickening_mono hba _
  · change (Φ '' g.interior) \ (thickening a (Φ '' g.lowerSheet) ∪ thickening a (Φ '' g.upperSheet)) ⊆
      (Φ '' g.interior) \ (thickening b (Φ '' g.lowerSheet) ∪ thickening b (Φ '' g.upperSheet))
    exact sdiff_subset_sdiff (Subset.refl _)
      (union_subset_union (thickening_mono hba _) (thickening_mono hba _))
  · rw [configurationOfMap_support,configurationOfMap_support]
    exact union_subset_union
      (union_subset_union (Subset.refl _) (thickening_mono hba _)) (thickening_mono hba _)

end GraphLens

namespace StandardNearIdentityRecipe
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {a R : ℝ}

/-- Change only the thickness of the same actual standard recipe. -/
def withThickness (p : StandardNearIdentityRecipe E F a R) (b : ℝ) (hb : 0<b) (hba : b≤a) :
    StandardNearIdentityRecipe E F b R where
  lens := p.lens
  chart := p.chart
  horizontal := p.horizontal
  localBase := p.localBase
  localNormal := p.localNormal
  agrees := p.agrees
  equator := p.equator
  equator_norm := p.equator_norm
  radius_pos := p.radius_pos
  thickness_pos := hb
  thickness_le := hba.trans p.thickness_le
  lower_nearflat := p.lower_nearflat
  upper_nearflat := p.upper_nearflat

variable (p : StandardNearIdentityRecipe E F a R) (b : ℝ) (hb : 0<b) (hba : b≤a)

@[simp] theorem withThickness_lens : (p.withThickness b hb hba).lens=p.lens := rfl
@[simp] theorem withThickness_chart : (p.withThickness b hb hba).chart=p.chart := rfl
@[simp] theorem withThickness_horizontal : (p.withThickness b hb hba).horizontal=p.horizontal := rfl
@[simp] theorem withThickness_localBase : (p.withThickness b hb hba).localBase=p.localBase := rfl
@[simp] theorem withThickness_localNormal : (p.withThickness b hb hba).localNormal=p.localNormal := rfl
@[simp] theorem withThickness_equator : (p.withThickness b hb hba).equator=p.equator := rfl
@[simp] theorem withThickness_scale : (p.withThickness b hb hba).scale=p.scale := rfl
@[simp] theorem withThickness_lowerSheet : (p.withThickness b hb hba).lowerSheet=p.lowerSheet := rfl
@[simp] theorem withThickness_upperSheet : (p.withThickness b hb hba).upperSheet=p.upperSheet := rfl
@[simp] theorem withThickness_interior : (p.withThickness b hb hba).interior=p.interior := rfl
@[simp] theorem withThickness_referenceCenter :
    (p.withThickness b hb hba).referenceCenter=p.referenceCenter := rfl
@[simp] theorem withThickness_sphereMap : (p.withThickness b hb hba).sphereMap=p.sphereMap := rfl

/-- The new configuration still uses exactly the old lens and old chart. -/
theorem withThickness_configuration :
    (p.withThickness b hb hba).configuration=p.lens.configurationOfMap p.chart b := rfl

/-- The comparison is proved from literal region formulas and open
neighborhood monotonicity, not supplied as an extra recipe field. -/
theorem withThickness_configuration_stronger :
    Configuration.Stronger (p.withThickness b hb hba).configuration p.configuration :=
  p.lens.configurationOfMap_stronger p.chart hba

@[simp] theorem withThickness_self : p.withThickness a p.thickness_pos le_rfl=p := rfl

@[simp] theorem withThickness_withThickness (c : ℝ) (hc : 0<c) (hcb : c≤b) :
    (p.withThickness b hb hba).withThickness c hc hcb = p.withThickness c hc (hcb.trans hba) := rfl

/-- Cap the physical thickness at the unchanged normalization scale. -/
def cappedThickness : ℝ := min a p.scale

theorem cappedThickness_pos : 0<p.cappedThickness := lt_min p.thickness_pos p.scale_pos

theorem cappedThickness_le_scale : p.cappedThickness≤p.scale := min_le_right _ _

theorem cappedThickness_le_original : p.cappedThickness≤a := min_le_left _ _

/-- The standard class allows a≤3*scale, so capping loses at most a factor
of three and remains within the original physical thickness. -/
theorem third_le_cappedThickness : a/3≤p.cappedThickness := by
  apply le_min
  · linarith [p.thickness_pos]
  · linarith [p.thickness_le_three_scale]

theorem cappedThickness_bounds :
    0<p.cappedThickness ∧ p.cappedThickness≤p.scale ∧ p.cappedThickness≤a ∧ a/3≤p.cappedThickness :=
  ⟨p.cappedThickness_pos,p.cappedThickness_le_scale,p.cappedThickness_le_original,
    p.third_le_cappedThickness⟩

/-- The capped object is still the same geometric recipe, at the safe
physical thickness min(a,scale). -/
def cappedRecipe : StandardNearIdentityRecipe E F p.cappedThickness R :=
  p.withThickness p.cappedThickness p.cappedThickness_pos p.cappedThickness_le_original

@[simp] theorem cappedRecipe_scale : p.cappedRecipe.scale=p.scale := rfl
@[simp] theorem cappedRecipe_lens : p.cappedRecipe.lens=p.lens := rfl
@[simp] theorem cappedRecipe_chart : p.cappedRecipe.chart=p.chart := rfl
@[simp] theorem cappedRecipe_lowerSheet : p.cappedRecipe.lowerSheet=p.lowerSheet := rfl
@[simp] theorem cappedRecipe_upperSheet : p.cappedRecipe.upperSheet=p.upperSheet := rfl
@[simp] theorem cappedRecipe_interior : p.cappedRecipe.interior=p.interior := rfl
@[simp] theorem cappedRecipe_sphereMap : p.cappedRecipe.sphereMap=p.sphereMap := rfl
@[simp] theorem cappedRecipe_referenceCenter : p.cappedRecipe.referenceCenter=p.referenceCenter := rfl

theorem cappedRecipe_configuration_stronger : Configuration.Stronger p.cappedRecipe.configuration p.configuration :=
  p.withThickness_configuration_stronger p.cappedThickness p.cappedThickness_pos p.cappedThickness_le_original

theorem cappedRecipe_thickness_le_scale : p.cappedThickness≤p.cappedRecipe.scale :=
  p.cappedThickness_le_scale

end StandardNearIdentityRecipe
end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.configurationOfMap_stronger,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.withThickness,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.withThickness_configuration_stronger,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.withThickness_withThickness,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.cappedThickness_pos,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.third_le_cappedThickness,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.cappedThickness_bounds,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.cappedRecipe,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.cappedRecipe_configuration_stronger,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.cappedRecipe_thickness_le_scale] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
