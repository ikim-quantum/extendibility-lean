import ExtendibilityPaper.Geometry.NormalizedSmoothReplacement
import ExtendibilityPaper.Geometry.RegionConfiguration

/-! Exact input and discarded-side inclusions for the same constructed
normalized replacement. The open-neighborhood conventions are unchanged.
The two remaining body/core inclusions are proved separately. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry
namespace SmoothDiskEmbedding
open MicroRecipe
variable {d : ℕ} [NeZero d]
theorem configuration_eq_fromRegions (F : SmoothDiskEmbedding d) (i : Fin d) (a : ℝ) :
    F.configuration i a=Configuration.fromRegions (interior F.image)
      (thickening a (F.lowerPatch i)) (thickening a (F.upperPatch i)) := rfl
end SmoothDiskEmbedding

namespace NormalizedSmoothReplacement
open MicroRecipe SmoothedRoundedLens

def rawLowerPatch (d : ℕ) (f g : Ambient d → Ambient d × ℝ) : Set (Ambient (d+1)) :=
  rawBoundaryMap d f g '' RoundBall.lowerHemisphere (Fin.last d)

def rawUpperPatch (d : ℕ) (f g : Ambient d → Ambient d × ℝ) : Set (Ambient (d+1)) :=
  rawBoundaryMap d f g '' RoundBall.upperHemisphere (Fin.last d)

variable (d : ℕ) (t : ℝ) (ht : 0<t) (ht1 : t≤1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀z∈diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z<diskSheetGraphHeight g hg z)
local notation "F" => replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder
local notation "u" => comparisonMap d t ht ht1 f g hf hg hfg

theorem lower_thickening_subset (a : ℝ) :
    thickening a ((F).lowerPatch (Fin.last d)) ⊆
      thickening (a+3*t/8) (rawLowerPatch d f g) :=
  thickening_image_subset_of_marked_close (F).boundaryMap (rawBoundaryMap d f g) u
    (comparisonMap_preserves_lower d t ht ht1 f g hf hg hfg)
    (fun p _ => boundary_error d t ht ht1 f g hf hg hfg horder p)

theorem upper_thickening_subset (a : ℝ) :
    thickening a ((F).upperPatch (Fin.last d)) ⊆
      thickening (a+3*t/8) (rawUpperPatch d f g) :=
  thickening_image_subset_of_marked_close (F).boundaryMap (rawBoundaryMap d f g) u
    (comparisonMap_preserves_upper d t ht ht1 f g hf hg hfg)
    (fun p _ => boundary_error d t ht ht1 f g hf hg hfg horder p)

omit ht1 f g hf hg hfg horder in
include ht in
theorem replacement_thickness_slack {a : ℝ} (ha : a≤smoothedReplacementConstant d*t) :
    a+3*t/8≤t/2 := by
  have hh := mul_le_mul_of_nonneg_right (smoothedReplacementConstant_le_eighth d) ht.le
  linarith

/-- The actual new BE neighborhood fits in the original BE neighborhood. -/
theorem configuration_input_subset {a : ℝ} (ha : a≤smoothedReplacementConstant d*t) :
    ((F).configuration (Fin.last d) a).input ⊆ thickening t (rawLowerPatch d f g) := by
  rw [SmoothDiskEmbedding.configuration_input]
  exact (lower_thickening_subset d t ht ht1 f g hf hg hfg horder a).trans
    (thickening_mono ((replacement_thickness_slack d t ht ha).trans (by linarith)) _)

/-- The actual new DE neighborhood fits in the original DE neighborhood. -/
theorem configuration_discardedSide_subset {a : ℝ} (ha : a≤smoothedReplacementConstant d*t) :
    ((F).configuration (Fin.last d) a).discardedSide ⊆ thickening t (rawUpperPatch d f g) := by
  rw [SmoothDiskEmbedding.configuration_discardedSide]
  exact (upper_thickening_subset d t ht ht1 f g hf hg hfg horder a).trans
    (thickening_mono ((replacement_thickness_slack d t ht ha).trans (by linarith)) _)
end NormalizedSmoothReplacement
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_eq_fromRegions,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.lower_thickening_subset,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.upper_thickening_subset,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.replacement_thickness_slack,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_input_subset,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.configuration_discardedSide_subset] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
