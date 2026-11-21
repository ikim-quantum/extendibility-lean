import ExtendibilityPaper.Geometry.CompatiblePatchFunctions
import ExtendibilityPaper.Geometry.OneSidedPositivePart
import ExtendibilityPaper.Geometry.SmoothDiskEquatorSmoothingLevel

/-!
# Compatible holes at a freely chosen smoothing radius

The radius is independent of the level so that the proved universal
derivative budget can select it before all geometric input. The half-level
and three-halves-level trapping estimates hold uniformly in this radius.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ρ : ℝ) (hρ : 0<ρ)

def compatibleUpperFunctionAtRadius : Ambient d → ℝ :=
  CompatiblePatchFunctions.left (OneSidedPositivePart.cutoff (8*ρ))
    (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.upperPatch i) ρ hρ) (smoothDistance (F.lowerPatch i) ρ hρ)

def compatibleLowerFunctionAtRadius : Ambient d → ℝ :=
  CompatiblePatchFunctions.right (OneSidedPositivePart.cutoff (8*ρ))
    (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.upperPatch i) ρ hρ) (smoothDistance (F.lowerPatch i) ρ hρ)

def compatibleUpperHoleAtRadius (w : ℝ) : Set (Ambient d) :=
  {z | F.compatibleUpperFunctionAtRadius i ρ hρ z≤w}

def compatibleLowerHoleAtRadius (w : ℝ) : Set (Ambient d) :=
  {z | F.compatibleLowerFunctionAtRadius i ρ hρ z≤w}

theorem contDiff_compatibleUpperFunctionAtRadius :
    ContDiff ℝ ∞ (F.compatibleUpperFunctionAtRadius i ρ hρ) :=
  CompatiblePatchFunctions.contDiff_left _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _)

theorem contDiff_compatibleLowerFunctionAtRadius :
    ContDiff ℝ ∞ (F.compatibleLowerFunctionAtRadius i ρ hρ) :=
  CompatiblePatchFunctions.contDiff_right _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _)

theorem max_compatibleFunctionsAtRadius (z : Ambient d) :
    max (F.compatibleUpperFunctionAtRadius i ρ hρ z) (F.compatibleLowerFunctionAtRadius i ρ hρ z)=
      F.smoothedPatchMaximum i ρ hρ z :=
  CompatiblePatchFunctions.max_eq_common _ _ _ _
    (OneSidedPositivePart.cutoff_nonneg (by positivity))
    (fun _ ht => OneSidedPositivePart.cutoff_zero (by positivity) ht) z

theorem compatibleUpperFunctionAtRadius_distance_bounds (z : Ambient d) :
    infDist z (F.upperPatch i)-11*ρ≤F.compatibleUpperFunctionAtRadius i ρ hρ z ∧
      F.compatibleUpperFunctionAtRadius i ρ hρ z ≤ infDist z (F.upperPatch i)+11*ρ := by
  have hh := CompatiblePatchFunctions.left_error_bounds
    (OneSidedPositivePart.cutoff (8*ρ)) (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.upperPatch i) ρ hρ) (smoothDistance (F.lowerPatch i) ρ hρ)
    hρ.le (OneSidedPositivePart.cutoff_error (by positivity)) z
    (smoothDistance_error_le (F.upperPatch i) ρ hρ z)
    (smoothDistance_error_le (F.lowerPatch i) ρ hρ z)
    (show |F.smoothedPatchMaximum i ρ hρ z-
      max (infDist z (F.upperPatch i)) (infDist z (F.lowerPatch i))|≤ρ from
      by simpa only [max_comm] using F.smoothedPatchMaximum_error_le i ρ hρ z)
  rw [show 3*ρ+8*ρ=11*ρ by ring] at hh
  exact hh

theorem compatibleLowerFunctionAtRadius_distance_bounds (z : Ambient d) :
    infDist z (F.lowerPatch i)-11*ρ≤F.compatibleLowerFunctionAtRadius i ρ hρ z ∧
      F.compatibleLowerFunctionAtRadius i ρ hρ z ≤ infDist z (F.lowerPatch i)+11*ρ := by
  have hh := CompatiblePatchFunctions.right_error_bounds
    (OneSidedPositivePart.cutoff (8*ρ)) (F.smoothedPatchMaximum i ρ hρ)
    (smoothDistance (F.upperPatch i) ρ hρ) (smoothDistance (F.lowerPatch i) ρ hρ)
    hρ.le (OneSidedPositivePart.cutoff_error (by positivity)) z
    (smoothDistance_error_le (F.upperPatch i) ρ hρ z)
    (smoothDistance_error_le (F.lowerPatch i) ρ hρ z)
    (show |F.smoothedPatchMaximum i ρ hρ z-
      max (infDist z (F.upperPatch i)) (infDist z (F.lowerPatch i))|≤ρ from
      by simpa only [max_comm] using F.smoothedPatchMaximum_error_le i ρ hρ z)
  rw [show 3*ρ+8*ρ=11*ρ by ring] at hh
  exact hh

variable {w : ℝ} (hw : 0<w) (hρw : ρ≤w/64)

include hw hρw in
theorem half_neighborhood_subset_compatibleUpper_strict :
    cthickening (w/2) (F.upperPatch i) ⊆ {z | F.compatibleUpperFunctionAtRadius i ρ hρ z<w} := by
  intro z hz
  have hd : infDist z (F.upperPatch i)≤w/2 :=
    (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.upperPatch_nonempty i)) (by positivity)).mp hz
  have he := (F.compatibleUpperFunctionAtRadius_distance_bounds i ρ hρ z).2
  change F.compatibleUpperFunctionAtRadius i ρ hρ z<w
  linarith

include hw hρw in
theorem half_neighborhood_subset_compatibleLower_strict :
    cthickening (w/2) (F.lowerPatch i) ⊆ {z | F.compatibleLowerFunctionAtRadius i ρ hρ z<w} := by
  intro z hz
  have hd : infDist z (F.lowerPatch i)≤w/2 :=
    (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.lowerPatch_nonempty i)) (by positivity)).mp hz
  have he := (F.compatibleLowerFunctionAtRadius_distance_bounds i ρ hρ z).2
  change F.compatibleLowerFunctionAtRadius i ρ hρ z<w
  linarith

include hρw in
theorem compatibleUpperHoleAtRadius_subset_three_halves :
    F.compatibleUpperHoleAtRadius i ρ hρ w ⊆ thickening (3*w/2) (F.upperPatch i) := by
  intro z hz
  apply (mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)).mpr
  have he := (F.compatibleUpperFunctionAtRadius_distance_bounds i ρ hρ z).1
  change F.compatibleUpperFunctionAtRadius i ρ hρ z≤w at hz
  linarith

include hρw in
theorem compatibleLowerHoleAtRadius_subset_three_halves :
    F.compatibleLowerHoleAtRadius i ρ hρ w ⊆ thickening (3*w/2) (F.lowerPatch i) := by
  intro z hz
  apply (mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i)).mpr
  have he := (F.compatibleLowerFunctionAtRadius_distance_bounds i ρ hρ z).1
  change F.compatibleLowerFunctionAtRadius i ρ hρ z≤w at hz
  linarith

include hρw in
theorem isCompact_compatibleUpperHoleAtRadius : IsCompact (F.compatibleUpperHoleAtRadius i ρ hρ w) :=
  ((F.isCompact_upperPatch i).cthickening (r := 3*w/2)).of_isClosed_subset
    (isClosed_le (F.contDiff_compatibleUpperFunctionAtRadius i ρ hρ).continuous continuous_const)
    ((F.compatibleUpperHoleAtRadius_subset_three_halves i ρ hρ hρw).trans (thickening_subset_cthickening _ _))

include hρw in
theorem isCompact_compatibleLowerHoleAtRadius : IsCompact (F.compatibleLowerHoleAtRadius i ρ hρ w) :=
  ((F.isCompact_lowerPatch i).cthickening (r := 3*w/2)).of_isClosed_subset
    (isClosed_le (F.contDiff_compatibleLowerFunctionAtRadius i ρ hρ).continuous continuous_const)
    ((F.compatibleLowerHoleAtRadius_subset_three_halves i ρ hρ hρw).trans (thickening_subset_cthickening _ _))

theorem compatible_holesAtRadius_inter (w : ℝ) :
    F.compatibleUpperHoleAtRadius i ρ hρ w ∩ F.compatibleLowerHoleAtRadius i ρ hρ w =
      {z | F.smoothedPatchMaximum i ρ hρ z≤w} := by
  ext z
  change (F.compatibleUpperFunctionAtRadius i ρ hρ z≤w ∧ F.compatibleLowerFunctionAtRadius i ρ hρ z≤w) ↔ _
  rw [← max_le_iff,F.max_compatibleFunctionsAtRadius]
  rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_compatibleUpperFunctionAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_compatibleLowerFunctionAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.max_compatibleFunctionsAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperFunctionAtRadius_distance_bounds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerFunctionAtRadius_distance_bounds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.half_neighborhood_subset_compatibleUpper_strict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.half_neighborhood_subset_compatibleLower_strict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperHoleAtRadius_subset_three_halves,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerHoleAtRadius_subset_three_halves,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_compatibleUpperHoleAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_compatibleLowerHoleAtRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatible_holesAtRadius_inter] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
