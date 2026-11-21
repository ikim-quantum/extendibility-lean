import ExtendibilityPaper.Geometry.CompatiblePatchFunctions
import ExtendibilityPaper.Geometry.OneSidedPositivePart
import ExtendibilityPaper.Geometry.SmoothDiskEquatorSmoothingLevel

/-!
# Actual compatible hemisphere-hole functions

The same common smoothed maximum is used for both holes. Opposite smooth
positive-part corrections retain the individual patches while making the
maximum exactly the common equator function. All metric inclusions below
are derived for these specific functions. Individual-hole regularity and
the global annular deformation remain separate obligations.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (a : ℝ) (ha : 0<a)

def compatibleUpperFunction : Ambient d → ℝ :=
  CompatiblePatchFunctions.left (OneSidedPositivePart.cutoff (a/512))
    (F.smoothedPatchMaximum i (a/4096) (by positivity))
    (smoothDistance (F.upperPatch i) (a/4096) (by positivity))
    (smoothDistance (F.lowerPatch i) (a/4096) (by positivity))

def compatibleLowerFunction : Ambient d → ℝ :=
  CompatiblePatchFunctions.right (OneSidedPositivePart.cutoff (a/512))
    (F.smoothedPatchMaximum i (a/4096) (by positivity))
    (smoothDistance (F.upperPatch i) (a/4096) (by positivity))
    (smoothDistance (F.lowerPatch i) (a/4096) (by positivity))

def compatibleUpperHole : Set (Ambient d) := {z | F.compatibleUpperFunction i a ha z≤a/4}
def compatibleLowerHole : Set (Ambient d) := {z | F.compatibleLowerFunction i a ha z≤a/4}

theorem contDiff_compatibleUpperFunction : ContDiff ℝ ∞ (F.compatibleUpperFunction i a ha) :=
  CompatiblePatchFunctions.contDiff_left _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _)

theorem contDiff_compatibleLowerFunction : ContDiff ℝ ∞ (F.compatibleLowerFunction i a ha) :=
  CompatiblePatchFunctions.contDiff_right _ _ _ _ (OneSidedPositivePart.contDiff_cutoff _)
    (F.contDiff_smoothedPatchMaximum i _ _) (contDiff_smoothDistance _ _ _) (contDiff_smoothDistance _ _ _)

theorem max_compatibleFunctions (z : Ambient d) :
    max (F.compatibleUpperFunction i a ha z) (F.compatibleLowerFunction i a ha z)=
      F.smoothedPatchMaximum i (a/4096) (by positivity) z :=
  CompatiblePatchFunctions.max_eq_common _ _ _ _
    (OneSidedPositivePart.cutoff_nonneg (by positivity))
    (fun _ ht => OneSidedPositivePart.cutoff_zero (by positivity) ht) z

theorem compatibleUpperFunction_distance_bounds (z : Ambient d) :
    infDist z (F.upperPatch i)-11*a/4096≤F.compatibleUpperFunction i a ha z ∧
      F.compatibleUpperFunction i a ha z ≤ infDist z (F.upperPatch i)+11*a/4096 := by
  have hh := CompatiblePatchFunctions.left_error_bounds
    (OneSidedPositivePart.cutoff (a/512))
    (F.smoothedPatchMaximum i (a/4096) (by positivity))
    (smoothDistance (F.upperPatch i) (a/4096) (by positivity))
    (smoothDistance (F.lowerPatch i) (a/4096) (by positivity))
    (by positivity : 0≤a/4096) (OneSidedPositivePart.cutoff_error (by positivity)) z
    (smoothDistance_error_le (F.upperPatch i) _ _ z)
    (smoothDistance_error_le (F.lowerPatch i) _ _ z)
    (show |F.smoothedPatchMaximum i (a/4096) (by positivity) z-
      max (infDist z (F.upperPatch i)) (infDist z (F.lowerPatch i))|≤a/4096 from
      by simpa only [max_comm] using F.smoothedPatchMaximum_error_le i (a/4096) (by positivity) z)
  rw [show 3*(a/4096)+a/512=11*a/4096 by ring] at hh
  exact hh

theorem compatibleLowerFunction_distance_bounds (z : Ambient d) :
    infDist z (F.lowerPatch i)-11*a/4096≤F.compatibleLowerFunction i a ha z ∧
      F.compatibleLowerFunction i a ha z ≤ infDist z (F.lowerPatch i)+11*a/4096 := by
  have hh := CompatiblePatchFunctions.right_error_bounds
    (OneSidedPositivePart.cutoff (a/512))
    (F.smoothedPatchMaximum i (a/4096) (by positivity))
    (smoothDistance (F.upperPatch i) (a/4096) (by positivity))
    (smoothDistance (F.lowerPatch i) (a/4096) (by positivity))
    (by positivity : 0≤a/4096) (OneSidedPositivePart.cutoff_error (by positivity)) z
    (smoothDistance_error_le (F.upperPatch i) _ _ z)
    (smoothDistance_error_le (F.lowerPatch i) _ _ z)
    (show |F.smoothedPatchMaximum i (a/4096) (by positivity) z-
      max (infDist z (F.upperPatch i)) (infDist z (F.lowerPatch i))|≤a/4096 from
      by simpa only [max_comm] using F.smoothedPatchMaximum_error_le i (a/4096) (by positivity) z)
  rw [show 3*(a/4096)+a/512=11*a/4096 by ring] at hh
  exact hh

/-- A full closed eighth-neighborhood lies strictly inside the new hole. -/
theorem eighth_neighborhood_subset_compatibleUpper_strict :
    cthickening (a/8) (F.upperPatch i) ⊆ {z | F.compatibleUpperFunction i a ha z<a/4} := by
  intro z hz
  have hd : infDist z (F.upperPatch i)≤a/8 :=
    (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.upperPatch_nonempty i)) (by positivity)).mp hz
  have he := (F.compatibleUpperFunction_distance_bounds i a ha z).2
  change F.compatibleUpperFunction i a ha z<a/4
  linarith

theorem eighth_neighborhood_subset_compatibleLower_strict :
    cthickening (a/8) (F.lowerPatch i) ⊆ {z | F.compatibleLowerFunction i a ha z<a/4} := by
  intro z hz
  have hd : infDist z (F.lowerPatch i)≤a/8 :=
    (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.lowerPatch_nonempty i)) (by positivity)).mp hz
  have he := (F.compatibleLowerFunction_distance_bounds i a ha z).2
  change F.compatibleLowerFunction i a ha z<a/4
  linarith

theorem compatibleUpperHole_subset_three_eighths :
    F.compatibleUpperHole i a ha ⊆ thickening (3*a/8) (F.upperPatch i) := by
  intro z hz
  apply (mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)).mpr
  have he := (F.compatibleUpperFunction_distance_bounds i a ha z).1
  change F.compatibleUpperFunction i a ha z≤a/4 at hz
  linarith

theorem compatibleLowerHole_subset_three_eighths :
    F.compatibleLowerHole i a ha ⊆ thickening (3*a/8) (F.lowerPatch i) := by
  intro z hz
  apply (mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i)).mpr
  have he := (F.compatibleLowerFunction_distance_bounds i a ha z).1
  change F.compatibleLowerFunction i a ha z≤a/4 at hz
  linarith

theorem isCompact_compatibleUpperHole : IsCompact (F.compatibleUpperHole i a ha) :=
  ((F.isCompact_upperPatch i).cthickening (r := 3*a/8)).of_isClosed_subset
    (isClosed_le (F.contDiff_compatibleUpperFunction i a ha).continuous continuous_const)
    ((F.compatibleUpperHole_subset_three_eighths i a ha).trans (thickening_subset_cthickening _ _))

theorem isCompact_compatibleLowerHole : IsCompact (F.compatibleLowerHole i a ha) :=
  ((F.isCompact_lowerPatch i).cthickening (r := 3*a/8)).of_isClosed_subset
    (isClosed_le (F.contDiff_compatibleLowerFunction i a ha).continuous continuous_const)
    ((F.compatibleLowerHole_subset_three_eighths i a ha).trans (thickening_subset_cthickening _ _))

/-- The actual closed exteriors have one common smooth union everywhere. -/
theorem compatible_exteriors_union :
    {z | a/4≤F.compatibleUpperFunction i a ha z} ∪
      {z | a/4≤F.compatibleLowerFunction i a ha z} =
      {z | a/4≤F.smoothedPatchMaximum i (a/4096) (by positivity) z} := by
  ext z
  change (a/4≤F.compatibleUpperFunction i a ha z ∨ a/4≤F.compatibleLowerFunction i a ha z) ↔ _
  rw [← le_max_iff,F.max_compatibleFunctions]
  rfl

theorem compatible_holes_inter : F.compatibleUpperHole i a ha ∩ F.compatibleLowerHole i a ha =
    {z | F.smoothedPatchMaximum i (a/4096) (by positivity) z≤a/4} := by
  ext z
  change (F.compatibleUpperFunction i a ha z≤a/4 ∧ F.compatibleLowerFunction i a ha z≤a/4) ↔ _
  rw [← max_le_iff,F.max_compatibleFunctions]
  rfl

/-- Uniform regularity of the COMMON seam level follows from actual reach. -/
theorem compatible_common_level_regular {R : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (haR : a≤R/2) {z : Ambient d}
    (hz : F.smoothedPatchMaximum i (a/4096) (by positivity) z=a/4) :
    (1/2 : ℝ)≤‖fderiv ℝ (F.smoothedPatchMaximum i (a/4096) (by positivity)) z‖ ∧
      ‖SmoothLevel.normal (F.smoothedPatchMaximum i (a/4096) (by positivity)) z‖=1 ∧
      ‖fderiv ℝ (SmoothLevel.normal (F.smoothedPatchMaximum i (a/4096) (by positivity))) z‖≤128/a := by
  have hh := F.smoothedPatchMaximum_level_regular i htame (by positivity : 0<a/4)
    (by linarith : a/4≤R/8) (by positivity : 0<a/4096) (by linarith : a/4096≤(a/4)/64) hΓ hz
  rw [show (32:ℝ)/(a/4)=128/a by field_simp; ring] at hh
  exact hh

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_compatibleUpperFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_compatibleLowerFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.max_compatibleFunctions,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperFunction_distance_bounds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerFunction_distance_bounds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_compatibleUpper_strict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eighth_neighborhood_subset_compatibleLower_strict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleUpperHole_subset_three_eighths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleLowerHole_subset_three_eighths,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_compatibleUpperHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_compatibleLowerHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatible_exteriors_union,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatible_holes_inter,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatible_common_level_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
