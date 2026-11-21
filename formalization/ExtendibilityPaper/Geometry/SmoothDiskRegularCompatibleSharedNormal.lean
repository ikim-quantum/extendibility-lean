import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleCommon
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostTargets
import ExtendibilityPaper.Geometry.SmoothHoledBallBoundary
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Coincident normals at shared boundary occurrences

When the common maximum attains the boundary value and both native
exteriors are present, both actual functions attain that value. Global
ordering makes their derivatives agree there. The outer component has
the same literal radial normal for all three product functions.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

private theorem fderiv_eq_at_contact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hle : ∀ y, f y ≤ g y) (he : f x = g x) : fderiv ℝ f x = fderiv ℝ g x := by
  have hmin : IsLocalMin (fun y => g y-f y) x := by
    apply Filter.Eventually.of_forall
    intro y
    change g x-f x ≤ g y-f y
    rw [he,sub_self]
    exact sub_nonneg.mpr (hle y)
  have hh := hmin.fderiv_eq_zero
  change fderiv ℝ (g-f) x = 0 at hh
  rw [fderiv_sub hg hf] at hh
  exact (sub_eq_zero.mp hh).symm

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {w : ℝ} (hw : 0 < w) {z : Ambient d}

theorem regularCompatible_values_eq_of_common_level
    (hu : w ≤ F.regularCompatibleUpperFunction i w hw z)
    (hl : w ≤ F.regularCompatibleLowerFunction i w hw z)
    (hc : F.regularCompatibleCommonFunction i w hw z = w) :
    F.regularCompatibleUpperFunction i w hw z = w ∧
      F.regularCompatibleLowerFunction i w hw z = w := by
  have hm := F.max_regularCompatibleFunctions i w hw z
  rw [hc] at hm
  exact ⟨le_antisymm ((le_max_left _ _).trans_eq hm) hu,
    le_antisymm ((le_max_right _ _).trans_eq hm) hl⟩

theorem fderiv_regularCompatibleUpper_eq_common_at_shared_level
    (hu : w ≤ F.regularCompatibleUpperFunction i w hw z)
    (hl : w ≤ F.regularCompatibleLowerFunction i w hw z)
    (hc : F.regularCompatibleCommonFunction i w hw z = w) :
    fderiv ℝ (F.regularCompatibleUpperFunction i w hw) z =
      fderiv ℝ (F.regularCompatibleCommonFunction i w hw) z := by
  apply fderiv_eq_at_contact
    ((F.contDiff_regularCompatibleUpperFunction i w hw).differentiable (by simp) z)
    ((F.contDiff_regularCompatibleCommonFunction i w hw).differentiable (by simp) z)
  · intro y
    rw [← F.max_regularCompatibleFunctions i w hw y]
    exact le_max_left _ _
  · exact (F.regularCompatible_values_eq_of_common_level i hw hu hl hc).1.trans hc.symm

theorem normal_regularCompatibleUpper_eq_common_at_shared_level
    (hu : w ≤ F.regularCompatibleUpperFunction i w hw z)
    (hl : w ≤ F.regularCompatibleLowerFunction i w hw z)
    (hc : F.regularCompatibleCommonFunction i w hw z = w) :
    SmoothLevel.normal (F.regularCompatibleUpperFunction i w hw) z =
      SmoothLevel.normal (F.regularCompatibleCommonFunction i w hw) z := by
  simp only [SmoothLevel.normal,SmoothLevel.scalarGradient,
    F.fderiv_regularCompatibleUpper_eq_common_at_shared_level i hw hu hl hc]

theorem fderiv_regularCompatibleLower_eq_common_at_shared_level
    (hu : w ≤ F.regularCompatibleUpperFunction i w hw z)
    (hl : w ≤ F.regularCompatibleLowerFunction i w hw z)
    (hc : F.regularCompatibleCommonFunction i w hw z = w) :
    fderiv ℝ (F.regularCompatibleLowerFunction i w hw) z =
      fderiv ℝ (F.regularCompatibleCommonFunction i w hw) z := by
  apply fderiv_eq_at_contact
    ((F.contDiff_regularCompatibleLowerFunction i w hw).differentiable (by simp) z)
    ((F.contDiff_regularCompatibleCommonFunction i w hw).differentiable (by simp) z)
  · intro y
    rw [← F.max_regularCompatibleFunctions i w hw y]
    exact le_max_right _ _
  · exact (F.regularCompatible_values_eq_of_common_level i hw hu hl hc).2.trans hc.symm

theorem normal_regularCompatibleLower_eq_common_at_shared_level
    (hu : w ≤ F.regularCompatibleUpperFunction i w hw z)
    (hl : w ≤ F.regularCompatibleLowerFunction i w hw z)
    (hc : F.regularCompatibleCommonFunction i w hw z = w) :
    SmoothLevel.normal (F.regularCompatibleLowerFunction i w hw) z =
      SmoothLevel.normal (F.regularCompatibleCommonFunction i w hw) z := by
  simp only [SmoothLevel.normal,SmoothLevel.scalarGradient,
    F.fderiv_regularCompatibleLower_eq_common_at_shared_level i hw hu hl hc]

variable {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter L)

include hL hcover in
theorem regularCompatibleLeftNormal_eq_common_of_shared_boundary
    (hu : a/4 ≤ F.regularCompatibleUpperFunction i (a/4) (by positivity) z)
    (hl : a/4 ≤ F.regularCompatibleLowerFunction i (a/4) (by positivity) z)
    (hc : F.regularCompatibleCommonDefiningFunction i a ha L z = 0) :
    SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha L) z =
      SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha L) z := by
  have hz : z ∈ {y | F.regularCompatibleHostCommonFunction i a ha y = a/4} ∪ sphere F.outerBallCenter L := by
    rw [← SmoothHoledBall.zero_level_eq hL]
    exact hc
  rcases hz with hz | hz
  · have he := F.regularCompatible_values_eq_of_common_level i (by positivity : 0<a/4) hu hl hz
    rw [show F.regularCompatibleLeftDefiningFunction i a ha L =
      SmoothHoledBall.definingFunction (F.regularCompatibleUpperFunction i (a/4) (by positivity))
        (a/4) F.outerBallCenter L from rfl,
      show F.regularCompatibleCommonDefiningFunction i a ha L =
      SmoothHoledBall.definingFunction (F.regularCompatibleCommonFunction i (a/4) (by positivity))
        (a/4) F.outerBallCenter L from rfl,
      SmoothHoledBall.normal_inner (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity))
        hL (F.regularCompatibleUpperHole_subset_outerBall i ha hcover) he.1,
      SmoothHoledBall.normal_inner (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity))
        hL (F.regularCompatibleCommonHole_subset_outerBall i ha hcover) hz]
    exact congrArg Neg.neg (F.normal_regularCompatibleUpper_eq_common_at_shared_level
      i (by positivity : 0<a/4) hu hl hz)
  · exact (SmoothHoledBall.normal_outer
      (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
      (F.regularCompatibleUpperHole_subset_outerBall i ha hcover) hz).trans
      (SmoothHoledBall.normal_outer (F.contDiff_regularCompatibleHostCommonFunction i a ha) hL
        (F.regularCompatibleCommonHole_subset_outerBall i ha hcover) hz).symm

include hL hcover in
theorem regularCompatibleRightNormal_eq_common_of_shared_boundary
    (hu : a/4 ≤ F.regularCompatibleUpperFunction i (a/4) (by positivity) z)
    (hl : a/4 ≤ F.regularCompatibleLowerFunction i (a/4) (by positivity) z)
    (hc : F.regularCompatibleCommonDefiningFunction i a ha L z = 0) :
    SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha L) z =
      SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha L) z := by
  have hz : z ∈ {y | F.regularCompatibleHostCommonFunction i a ha y = a/4} ∪ sphere F.outerBallCenter L := by
    rw [← SmoothHoledBall.zero_level_eq hL]
    exact hc
  rcases hz with hz | hz
  · have he := F.regularCompatible_values_eq_of_common_level i (by positivity : 0<a/4) hu hl hz
    rw [show F.regularCompatibleRightDefiningFunction i a ha L =
      SmoothHoledBall.definingFunction (F.regularCompatibleLowerFunction i (a/4) (by positivity))
        (a/4) F.outerBallCenter L from rfl,
      show F.regularCompatibleCommonDefiningFunction i a ha L =
      SmoothHoledBall.definingFunction (F.regularCompatibleCommonFunction i (a/4) (by positivity))
        (a/4) F.outerBallCenter L from rfl,
      SmoothHoledBall.normal_inner (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity))
        hL (F.regularCompatibleLowerHole_subset_outerBall i ha hcover) he.2,
      SmoothHoledBall.normal_inner (F.contDiff_regularCompatibleCommonFunction i (a/4) (by positivity))
        hL (F.regularCompatibleCommonHole_subset_outerBall i ha hcover) hz]
    exact congrArg Neg.neg (F.normal_regularCompatibleLower_eq_common_at_shared_level
      i (by positivity : 0<a/4) hu hl hz)
  · exact (SmoothHoledBall.normal_outer
      (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
      (F.regularCompatibleLowerHole_subset_outerBall i ha hcover) hz).trans
      (SmoothHoledBall.normal_outer (F.contDiff_regularCompatibleHostCommonFunction i a ha) hL
        (F.regularCompatibleCommonHole_subset_outerBall i ha hcover) hz).symm

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_values_eq_of_common_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_regularCompatibleUpper_eq_common_at_shared_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normal_regularCompatibleUpper_eq_common_at_shared_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_regularCompatibleLower_eq_common_at_shared_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normal_regularCompatibleLower_eq_common_at_shared_level,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftNormal_eq_common_of_shared_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightNormal_eq_common_of_shared_boundary] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
