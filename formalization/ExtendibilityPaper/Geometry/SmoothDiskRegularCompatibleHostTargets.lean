import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHost
import ExtendibilityPaper.Geometry.SmoothHoledBall
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Literal regular sublevel targets for the final compatible host

The two native copies and the common exterior use actual smooth product
functions for a ball with a hole. Metric containment separates the outer
sphere from each inner level. Exact set identities retain both boundary
components; actual open partial homeomorphisms preserve physical points.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

def regularCompatibleHostCommonFunction (a : ℝ) (ha : 0<a) : Ambient d → ℝ :=
  F.smoothedPatchMaximum i (CompatibleSmoothingScale.radius (a/4))
    (CompatibleSmoothingScale.radius_pos (by positivity))

theorem contDiff_regularCompatibleHostCommonFunction (a : ℝ) (ha : 0<a) :
    ContDiff ℝ ∞ (F.regularCompatibleHostCommonFunction i a ha) :=
  F.contDiff_smoothedPatchMaximum i _ _

theorem regularCompatible_holes_inter (a : ℝ) (ha : 0<a) :
    F.regularCompatibleUpperHole i (a/4) (by positivity) ∩
      F.regularCompatibleLowerHole i (a/4) (by positivity) =
        {z | F.regularCompatibleHostCommonFunction i a ha z≤a/4} :=
  F.compatible_holesAtRadius_inter i _ _ _

variable {R a : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2)

include htame hΓ haR in
theorem regularCompatible_common_level_regular {z : Ambient d}
    (hz : F.regularCompatibleHostCommonFunction i a ha z=a/4) :
    (1/2 : ℝ)≤‖fderiv ℝ (F.regularCompatibleHostCommonFunction i a ha) z‖ :=
  (F.smoothedPatchMaximum_level_regular i htame (by positivity : 0<a/4)
    (by linarith) _ (CompatibleSmoothingScale.budgets (by positivity : 0<a/4)).1 hΓ hz).1

include htame hΓ haR in
theorem interior_regularCompatible_holes_inter :
    interior (F.regularCompatibleUpperHole i (a/4) (by positivity) ∩
      F.regularCompatibleLowerHole i (a/4) (by positivity)) =
        {z | F.regularCompatibleHostCommonFunction i a ha z<a/4} := by
  rw [F.regularCompatible_holes_inter i a ha]
  apply SmoothLevel.interior_closedSublevel (F.contDiff_regularCompatibleHostCommonFunction i a ha).continuous
  intro z hz he
  have h := F.regularCompatible_common_level_regular i htame hΓ ha haR hz
  rw [he,norm_zero] at h
  norm_num at h

include htame hΓ haR in
/-- The union uses complements of literal interiors, so every retained
inner boundary point remains in the regular common exterior. -/
theorem regularCompatiblePieces_union (X : Set (Ambient d)) :
    F.regularCompatibleLeftPiece i X a ha ∪ F.regularCompatibleRightPiece i X a ha =
      X ∩ {z | a/4≤F.regularCompatibleHostCommonFunction i a ha z} := by
  have hi := F.interior_regularCompatible_holes_inter i htame hΓ ha haR
  rw [interior_inter] at hi
  ext z
  have hz := Set.ext_iff.mp hi z
  simp only [mem_inter_iff,mem_ofPred_eq] at hz
  change (z∈X ∧ z∉interior (F.regularCompatibleUpperHole i (a/4) (by positivity))) ∨
      (z∈X ∧ z∉interior (F.regularCompatibleLowerHole i (a/4) (by positivity))) ↔ _
  constructor
  · rintro (⟨hx,hn⟩ | ⟨hx,hn⟩)
    · exact ⟨hx,le_of_not_gt (fun hh => hn (hz.mpr hh).1)⟩
    · exact ⟨hx,le_of_not_gt (fun hh => hn (hz.mpr hh).2)⟩
  · rintro ⟨hx,hh⟩
    by_cases hu : z∈interior (F.regularCompatibleUpperHole i (a/4) (by positivity))
    · exact Or.inr ⟨hx,fun hl => (not_lt_of_ge hh) (hz.mp ⟨hu,hl⟩)⟩
    · exact Or.inl ⟨hx,hu⟩

include htame hΓ haR in
theorem frontier_regularCompatible_common_exterior :
    frontier {z | a/4≤F.regularCompatibleHostCommonFunction i a ha z} =
      {z | F.regularCompatibleHostCommonFunction i a ha z=a/4} := by
  apply SmoothLevel.frontier_closedSuperlevel (F.contDiff_regularCompatibleHostCommonFunction i a ha).continuous
  intro z hz he
  have h := F.regularCompatible_common_level_regular i htame hΓ ha haR hz
  rw [he,norm_zero] at h
  norm_num at h

section OuterBall
variable {L : ℝ} (hL : 0<L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter L)

include ha hcover in
theorem regularCompatibleUpperHole_subset_outerBall :
    F.regularCompatibleUpperHole i (a/4) (by positivity) ⊆ ball F.outerBallCenter L :=
  (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha).trans
    ((thickening_subset_of_subset _ (F.upperPatch_subset_image i)).trans
      ((thickening_mono (by linarith : 3*a/8≤2*a) _).trans hcover))

include ha hcover in
theorem regularCompatibleLowerHole_subset_outerBall :
    F.regularCompatibleLowerHole i (a/4) (by positivity) ⊆ ball F.outerBallCenter L :=
  (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha).trans
    ((thickening_subset_of_subset _ (F.lowerPatch_subset_image i)).trans
      ((thickening_mono (by linarith : 3*a/8≤2*a) _).trans hcover))

include ha hcover in
theorem regularCompatibleCommonHole_subset_outerBall :
    {z | F.regularCompatibleHostCommonFunction i a ha z≤a/4} ⊆ ball F.outerBallCenter L := by
  rw [← F.regularCompatible_holes_inter i a ha]
  exact inter_subset_left.trans (F.regularCompatibleUpperHole_subset_outerBall i ha hcover)

/-- The exact outer-ball and upper-hole product defining function. -/
def regularCompatibleLeftDefiningFunction (a : ℝ) (ha : 0<a) (L : ℝ) : Ambient d → ℝ :=
  SmoothHoledBall.definingFunction (F.regularCompatibleUpperFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

def regularCompatibleRightDefiningFunction (a : ℝ) (ha : 0<a) (L : ℝ) : Ambient d → ℝ :=
  SmoothHoledBall.definingFunction (F.regularCompatibleLowerFunction i (a/4) (by positivity))
    (a/4) F.outerBallCenter L

def regularCompatibleCommonDefiningFunction (a : ℝ) (ha : 0<a) (L : ℝ) : Ambient d → ℝ :=
  SmoothHoledBall.definingFunction (F.regularCompatibleHostCommonFunction i a ha)
    (a/4) F.outerBallCenter L

theorem contDiff_regularCompatibleLeftDefiningFunction (a : ℝ) (ha : 0<a) (L : ℝ) :
    ContDiff ℝ ∞ (F.regularCompatibleLeftDefiningFunction i a ha L) :=
  SmoothHoledBall.contDiff_definingFunction (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) _ _ _

include htame hΓ haR hL hcover in
theorem regularCompatibleLeftDefiningFunction_regular
    (z : {z | F.regularCompatibleLeftDefiningFunction i a ha L z=0}) :
    0<‖fderiv ℝ (F.regularCompatibleLeftDefiningFunction i a ha L) z.val‖ := by
  apply SmoothHoledBall.norm_fderiv_pos_zero (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleUpperHole_subset_outerBall i ha hcover) _ z
  intro x
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (F.half_le_norm_fderiv_regularCompatibleUpper i htame hΓ (by positivity : 0<a/4)
      (by linarith) x.property)

theorem contDiff_regularCompatibleRightDefiningFunction (a : ℝ) (ha : 0<a) (L : ℝ) :
    ContDiff ℝ ∞ (F.regularCompatibleRightDefiningFunction i a ha L) :=
  SmoothHoledBall.contDiff_definingFunction (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) _ _ _

include htame hΓ haR hL hcover in
theorem regularCompatibleRightDefiningFunction_regular
    (z : {z | F.regularCompatibleRightDefiningFunction i a ha L z=0}) :
    0<‖fderiv ℝ (F.regularCompatibleRightDefiningFunction i a ha L) z.val‖ := by
  apply SmoothHoledBall.norm_fderiv_pos_zero (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)) hL
    (F.regularCompatibleLowerHole_subset_outerBall i ha hcover) _ z
  intro x
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (F.half_le_norm_fderiv_regularCompatibleLower i htame hΓ (by positivity : 0<a/4)
      (by linarith) x.property)

theorem contDiff_regularCompatibleCommonDefiningFunction (a : ℝ) (ha : 0<a) (L : ℝ) :
    ContDiff ℝ ∞ (F.regularCompatibleCommonDefiningFunction i a ha L) :=
  SmoothHoledBall.contDiff_definingFunction (F.contDiff_regularCompatibleHostCommonFunction i a ha) _ _ _

include htame hΓ haR hL hcover in
theorem regularCompatibleCommonDefiningFunction_regular
    (z : {z | F.regularCompatibleCommonDefiningFunction i a ha L z=0}) :
    0<‖fderiv ℝ (F.regularCompatibleCommonDefiningFunction i a ha L) z.val‖ := by
  apply SmoothHoledBall.norm_fderiv_pos_zero (F.contDiff_regularCompatibleHostCommonFunction i a ha) hL
    (F.regularCompatibleCommonHole_subset_outerBall i ha hcover) _ z
  intro x
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (F.regularCompatible_common_level_regular i htame hΓ ha haR x.property)

include htame hΓ haR hL hcover in
theorem regularCompatibleLeftPiece_eq_sublevel :
    F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter L) a ha =
      {z | F.regularCompatibleLeftDefiningFunction i a ha L z≤0} := by
  rw [show F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter L) a ha =
      closedBall F.outerBallCenter L \ interior (F.regularCompatibleUpperHole i (a/4) (by positivity)) from rfl,
    F.interior_regularCompatibleUpperHole i htame hΓ (by positivity : 0<a/4) (by linarith)]
  exact (SmoothHoledBall.sublevel_eq hL
    (F.regularCompatibleUpperHole_subset_outerBall i ha hcover)).symm

include htame hΓ haR hL hcover in
theorem regularCompatibleRightPiece_eq_sublevel :
    F.regularCompatibleRightPiece i (closedBall F.outerBallCenter L) a ha =
      {z | F.regularCompatibleRightDefiningFunction i a ha L z≤0} := by
  rw [show F.regularCompatibleRightPiece i (closedBall F.outerBallCenter L) a ha =
      closedBall F.outerBallCenter L \ interior (F.regularCompatibleLowerHole i (a/4) (by positivity)) from rfl,
    F.interior_regularCompatibleLowerHole i htame hΓ (by positivity : 0<a/4) (by linarith)]
  exact (SmoothHoledBall.sublevel_eq hL
    (F.regularCompatibleLowerHole_subset_outerBall i ha hcover)).symm

include htame hΓ haR hL hcover in
theorem regularCompatiblePieces_union_eq_sublevel :
    F.regularCompatibleLeftPiece i (closedBall F.outerBallCenter L) a ha ∪
      F.regularCompatibleRightPiece i (closedBall F.outerBallCenter L) a ha =
        {z | F.regularCompatibleCommonDefiningFunction i a ha L z≤0} := by
  rw [F.regularCompatiblePieces_union i htame hΓ ha haR]
  rw [show {z | F.regularCompatibleCommonDefiningFunction i a ha L z≤0} =
      closedBall F.outerBallCenter L \ {z | F.regularCompatibleHostCommonFunction i a ha z<a/4} from
    SmoothHoledBall.sublevel_eq hL (F.regularCompatibleCommonHole_subset_outerBall i ha hcover)]
  ext z
  simp only [mem_inter_iff,mem_ofPred_eq,mem_sdiff,not_lt]

variable (hne : (F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter L) a ha).Nonempty)

/-- The actual positive source chart into its literal smooth product sublevel. -/
def regularCompatiblePositiveSublevelChart :
    OpenPartialHomeomorph (F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha)
      {z | F.regularCompatibleLeftDefiningFunction i a ha L z≤0} :=
  (F.regularCompatiblePositiveChart i ha hne).transHomeomorph
    (Homeomorph.setCongr (F.regularCompatibleLeftPiece_eq_sublevel i htame hΓ ha haR hL hcover))

@[simp] theorem regularCompatiblePositiveSublevelChart_source :
    (F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR hL hcover hne).source=
      (F.regularCompatiblePositiveChart i ha hne).source := rfl

theorem regularCompatiblePositiveSublevelChart_physical
    (z : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha)
    (hz : z∈(F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR hL hcover hne).source) :
    (F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR hL hcover hne z).val=
      F.regularCompatibleHostPhysical i _ a ha z :=
  DoubledCompactSource.positiveCopyChart_apply (hne.mono (fun _ h => h.1.1)) hz

/-- The actual negative source chart into its literal smooth product sublevel. -/
def regularCompatibleNegativeSublevelChart :
    OpenPartialHomeomorph (F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha)
      {z | F.regularCompatibleRightDefiningFunction i a ha L z≤0} :=
  (F.regularCompatibleNegativeChart i ha hne).transHomeomorph
    (Homeomorph.setCongr (F.regularCompatibleRightPiece_eq_sublevel i htame hΓ ha haR hL hcover))

@[simp] theorem regularCompatibleNegativeSublevelChart_source :
    (F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR hL hcover hne).source=
      (F.regularCompatibleNegativeChart i ha hne).source := rfl

theorem regularCompatibleNegativeSublevelChart_physical
    (z : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha)
    (hz : z∈(F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR hL hcover hne).source) :
    (F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR hL hcover hne z).val=
      F.regularCompatibleHostPhysical i _ a ha z :=
  DoubledCompactSource.negativeCopyChart_apply (hne.mono (fun _ h => h.1.2)) hz

/-- The actual exterior source chart into its literal smooth product sublevel. -/
def regularCompatibleExteriorSublevelChart :
    OpenPartialHomeomorph (F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha)
      {z | F.regularCompatibleCommonDefiningFunction i a ha L z≤0} :=
  (F.regularCompatibleExteriorChart i isClosed_closedBall ha).transHomeomorph
    (Homeomorph.setCongr (F.regularCompatiblePieces_union_eq_sublevel i htame hΓ ha haR hL hcover))

@[simp] theorem regularCompatibleExteriorSublevelChart_source :
    (F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR hL hcover).source=
      (F.regularCompatibleExteriorChart i isClosed_closedBall ha).source := rfl

@[simp] theorem regularCompatibleExteriorSublevelChart_physical
    (z : F.RegularCompatibleHost i (closedBall F.outerBallCenter L) a ha) :
    (F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR hL hcover z).val=
      F.regularCompatibleHostPhysical i _ a ha z := rfl

/-- The actual three product-sublevel charts cover the original labeled
source, including every outer-sphere point and every retained hole boundary. -/
theorem regularCompatible_sublevelChart_cover :
    (F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR hL hcover).source ∪
      (F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR hL hcover hne).source ∪
      (F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR hL hcover hne).source=univ :=
  F.regularCompatible_threeChart_cover i isClosed_closedBall ha hne

end OuterBall
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCommonFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleHostCommonFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_holes_inter,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_common_level_regular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_regularCompatible_holes_inter,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatiblePieces_union,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.frontier_regularCompatible_common_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperHole_subset_outerBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerHole_subset_outerBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonHole_subset_outerBall,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftDefiningFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightDefiningFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonDefiningFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleLeftDefiningFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftDefiningFunction_regular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleRightDefiningFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightDefiningFunction_regular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleCommonDefiningFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonDefiningFunction_regular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftPiece_eq_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleRightPiece_eq_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatiblePieces_union_eq_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatiblePositiveSublevelChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatiblePositiveSublevelChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatiblePositiveSublevelChart_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleNegativeSublevelChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleNegativeSublevelChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleNegativeSublevelChart_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleExteriorSublevelChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleExteriorSublevelChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleExteriorSublevelChart_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_sublevelChart_cover] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
