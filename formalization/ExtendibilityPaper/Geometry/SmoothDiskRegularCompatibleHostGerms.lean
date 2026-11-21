import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostTargets
import ExtendibilityPaper.Geometry.SmoothLevelGerm

/-!
# Actual ambient germ agreement on compatible-host chart overlaps

An unshared left point in the exterior is absent from the right piece.
The lower function is therefore strictly below the level while the upper
function is at least the level. The exact common maximum agrees with the
upper function on a whole ambient neighborhood; the right case is symmetric.
The product defining functions, their derivatives, and their normalized
normals and normal derivatives consequently agree on the actual source
chart overlaps. No normal-identification premise is introduced.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry

namespace DoubledCompactSource
variable {E : Type*} [MetricSpace E] {A B G : Set E}

/-- Nonzero source height excludes the shared set without any nonemptiness premise. -/
theorem physical_not_mem_shared_of_height_ne_zero (z : Source A B G) (hz : z.val.2 ≠ 0) :
    physical A B G z ∉ G := by
  intro hG
  rcases height_eq_or z with he | he
  · exact hz (he.trans (infDist_zero_of_mem hG))
  · exact hz (by simpa only [infDist_zero_of_mem hG, neg_zero] using he)

end DoubledCompactSource

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0 < a)

/-- The common function is the exact maximum of the two actual corrected functions. -/
theorem max_regularCompatibleHost_functions (z : Ambient d) :
    max (F.regularCompatibleUpperFunction i (a/4) (by positivity) z)
      (F.regularCompatibleLowerFunction i (a/4) (by positivity) z) =
      F.regularCompatibleHostCommonFunction i a ha z :=
  F.max_compatibleFunctionsAtRadius i _ _ z

theorem regularCompatibleHostCommon_eventuallyEq_upper_of_lt {z : Ambient d}
    (hlt : F.regularCompatibleLowerFunction i (a/4) (by positivity) z <
      F.regularCompatibleUpperFunction i (a/4) (by positivity) z) :
    F.regularCompatibleHostCommonFunction i a ha =ᶠ[𝓝 z]
      F.regularCompatibleUpperFunction i (a/4) (by positivity) := by
  have he := (isOpen_lt (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)).continuous
    (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)).continuous).mem_nhds hlt
  filter_upwards [he] with y hy
  exact (F.max_regularCompatibleHost_functions i ha y).symm.trans (max_eq_left hy.le)

theorem regularCompatibleHostCommon_eventuallyEq_lower_of_lt {z : Ambient d}
    (hlt : F.regularCompatibleUpperFunction i (a/4) (by positivity) z <
      F.regularCompatibleLowerFunction i (a/4) (by positivity) z) :
    F.regularCompatibleHostCommonFunction i a ha =ᶠ[𝓝 z]
      F.regularCompatibleLowerFunction i (a/4) (by positivity) := by
  have he := (isOpen_lt (F.contDiff_regularCompatibleUpperFunction i (a/4) (by positivity)).continuous
    (F.contDiff_regularCompatibleLowerFunction i (a/4) (by positivity)).continuous).mem_nhds hlt
  filter_upwards [he] with y hy
  exact (F.max_regularCompatibleHost_functions i ha y).symm.trans (max_eq_right hy.le)

theorem regularCompatibleCommonDefiningFunction_eventuallyEq_left_of_lt (L : ℝ) {z : Ambient d}
    (hlt : F.regularCompatibleLowerFunction i (a/4) (by positivity) z <
      F.regularCompatibleUpperFunction i (a/4) (by positivity) z) :
    F.regularCompatibleCommonDefiningFunction i a ha L =ᶠ[𝓝 z]
      F.regularCompatibleLeftDefiningFunction i a ha L := by
  filter_upwards [F.regularCompatibleHostCommon_eventuallyEq_upper_of_lt i ha hlt] with y hy
  change (_-a/4)*(‖y-F.outerBallCenter‖^2-L^2) = (_-a/4)*(‖y-F.outerBallCenter‖^2-L^2)
  rw [hy]

theorem regularCompatibleCommonDefiningFunction_eventuallyEq_right_of_lt (L : ℝ) {z : Ambient d}
    (hlt : F.regularCompatibleUpperFunction i (a/4) (by positivity) z <
      F.regularCompatibleLowerFunction i (a/4) (by positivity) z) :
    F.regularCompatibleCommonDefiningFunction i a ha L =ᶠ[𝓝 z]
      F.regularCompatibleRightDefiningFunction i a ha L := by
  filter_upwards [F.regularCompatibleHostCommon_eventuallyEq_lower_of_lt i ha hlt] with y hy
  change (_-a/4)*(‖y-F.outerBallCenter‖^2-L^2) = (_-a/4)*(‖y-F.outerBallCenter‖^2-L^2)
  rw [hy]

variable {X : Set (Ambient d)} {R : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (haR : a ≤ R/2)

/-- The physical exterior overlap can only be shared; an unshared left point
therefore cannot belong to the right native piece. -/
theorem regularCompatible_left_exterior_unshared_not_right {z : Ambient d}
    (hz : z ∈ F.regularCompatibleLeftPiece i X a ha)
    (hG : z ∉ F.regularCompatibleSharedRegion i X a ha) (he : z ∉ F.image) :
    z ∉ F.regularCompatibleRightPiece i X a ha := by
  intro hr
  exact hG ⟨⟨hz,hr⟩,fun hi => he (interior_subset hi)⟩

theorem regularCompatible_right_exterior_unshared_not_left {z : Ambient d}
    (hz : z ∈ F.regularCompatibleRightPiece i X a ha)
    (hG : z ∉ F.regularCompatibleSharedRegion i X a ha) (he : z ∉ F.image) :
    z ∉ F.regularCompatibleLeftPiece i X a ha := by
  intro hl
  exact hG ⟨⟨hl,hz⟩,fun hi => he (interior_subset hi)⟩

include htame hΓ haR in
/-- Strict separation of the actual two values at the physical left overlap. -/
theorem regularCompatible_left_exterior_strict_order {z : Ambient d}
    (hz : z ∈ F.regularCompatibleLeftPiece i X a ha)
    (hG : z ∉ F.regularCompatibleSharedRegion i X a ha) (he : z ∉ F.image) :
    F.regularCompatibleLowerFunction i (a/4) (by positivity) z < a/4 ∧
      a/4 ≤ F.regularCompatibleUpperFunction i (a/4) (by positivity) z := by
  have hn := F.regularCompatible_left_exterior_unshared_not_right i ha hz hG he
  have hl : z ∈ interior (F.regularCompatibleLowerHole i (a/4) (by positivity)) := by
    by_contra hh
    exact hn ⟨hz.1,hh⟩
  have hu := hz.2
  rw [F.interior_regularCompatibleLowerHole i htame hΓ (by positivity : 0<a/4) (by linarith)] at hl
  rw [F.interior_regularCompatibleUpperHole i htame hΓ (by positivity : 0<a/4) (by linarith)] at hu
  exact ⟨hl, le_of_not_gt hu⟩

include htame hΓ haR in
theorem regularCompatible_right_exterior_strict_order {z : Ambient d}
    (hz : z ∈ F.regularCompatibleRightPiece i X a ha)
    (hG : z ∉ F.regularCompatibleSharedRegion i X a ha) (he : z ∉ F.image) :
    F.regularCompatibleUpperFunction i (a/4) (by positivity) z < a/4 ∧
      a/4 ≤ F.regularCompatibleLowerFunction i (a/4) (by positivity) z := by
  have hn := F.regularCompatible_right_exterior_unshared_not_left i ha hz hG he
  have hu : z ∈ interior (F.regularCompatibleUpperHole i (a/4) (by positivity)) := by
    by_contra hh
    exact hn ⟨hz.1,hh⟩
  have hl := hz.2
  rw [F.interior_regularCompatibleUpperHole i htame hΓ (by positivity : 0<a/4) (by linarith)] at hu
  rw [F.interior_regularCompatibleLowerHole i htame hΓ (by positivity : 0<a/4) (by linarith)] at hl
  exact ⟨hu, le_of_not_gt hl⟩

include htame hΓ haR in
theorem regularCompatibleCommonDefiningFunction_eventuallyEq_left (L : ℝ) {z : Ambient d}
    (hz : z ∈ F.regularCompatibleLeftPiece i X a ha)
    (hG : z ∉ F.regularCompatibleSharedRegion i X a ha) (he : z ∉ F.image) :
    F.regularCompatibleCommonDefiningFunction i a ha L =ᶠ[𝓝 z]
      F.regularCompatibleLeftDefiningFunction i a ha L := by
  obtain ⟨hl,hu⟩ := F.regularCompatible_left_exterior_strict_order i ha htame hΓ haR hz hG he
  exact F.regularCompatibleCommonDefiningFunction_eventuallyEq_left_of_lt i ha L (hl.trans_le hu)

include htame hΓ haR in
theorem regularCompatibleCommonDefiningFunction_eventuallyEq_right (L : ℝ) {z : Ambient d}
    (hz : z ∈ F.regularCompatibleRightPiece i X a ha)
    (hG : z ∉ F.regularCompatibleSharedRegion i X a ha) (he : z ∉ F.image) :
    F.regularCompatibleCommonDefiningFunction i a ha L =ᶠ[𝓝 z]
      F.regularCompatibleRightDefiningFunction i a ha L := by
  obtain ⟨hu,hl⟩ := F.regularCompatible_right_exterior_strict_order i ha htame hΓ haR hz hG he
  exact F.regularCompatibleCommonDefiningFunction_eventuallyEq_right_of_lt i ha L (hu.trans_le hl)

include htame hΓ haR in
/-- The actual positive/exterior source-chart overlap supplies every germ premise. -/
theorem regularCompatibleHost_positive_exterior_germ (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : 0 < x.val.2)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    F.regularCompatibleCommonDefiningFunction i a ha L =ᶠ[𝓝 (F.regularCompatibleHostPhysical i X a ha x)]
      F.regularCompatibleLeftDefiningFunction i a ha L :=
  F.regularCompatibleCommonDefiningFunction_eventuallyEq_left i ha htame hΓ haR L
    (DoubledCompactSource.physical_mem_left_of_height_pos x hx)
    (DoubledCompactSource.physical_not_mem_shared_of_height_ne_zero x hx.ne') he

include htame hΓ haR in
theorem regularCompatibleHost_negative_exterior_germ (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : x.val.2 < 0)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    F.regularCompatibleCommonDefiningFunction i a ha L =ᶠ[𝓝 (F.regularCompatibleHostPhysical i X a ha x)]
      F.regularCompatibleRightDefiningFunction i a ha L :=
  F.regularCompatibleCommonDefiningFunction_eventuallyEq_right i ha htame hΓ haR L
    (DoubledCompactSource.physical_mem_right_of_height_neg x hx)
    (DoubledCompactSource.physical_not_mem_shared_of_height_ne_zero x hx.ne) he

include htame hΓ haR in
theorem regularCompatibleHost_positive_exterior_fderiv_eq (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : 0 < x.val.2)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    fderiv ℝ (F.regularCompatibleCommonDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) =
      fderiv ℝ (F.regularCompatibleLeftDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) :=
  (F.regularCompatibleHost_positive_exterior_germ i ha htame hΓ haR L x hx he).fderiv_eq

include htame hΓ haR in
theorem regularCompatibleHost_positive_exterior_normal_eq (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : 0 < x.val.2)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) =
      SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) :=
  SmoothLevel.normal_eq_of_eventuallyEq
    (F.regularCompatibleHost_positive_exterior_germ i ha htame hΓ haR L x hx he)

include htame hΓ haR in
theorem regularCompatibleHost_positive_exterior_fderiv_normal_eq (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : 0 < x.val.2)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    fderiv ℝ (SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha L)) (F.regularCompatibleHostPhysical i X a ha x) =
      fderiv ℝ (SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha L)) (F.regularCompatibleHostPhysical i X a ha x) :=
  SmoothLevel.fderiv_normal_eq_of_eventuallyEq
    (F.regularCompatibleHost_positive_exterior_germ i ha htame hΓ haR L x hx he)

include htame hΓ haR in
theorem regularCompatibleHost_negative_exterior_fderiv_eq (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : x.val.2 < 0)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    fderiv ℝ (F.regularCompatibleCommonDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) =
      fderiv ℝ (F.regularCompatibleRightDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) :=
  (F.regularCompatibleHost_negative_exterior_germ i ha htame hΓ haR L x hx he).fderiv_eq

include htame hΓ haR in
theorem regularCompatibleHost_negative_exterior_normal_eq (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : x.val.2 < 0)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) =
      SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha L) (F.regularCompatibleHostPhysical i X a ha x) :=
  SmoothLevel.normal_eq_of_eventuallyEq
    (F.regularCompatibleHost_negative_exterior_germ i ha htame hΓ haR L x hx he)

include htame hΓ haR in
theorem regularCompatibleHost_negative_exterior_fderiv_normal_eq (L : ℝ)
    (x : F.RegularCompatibleHost i X a ha) (hx : x.val.2 < 0)
    (he : F.regularCompatibleHostPhysical i X a ha x ∉ F.image) :
    fderiv ℝ (SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha L)) (F.regularCompatibleHostPhysical i X a ha x) =
      fderiv ℝ (SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha L)) (F.regularCompatibleHostPhysical i X a ha x) :=
  SmoothLevel.fderiv_normal_eq_of_eventuallyEq
    (F.regularCompatibleHost_negative_exterior_germ i ha htame hΓ haR L x hx he)

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_not_mem_shared_of_height_ne_zero,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.max_regularCompatibleHost_functions,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCommon_eventuallyEq_upper_of_lt,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCommon_eventuallyEq_lower_of_lt,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonDefiningFunction_eventuallyEq_left_of_lt,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonDefiningFunction_eventuallyEq_right_of_lt,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_left_exterior_unshared_not_right,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_right_exterior_unshared_not_left,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_left_exterior_strict_order,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatible_right_exterior_strict_order,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonDefiningFunction_eventuallyEq_left,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleCommonDefiningFunction_eventuallyEq_right,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_positive_exterior_germ,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_negative_exterior_germ,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_positive_exterior_fderiv_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_positive_exterior_normal_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_positive_exterior_fderiv_normal_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_negative_exterior_fderiv_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_negative_exterior_normal_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_negative_exterior_fderiv_normal_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
