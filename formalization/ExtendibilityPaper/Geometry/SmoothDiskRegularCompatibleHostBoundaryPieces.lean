import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostRegion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostGerms
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleSharedNormal

/-!
# Native boundary pieces including the shared zero-height seam

Every actual boundary occurrence in the closed positive or negative source
half satisfies the respective native product equation. Its selected normal
is that native product normal. At zero height the actual shared membership,
whole-level inequalities, and exact common maximum supply both equations;
contact derivatives identify the two normals with the common normal.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- Algebraically, shared native exteriors on the common product boundary
lie on both native product boundaries, including the outer-sphere component. -/
theorem regularCompatibleLeftRight_zero_of_shared_boundary {a T : ℝ}
    (ha : 0<a) {z : Ambient d}
    (hu : a/4≤F.regularCompatibleUpperFunction i (a/4) (by positivity) z)
    (hl : a/4≤F.regularCompatibleLowerFunction i (a/4) (by positivity) z)
    (hc : F.regularCompatibleCommonDefiningFunction i a ha T z=0) :
    F.regularCompatibleLeftDefiningFunction i a ha T z=0 ∧
      F.regularCompatibleRightDefiningFunction i a ha T z=0 := by
  change (F.regularCompatibleHostCommonFunction i a ha z-a/4)*
    (‖z-F.outerBallCenter‖^2-T^2)=0 at hc
  change (_-a/4)*(‖z-F.outerBallCenter‖^2-T^2)=0 ∧
    (_-a/4)*(‖z-F.outerBallCenter‖^2-T^2)=0
  rcases mul_eq_zero.mp hc with hc | hc
  · have he := F.regularCompatible_values_eq_of_common_level i
      (by positivity : 0<a/4) hu hl (sub_eq_zero.mp hc)
    simp only [he.1,he.2,sub_self,zero_mul,and_self]
  · simp only [hc,mul_zero,and_self]

variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "Q" => F.regularCompatibleHostLocalFunction i ha (L+b)
local notation "C" => F.regularCompatibleCommonDefiningFunction i a ha (L+b)
local notation "U" => F.regularCompatibleLeftDefiningFunction i a ha (L+b)
local notation "V" => F.regularCompatibleRightDefiningFunction i a ha (L+b)

include ha hcover hmargin hb in
private theorem boundaryPieces_outerCover : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

/-- Zero source height is actual shared membership, in the original source. -/
theorem regularCompatibleHostBoundary_shared_of_height_zero (x : N) (hx : x.val.val.2=0) :
    P x.val∈F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha :=
  DoubledCompactSource.physical_mem_shared_of_height_zero
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) x.val hx

/-- Both native corrected defining functions are at least their boundary
value on the actual shared region. -/
theorem regularCompatibleHostBoundary_shared_value_bounds (x : N)
    (hx : P x.val∈F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha) :
    a/4≤F.regularCompatibleUpperFunction i (a/4) (by positivity) (P x.val) ∧
      a/4≤F.regularCompatibleLowerFunction i (a/4) (by positivity) (P x.val) := by
  have hu := hx.1.1.2
  have hl := hx.1.2.2
  rw [F.interior_regularCompatibleUpperHole i htame hΓ (by positivity : 0<a/4) (by linarith)] at hu
  rw [F.interior_regularCompatibleLowerHole i htame hΓ (by positivity : 0<a/4) (by linarith)] at hl
  exact ⟨le_of_not_gt hu,le_of_not_gt hl⟩

/-- Every exterior boundary occurrence satisfies the common product equation. -/
theorem regularCompatibleHostBoundary_common_zero_of_exterior (x : N) (he : P x.val∉F.image) :
    C (P x.val)=0 := by
  have hz := F.regularCompatibleHostBoundary_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
  simpa only [regularCompatibleHostLocalFunction,ite_eq_left he] using hz

theorem regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior
    (x : N) (he : P x.val∉F.image) :
    SmoothLevel.normal (Q x.val) (P x.val)=SmoothLevel.normal C (P x.val) := by
  classical
  simp only [regularCompatibleHostLocalFunction,ite_eq_left he]

/-- Both native product equations hold at each shared boundary occurrence. -/
theorem regularCompatibleHostBoundary_both_zero_of_shared (x : N)
    (hx : P x.val∈F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha) :
    U (P x.val)=0 ∧ V (P x.val)=0 := by
  obtain ⟨hu,hl⟩ := F.regularCompatibleHostBoundary_shared_value_bounds i htame hΓ ha haR hL hcover hmargin hb x hx
  exact F.regularCompatibleLeftRight_zero_of_shared_boundary i ha hu hl
    (F.regularCompatibleHostBoundary_common_zero_of_exterior i htame hΓ ha haR hL hcover hmargin hb x
      (F.regularCompatibleSharedRegion_subset_exterior i ha hx))

/-- Closed positive height, including the full zero-height seam. -/
theorem regularCompatibleHostBoundary_left_zero_of_nonneg (x : N) (hx : 0≤x.val.val.2) :
    U (P x.val)=0 := by
  classical
  by_cases hp : 0<x.val.val.2
  · by_cases he : P x.val∉F.image
    · rw [← (F.regularCompatibleHost_positive_exterior_germ i ha htame hΓ haR (L+b) x.val hp he).eq_of_nhds]
      exact F.regularCompatibleHostBoundary_common_zero_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he
    · have hz := F.regularCompatibleHostBoundary_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
      simpa only [regularCompatibleHostLocalFunction,ite_eq_right he,ite_eq_left hp] using hz
  · exact (F.regularCompatibleHostBoundary_both_zero_of_shared i htame hΓ ha haR hL hcover hmargin hb x
      (F.regularCompatibleHostBoundary_shared_of_height_zero i htame hΓ ha haR hL hcover hmargin hb x
        (le_antisymm (le_of_not_gt hp) hx))).1

/-- Closed negative height, including the full zero-height seam. -/
theorem regularCompatibleHostBoundary_right_zero_of_nonpos (x : N) (hx : x.val.val.2≤0) :
    V (P x.val)=0 := by
  classical
  rcases hx.lt_or_eq with hn | hn
  · by_cases he : P x.val∉F.image
    · rw [← (F.regularCompatibleHost_negative_exterior_germ i ha htame hΓ haR (L+b) x.val hn he).eq_of_nhds]
      exact F.regularCompatibleHostBoundary_common_zero_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he
    · have hz := F.regularCompatibleHostBoundary_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
      simpa only [regularCompatibleHostLocalFunction,ite_eq_right he,ite_eq_right (not_lt_of_ge hn.le)] using hz
  · exact (F.regularCompatibleHostBoundary_both_zero_of_shared i htame hΓ ha haR hL hcover hmargin hb x
      (F.regularCompatibleHostBoundary_shared_of_height_zero i htame hΓ ha haR hL hcover hmargin hb x hn)).2

/-- The selected normal agrees with the left native product normal on the
whole closed positive half, not only on its open chart source. -/
theorem regularCompatibleHostBoundary_selectedNormal_eq_left_of_nonneg
    (x : N) (hx : 0≤x.val.val.2) :
    SmoothLevel.normal (Q x.val) (P x.val)=SmoothLevel.normal U (P x.val) := by
  classical
  by_cases hp : 0<x.val.val.2
  · by_cases he : P x.val∉F.image
    · rw [F.regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he]
      exact F.regularCompatibleHost_positive_exterior_normal_eq i ha htame hΓ haR (L+b) x.val hp he
    · simp only [regularCompatibleHostLocalFunction,ite_eq_right he,ite_eq_left hp]
  · have hs := F.regularCompatibleHostBoundary_shared_of_height_zero i htame hΓ ha haR hL hcover hmargin hb x
      (le_antisymm (le_of_not_gt hp) hx)
    have he := F.regularCompatibleSharedRegion_subset_exterior i ha hs
    obtain ⟨hu,hl⟩ := F.regularCompatibleHostBoundary_shared_value_bounds i htame hΓ ha haR hL hcover hmargin hb x hs
    rw [F.regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he]
    exact (F.regularCompatibleLeftNormal_eq_common_of_shared_boundary i ha (by linarith)
      (F.boundaryPieces_outerCover ha hcover hmargin hb) hu hl
      (F.regularCompatibleHostBoundary_common_zero_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he)).symm

/-- The symmetric closed negative-half normal identity. -/
theorem regularCompatibleHostBoundary_selectedNormal_eq_right_of_nonpos
    (x : N) (hx : x.val.val.2≤0) :
    SmoothLevel.normal (Q x.val) (P x.val)=SmoothLevel.normal V (P x.val) := by
  classical
  rcases hx.lt_or_eq with hn | hn
  · by_cases he : P x.val∉F.image
    · rw [F.regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he]
      exact F.regularCompatibleHost_negative_exterior_normal_eq i ha htame hΓ haR (L+b) x.val hn he
    · simp only [regularCompatibleHostLocalFunction,ite_eq_right he,ite_eq_right (not_lt_of_ge hn.le)]
  · have hs := F.regularCompatibleHostBoundary_shared_of_height_zero i htame hΓ ha haR hL hcover hmargin hb x hn
    have he := F.regularCompatibleSharedRegion_subset_exterior i ha hs
    obtain ⟨hu,hl⟩ := F.regularCompatibleHostBoundary_shared_value_bounds i htame hΓ ha haR hL hcover hmargin hb x hs
    rw [F.regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he]
    exact (F.regularCompatibleRightNormal_eq_common_of_shared_boundary i ha (by linarith)
      (F.boundaryPieces_outerCover ha hcover hmargin hb) hu hl
      (F.regularCompatibleHostBoundary_common_zero_of_exterior i htame hΓ ha haR hL hcover hmargin hb x he)).symm

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLeftRight_zero_of_shared_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_shared_of_height_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_shared_value_bounds,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_common_zero_of_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_both_zero_of_shared,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_left_zero_of_nonneg,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_right_zero_of_nonpos,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_selectedNormal_eq_left_of_nonneg,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_selectedNormal_eq_right_of_nonpos] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
