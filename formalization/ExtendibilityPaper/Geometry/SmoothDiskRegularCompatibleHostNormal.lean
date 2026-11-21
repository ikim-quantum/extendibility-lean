import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostRegion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostGerms
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface

/-!
# The actual smooth unit normal of the compatible host

The normal is the normalized gradient of the actual selected product
function. The three source charts give local fixed formulas; their ambient
germs agree on the genuine native/exterior overlaps. Smoothness follows
from these formulas, and orthogonality follows by differentiating the actual
local boundary equation. No normal field or compatibility certificate is
assumed.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/2) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth) (hb : 0 ≤ b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "Q" => F.regularCompatibleHostLocalFunction i ha (L+b)
local notation "C" => F.regularCompatibleCommonDefiningFunction i a ha (L+b)
local notation "U" => F.regularCompatibleLeftDefiningFunction i a ha (L+b)
local notation "V" => F.regularCompatibleRightDefiningFunction i a ha (L+b)

local instance boundaryChart : ChartedSpace (Ambient (d-1)) N :=
  F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
local instance boundaryManifold : IsManifold (𝓡 (d-1)) ∞ N :=
  F.regularCompatibleHostBoundary_isManifold i htame hΓ ha haR hL hcover hmargin hb

local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb

include ha hcover hmargin hb in
private theorem hostNormal_outer_cover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by have hd : 0 ≤ depth := (by positivity : 0 ≤ a/256).trans hmargin; linarith))

/-- The explicit, occurrence-sensitive normal value on the actual host boundary. -/
def regularCompatibleHostNormalValue (x : N) : Ambient d :=
  SmoothLevel.normal (Q x.val) (P x.val)

theorem contDiff_regularCompatibleHostLocalFunction (x : H) : ContDiff ℝ ∞ (Q x) := by
  classical
  unfold regularCompatibleHostLocalFunction
  split
  · exact F.contDiff_regularCompatibleCommonDefiningFunction i a ha (L+b)
  · split
    · exact F.contDiff_regularCompatibleLeftDefiningFunction i a ha (L+b)
    · exact F.contDiff_regularCompatibleRightDefiningFunction i a ha (L+b)

theorem regularCompatibleHostBoundary_localFunction_regular (x : N) :
    0 < ‖fderiv ℝ (Q x.val) (P x.val)‖ := by
  classical
  have hz := F.regularCompatibleHostBoundary_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
  by_cases he : P x.val ∉ F.image
  · simp only [regularCompatibleHostLocalFunction, ite_eq_left he] at hz ⊢
    exact F.regularCompatibleCommonDefiningFunction_regular i htame hΓ ha haR (by linarith)
      (F.hostNormal_outer_cover ha hcover hmargin hb) ⟨P x.val,hz⟩
  · by_cases hp : 0 < x.val.val.2
    · simp only [regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_left hp] at hz ⊢
      exact F.regularCompatibleLeftDefiningFunction_regular i htame hΓ ha haR (by linarith)
        (F.hostNormal_outer_cover ha hcover hmargin hb) ⟨P x.val,hz⟩
    · simp only [regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_right hp] at hz ⊢
      exact F.regularCompatibleRightDefiningFunction_regular i htame hΓ ha haR (by linarith)
        (F.hostNormal_outer_cover ha hcover hmargin hb) ⟨P x.val,hz⟩

theorem regularCompatibleHostNormalValue_norm (x : N) :
    ‖F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb x‖ = 1 :=
  SmoothLevel.norm_normal _ (F.regularCompatibleHostBoundary_localFunction_regular i htame hΓ ha haR hL hcover hmargin hb x)

theorem regularCompatibleHostNormalValue_eq_common (x : N) (he : P x.val ∉ F.image) :
    F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb x =
      SmoothLevel.normal C (P x.val) := by
  classical
  simp only [regularCompatibleHostNormalValue, regularCompatibleHostLocalFunction, ite_eq_left he]

theorem regularCompatibleHostNormalValue_eq_left (x : N) (hp : 0 < x.val.val.2) :
    F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb x =
      SmoothLevel.normal U (P x.val) := by
  classical
  by_cases he : P x.val ∉ F.image
  · rw [F.regularCompatibleHostNormalValue_eq_common i htame hΓ ha haR hL hcover hmargin hb x he]
    exact F.regularCompatibleHost_positive_exterior_normal_eq i ha htame hΓ haR (L+b) x.val hp he
  · simp only [regularCompatibleHostNormalValue, regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_left hp]

theorem regularCompatibleHostNormalValue_eq_right (x : N) (hn : x.val.val.2 < 0) :
    F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb x =
      SmoothLevel.normal V (P x.val) := by
  classical
  by_cases he : P x.val ∉ F.image
  · rw [F.regularCompatibleHostNormalValue_eq_common i htame hΓ ha haR hL hcover hmargin hb x he]
    exact F.regularCompatibleHost_negative_exterior_normal_eq i ha htame hΓ haR (L+b) x.val hn he
  · simp only [regularCompatibleHostNormalValue, regularCompatibleHostLocalFunction, ite_eq_right he,
      ite_eq_right (not_lt_of_ge hn.le)]

theorem regularCompatibleHostBoundary_common_zero (x : N) (he : P x.val ∉ F.image) : C (P x.val) = 0 := by
  have hz := F.regularCompatibleHostBoundary_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
  simpa only [regularCompatibleHostLocalFunction, ite_eq_left he] using hz

theorem regularCompatibleHostBoundary_left_zero (x : N) (hp : 0 < x.val.val.2) : U (P x.val) = 0 := by
  classical
  by_cases he : P x.val ∉ F.image
  · rw [← (F.regularCompatibleHost_positive_exterior_germ i ha htame hΓ haR (L+b) x.val hp he).eq_of_nhds]
    exact F.regularCompatibleHostBoundary_common_zero i htame hΓ ha haR hL hcover hmargin hb x he
  · have hz := F.regularCompatibleHostBoundary_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
    simpa only [regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_left hp] using hz

theorem regularCompatibleHostBoundary_right_zero (x : N) (hn : x.val.val.2 < 0) : V (P x.val) = 0 := by
  classical
  by_cases he : P x.val ∉ F.image
  · rw [← (F.regularCompatibleHost_negative_exterior_germ i ha htame hΓ haR (L+b) x.val hn he).eq_of_nhds]
    exact F.regularCompatibleHostBoundary_common_zero i htame hΓ ha haR hL hcover hmargin hb x he
  · have hz := F.regularCompatibleHostBoundary_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
    simpa only [regularCompatibleHostLocalFunction, ite_eq_right he,
      ite_eq_right (not_lt_of_ge hn.le)] using hz

private theorem boundary_three_cases (x : N) : P x.val ∉ F.image ∨ 0 < x.val.val.2 ∨ x.val.val.2 < 0 :=
  DoubledCompactSource.physical_mem_or_height_pos_or_neg
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_subset_exterior i ha) x.val

private theorem boundary_exterior_nhds (x : N) (he : P x.val ∉ F.image) :
    ∀ᶠ y : N in 𝓝 x, P y.val ∉ F.image :=
  ((F.isClosed_image.isOpen_compl).preimage
    ((F.continuous_regularCompatibleHostPhysical i _ a ha).comp continuous_subtype_val)).mem_nhds he

private theorem boundary_positive_nhds (x : N) (hp : 0 < x.val.val.2) :
    ∀ᶠ y : N in 𝓝 x, 0 < y.val.val.2 :=
  (isOpen_lt continuous_const ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val)).mem_nhds hp

private theorem boundary_negative_nhds (x : N) (hn : x.val.val.2 < 0) :
    ∀ᶠ y : N in 𝓝 x, y.val.val.2 < 0 :=
  (isOpen_lt ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val) continuous_const).mem_nhds hn

/-- On a genuine boundary neighborhood the selected normal has the fixed
ambient normalized-gradient formula chosen at the base point. -/
theorem regularCompatibleHostNormalValue_eventuallyEq_local (x : N) :
    F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb =ᶠ[𝓝 x]
      (fun y : N => SmoothLevel.normal (Q x.val) (P y.val)) := by
  classical
  by_cases he : P x.val ∉ F.image
  · simp only [regularCompatibleHostLocalFunction, ite_eq_left he]
    filter_upwards [F.boundary_exterior_nhds i htame hΓ ha haR hL hcover hmargin hb x he] with y hy
    exact F.regularCompatibleHostNormalValue_eq_common i htame hΓ ha haR hL hcover hmargin hb y hy
  · by_cases hp : 0 < x.val.val.2
    · simp only [regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_left hp]
      filter_upwards [F.boundary_positive_nhds i htame hΓ ha haR hL hcover hmargin hb x hp] with y hy
      exact F.regularCompatibleHostNormalValue_eq_left i htame hΓ ha haR hL hcover hmargin hb y hy
    · have hn := (F.boundary_three_cases i htame hΓ ha haR hL hcover hmargin hb x).resolve_left he
      have hn := hn.resolve_left hp
      simp only [regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_right hp]
      filter_upwards [F.boundary_negative_nhds i htame hΓ ha haR hL hcover hmargin hb x hn] with y hy
      exact F.regularCompatibleHostNormalValue_eq_right i htame hΓ ha haR hL hcover hmargin hb y hy

/-- The fixed local defining function actually vanishes on a boundary neighborhood. -/
theorem regularCompatibleHostBoundary_eventually_localFunction_zero (x : N) :
    ∀ᶠ y : N in 𝓝 x, Q x.val (P y.val) = 0 := by
  classical
  by_cases he : P x.val ∉ F.image
  · simp only [regularCompatibleHostLocalFunction, ite_eq_left he]
    filter_upwards [F.boundary_exterior_nhds i htame hΓ ha haR hL hcover hmargin hb x he] with y hy
    exact F.regularCompatibleHostBoundary_common_zero i htame hΓ ha haR hL hcover hmargin hb y hy
  · by_cases hp : 0 < x.val.val.2
    · simp only [regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_left hp]
      filter_upwards [F.boundary_positive_nhds i htame hΓ ha haR hL hcover hmargin hb x hp] with y hy
      exact F.regularCompatibleHostBoundary_left_zero i htame hΓ ha haR hL hcover hmargin hb y hy
    · have hn := ((F.boundary_three_cases i htame hΓ ha haR hL hcover hmargin hb x).resolve_left he).resolve_left hp
      simp only [regularCompatibleHostLocalFunction, ite_eq_right he, ite_eq_right hp]
      filter_upwards [F.boundary_negative_nhds i htame hΓ ha haR hL hcover hmargin hb x hn] with y hy
      exact F.regularCompatibleHostBoundary_right_zero i htame hΓ ha haR hL hcover hmargin hb y hy

/-- Smoothness is derived from the actual fixed local formulas on the open cover. -/
theorem contMDiff_regularCompatibleHostNormalValue :
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞
      (F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb) := by
  intro x
  have hn := SmoothLevel.contDiffAt_normal
    (F.contDiff_regularCompatibleHostLocalFunction i ha (L := L) (b := b) x.val)
    (F.regularCompatibleHostBoundary_localFunction_regular i htame hΓ ha haR hL hcover hmargin hb x)
  have hi : ContMDiffAt (𝓡 (d-1)) (𝓡 d) ∞ (fun y : N => P y.val) x :=
    (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb).contMDiff_boundary_physical x
  have hc : ContMDiffAt (𝓡 (d-1)) (𝓡 d) ∞
      ((SmoothLevel.normal (Q x.val)) ∘ (fun y : N => P y.val)) x :=
    hn.contMDiffAt.comp x hi
  exact hc.congr_of_eventuallyEq
    (F.regularCompatibleHostNormalValue_eventuallyEq_local i htame hΓ ha haR hL hcover hmargin hb x)

/-- Differentiating the true local boundary equation places every boundary
tangent in the derivative kernel of its selected scalar function. -/
theorem regularCompatibleHostBoundary_derivative_kernel (x : N)
    (v : TangentSpace (𝓡 (d-1)) x) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    fderiv ℝ (Q x.val) (P x.val) ((I).boundaryDerivative x v) = 0 := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  have hi := ((I).boundaryMap.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hf := (((F.contDiff_regularCompatibleHostLocalFunction i ha (L := L) (b := b) x.val).differentiable
    (by simp) (P x.val)).hasFDerivAt).hasMFDerivAt
  have hc := (hf.comp x hi).mfderiv
  have he : (Q x.val ∘ (I).boundaryMap) =ᶠ[𝓝 x] (fun _ : N => (0 : ℝ)) :=
    F.regularCompatibleHostBoundary_eventually_localFunction_zero i htame hΓ ha haR hL hcover hmargin hb x
  rw [he.mfderiv_eq, mfderiv_const] at hc
  exact (congrArg (fun D : TangentSpace (𝓡 (d-1)) x →L[ℝ] ℝ => D v) hc).symm

/-- A genuine smooth unit normal of the actual immersed host. -/
def regularCompatibleHostUnitNormal :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (I).UnitNormal := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  exact {
    map := ⟨F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb,
      F.contMDiff_regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb⟩
    norm_one := F.regularCompatibleHostNormalValue_norm i htame hΓ ha haR hL hcover hmargin hb
    orthogonal := by
      intro x v
      rw [real_inner_comm]
      exact SmoothLevel.normal_orthogonal _ _
        (F.regularCompatibleHostBoundary_derivative_kernel i htame hΓ ha haR hL hcover hmargin hb x v) }

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalValue,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_regularCompatibleHostLocalFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_localFunction_regular,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalValue_norm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalValue_eq_common,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalValue_eq_left,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalValue_eq_right,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_common_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_left_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_right_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalValue_eventuallyEq_local,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_eventually_localFunction_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiff_regularCompatibleHostNormalValue,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_derivative_kernel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostUnitNormal] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
