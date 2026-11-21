import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostRegion

/-! The outer sphere as actual shared occurrences of the regular compatible
host's intrinsic boundary. Both native copies agree literally on this sphere.
No normal field or inward collar is assumed in the construction. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- Every outer-sphere point is in the actual common source region. -/
theorem sphere_subset_regularCompatibleSharedRegion {a T : ℝ} (ha : 0 < a)
    (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter T) :
    sphere F.outerBallCenter T ⊆
      F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter T) a ha := by
  apply Set.Subset.trans ?_ (F.shell_subset_compatibleHostSharedRegion i
    (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha)
    (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha)
    (by positivity : 0 < 2*a) (by linarith : 3*a/8 ≤ 2*a))
  intro x hx
  refine ⟨sphere_subset_closedBall hx, ?_⟩
  intro ht
  exact (ne_of_lt (hcover ht)) hx

/-- The canonical outer occurrence has zero auxiliary height. -/
def regularCompatibleOuterOccurrence {a T : ℝ} (ha : 0 < a)
    (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter T)
    (z : sphere F.outerBallCenter T) :
    F.RegularCompatibleHost i (closedBall F.outerBallCenter T) a ha :=
  DoubledCompactSource.shared _ _ _ (fun _ h => h.1.1)
    ⟨z.val, F.sphere_subset_regularCompatibleSharedRegion i ha hcover z.property⟩

@[simp] theorem regularCompatibleOuterOccurrence_val {a T : ℝ} (ha : 0 < a)
    (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter T)
    (z : sphere F.outerBallCenter T) :
    (F.regularCompatibleOuterOccurrence i ha hcover z).val = (z.val,0) :=
  DoubledCompactSource.shared_val _ _ _ _ _

@[simp] theorem regularCompatibleOuterOccurrence_physical {a T : ℝ} (ha : 0 < a)
    (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter T)
    (z : sphere F.outerBallCenter T) :
    F.regularCompatibleHostPhysical i _ a ha
      (F.regularCompatibleOuterOccurrence i ha hcover z) = z.val := rfl

theorem continuous_regularCompatibleOuterOccurrence {a T : ℝ} (ha : 0 < a)
    (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter T) :
    Continuous (F.regularCompatibleOuterOccurrence i ha hcover) := by
  have hc : Continuous (fun z : sphere F.outerBallCenter T =>
      (F.regularCompatibleOuterOccurrence i ha hcover z).val) := by
    simpa only [F.regularCompatibleOuterOccurrence_val] using
      continuous_subtype_val.prodMk (continuous_const (y := (0:ℝ)))
  exact hc.subtype_mk _

/-- This is the same original upper source occurrence. -/
theorem regularCompatibleOuterOccurrence_eq_left {a T : ℝ} (ha : 0 < a)
    (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter T)
    (z : sphere F.outerBallCenter T) :
    F.regularCompatibleOuterOccurrence i ha hcover z =
      DoubledCompactSource.left _ _ _
        ⟨z.val,(F.sphere_subset_regularCompatibleSharedRegion i ha hcover z.property).1.1⟩ := rfl

/-- It is also the same original lower source occurrence, not a new copy. -/
theorem regularCompatibleOuterOccurrence_eq_right {a T : ℝ} (ha : 0 < a)
    (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter T)
    (z : sphere F.outerBallCenter T) :
    F.regularCompatibleOuterOccurrence i ha hcover z =
      DoubledCompactSource.right _ _ _
        ⟨z.val,(F.sphere_subset_regularCompatibleSharedRegion i ha hcover z.property).1.2⟩ :=
  DoubledCompactSource.shared_eq_right _ _ _ _ (fun _ h => h.1.2) _

variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0 < a) (haR : a ≤ R/2) (hL : 0 < L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth) (hb : 0 ≤ b)

include ha hcover hmargin hb in
private theorem outerBoundary_cover :
    thickening (2*a) F.image ⊆ ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

/-- The actual outer-sphere parametrization of the host's intrinsic boundary. -/
def regularCompatibleHostOuterBoundary
    (z : sphere F.outerBallCenter (L+b)) :
    F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb := by
  let x := F.regularCompatibleOuterOccurrence i ha
    (F.outerBoundary_cover ha hcover hmargin hb) z
  refine ⟨x, ?_⟩
  apply (F.regularCompatibleHost_isBoundaryPoint_iff i htame hΓ ha haR hL hcover hmargin hb x).mpr
  have hn : ‖z.val-F.outerBallCenter‖ = L+b := by
    simpa only [mem_sphere,dist_eq_norm] using z.property
  change F.regularCompatibleHostLocalFunction i ha (L+b) x z.val = 0
  unfold regularCompatibleHostLocalFunction
  split_ifs <;>
    simp only [regularCompatibleCommonDefiningFunction,regularCompatibleLeftDefiningFunction,
      regularCompatibleRightDefiningFunction,SmoothHoledBall.definingFunction,hn,sub_self,mul_zero]

@[simp] theorem regularCompatibleHostOuterBoundary_val
    (z : sphere F.outerBallCenter (L+b)) :
    (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z).val =
      F.regularCompatibleOuterOccurrence i ha (F.outerBoundary_cover ha hcover hmargin hb) z := rfl

@[simp] theorem regularCompatibleHostOuterBoundary_physical
    (z : sphere F.outerBallCenter (L+b)) :
    F.regularCompatibleHostPhysical i _ a ha
      (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z).val = z.val := rfl

@[simp] theorem regularCompatibleHostOuterBoundary_inclusion
    (z : sphere F.outerBallCenter (L+b)) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundary.inclusion
      (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z) =
        F.regularCompatibleOuterOccurrence i ha (F.outerBoundary_cover ha hcover hmargin hb) z := rfl

@[simp] theorem regularCompatibleHostOuterBoundary_height
    (z : sphere F.outerBallCenter (L+b)) :
    (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z).val.val.2 = 0 := by
  rw [F.regularCompatibleHostOuterBoundary_val,F.regularCompatibleOuterOccurrence_val]

theorem continuous_regularCompatibleHostOuterBoundary :
    Continuous (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb) :=
  (F.continuous_regularCompatibleOuterOccurrence i ha
    (F.outerBoundary_cover ha hcover hmargin hb)).subtype_mk _

theorem regularCompatibleHostOuterBoundary_injective :
    Function.Injective (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun p : F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb =>
    F.regularCompatibleHostPhysical i _ a ha p.val) h

theorem regularCompatibleHostOuterBoundary_isClosedEmbedding :
    IsClosedEmbedding (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb) :=
  (F.continuous_regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb).isClosedEmbedding
    (F.regularCompatibleHostOuterBoundary_injective i htame hΓ ha haR hL hcover hmargin hb)

/-- Literal radius-L domain for the original, zero-buffer host. -/
def regularCompatibleHostOuterBoundaryZero (z : sphere F.outerBallCenter L) :
    F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin (b := 0) le_rfl :=
  F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin le_rfl
    ⟨z.val,by simpa only [add_zero] using z.property⟩

@[simp] theorem regularCompatibleHostOuterBoundaryZero_physical
    (z : sphere F.outerBallCenter L) :
    F.regularCompatibleHostPhysical i _ a ha
      (F.regularCompatibleHostOuterBoundaryZero i htame hΓ ha haR hL hcover hmargin z).val = z.val := rfl

theorem continuous_regularCompatibleHostOuterBoundaryZero :
    Continuous (F.regularCompatibleHostOuterBoundaryZero i htame hΓ ha haR hL hcover hmargin) :=
  (F.continuous_regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin le_rfl).comp
    (continuous_subtype_val.subtype_mk _)

theorem regularCompatibleHostOuterBoundaryZero_isClosedEmbedding :
    IsClosedEmbedding (F.regularCompatibleHostOuterBoundaryZero i htame hΓ ha haR hL hcover hmargin) := by
  apply (F.continuous_regularCompatibleHostOuterBoundaryZero i htame hΓ ha haR hL hcover hmargin).isClosedEmbedding
  intro x y h
  apply Subtype.ext
  exact congrArg (fun p : F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin (b := 0) le_rfl =>
    F.regularCompatibleHostPhysical i _ a ha p.val) h

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.sphere_subset_regularCompatibleSharedRegion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleOuterOccurrence,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleOuterOccurrence_eq_left,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleOuterOccurrence_eq_right,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundary,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundary_inclusion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostOuterBoundary,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundary_isClosedEmbedding,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundaryZero,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostOuterBoundaryZero,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOuterBoundaryZero_isClosedEmbedding] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
