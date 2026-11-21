import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostClampLift
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOuterNormal
import ExtendibilityPaper.Geometry.RadialBallCompletionCoordinates

/-! The enlarged native carrier embeds into the actual working completion of
the original host. The clamp retains each native occurrence and its signed
excess radius retains the outward displacement. Only the outer-sphere part
of the attached collar is used; inner attached collars are not identified
with the enlarged carrier.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b w : ℝ} (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b) (hw : 0≤w)

local notation "f" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "ν" => F.regularCompatibleHostUnitNormal i htame hΓ ha haR hL hcover hmargin hb
local notation "M₊" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b+w)) a ha
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b+w)) a ha

include ha hcover hmargin hb in
private theorem completion_outer_cover :
    thickening (2*a) F.image ⊆ ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

private theorem completion_physical_mem (x : M₊) : dist (P x) F.outerBallCenter≤L+b+w := by
  rcases DoubledCompactSource.exists_copy x with ⟨z,rfl⟩ | ⟨z,rfl⟩ <;> exact z.property.1

/-- The actual occurrence-preserving map to the original host completion. -/
def regularCompatibleHostIntoCompletion (x : M₊) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    WorkingCollar.Completion (f).boundary w := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let hpos : 0<L+b := by linarith
  let hc := F.completion_outer_cover ha hcover hmargin hb
  let y := F.regularCompatibleHostClampLift i ha hpos hc x
  refine ⟨(y,radialBallDepth F.outerBallCenter (L+b) (P x)),?_⟩
  by_cases hx : dist (P x) F.outerBallCenter≤L+b
  · exact Or.inl (min_eq_left (by linarith))
  · refine Or.inr ⟨?_,radialBallDepth_mem hw (F.completion_physical_mem i ha x)⟩
    let z : sphere F.outerBallCenter (L+b) :=
      ⟨radialBallClamp F.outerBallCenter (L+b) (P x),
        radialBallClamp_mem_sphere F.outerBallCenter hpos (le_of_not_ge hx)⟩
    refine ⟨F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z,?_⟩
    exact (F.regularCompatibleHostClampLift_eq_outerOccurrence i ha hpos hc
      (by linarith) x (le_of_not_ge hx)).symm

theorem continuous_regularCompatibleHostIntoCompletion :
    Continuous (F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw) := by
  have hP : Continuous P := continuous_fst.comp continuous_subtype_val
  exact ((F.continuous_regularCompatibleHostClampLift i ha (by linarith : 0<L+b)
    (F.completion_outer_cover ha hcover hmargin hb) (by linarith)).prodMk
    ((continuous_radialBallDepth F.outerBallCenter (L+b)).comp hP)).subtype_mk _

/-- The physical extension equals the original physical point, even on the
new outer shell. -/
theorem regularCompatibleHostIntoCompletion_physical (x : M₊) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    WorkingCollar.extendedMap f ν w
      (F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw x)=P x := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let hpos : 0<L+b := by linarith
  let hc := F.completion_outer_cover ha hcover hmargin hb
  by_cases hx : dist (P x) F.outerBallCenter≤L+b
  · have he : F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw x =
        WorkingCollar.original (f).boundary w (F.regularCompatibleHostClampLift i ha hpos hc x) := by
      apply Subtype.ext
      exact Prod.ext rfl (min_eq_left (by linarith))
    rw [he,WorkingCollar.extendedMap_original]
    change F.regularCompatibleHostPhysical i _ a ha
      (F.regularCompatibleHostClampLift i ha hpos hc x)=P x
    rw [F.regularCompatibleHostClampLift_physical i ha hpos hc (by linarith)]
    exact radialBallClamp_eq_self F.outerBallCenter hpos hx
  · let z : sphere F.outerBallCenter (L+b) :=
      ⟨radialBallClamp F.outerBallCenter (L+b) (P x),
        radialBallClamp_mem_sphere F.outerBallCenter hpos (le_of_not_ge hx)⟩
    let t : Icc (-w) 0 := ⟨radialBallDepth F.outerBallCenter (L+b) (P x),
      radialBallDepth_mem hw (F.completion_physical_mem i ha x)⟩
    have he : F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw x =
        WorkingCollar.outer (f).boundary w
          (F.regularCompatibleHostOuterBoundary i htame hΓ ha haR hL hcover hmargin hb z,t) := by
      apply Subtype.ext
      exact Prod.ext (F.regularCompatibleHostClampLift_eq_outerOccurrence i ha hpos hc
        (by linarith) x (le_of_not_ge hx)) rfl
    rw [he,F.regularCompatibleHostOuterBoundary_extendedMap i htame hΓ ha haR hL hcover hmargin hb]
    exact radialBallClamp_depth_reconstruct F.outerBallCenter hpos (P x)

/-- Distinct source occurrences stay distinct. Physical reconstruction is
combined with injectivity inside each physical fiber of the native clamp. -/
theorem regularCompatibleHostIntoCompletion_injective :
    Function.Injective (F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw) := by
  intro x y h
  have hp : P x=P y := by
    rw [←F.regularCompatibleHostIntoCompletion_physical i htame hΓ ha haR hL hcover hmargin hb hw x,
      ←F.regularCompatibleHostIntoCompletion_physical i htame hΓ ha haR hL hcover hmargin hb hw y,h]
  exact F.regularCompatibleHostClampLift_injective_on_physical_fibers i ha
    (by linarith : 0<L+b) (F.completion_outer_cover ha hcover hmargin hb)
    (by linarith) hp (congrArg (fun q => q.val.1) h)

theorem regularCompatibleHostIntoCompletion_isClosedEmbedding :
    IsClosedEmbedding (F.regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw) := by
  letI : CompactSpace M₊ := F.compactSpace_regularCompatibleHost i (isCompact_closedBall _ _) ha
  exact (F.continuous_regularCompatibleHostIntoCompletion i htame hΓ ha haR hL hcover hmargin hb hw).isClosedEmbedding
    (F.regularCompatibleHostIntoCompletion_injective i htame hΓ ha haR hL hcover hmargin hb hw)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostIntoCompletion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_regularCompatibleHostIntoCompletion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostIntoCompletion_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostIntoCompletion_injective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostIntoCompletion_isClosedEmbedding] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
