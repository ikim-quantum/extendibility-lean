import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostCollarChart
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostCollarInverse
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostCurvature
import ExtendibilityPaper.Geometry.TameParameterSpace

/-!
# Actual tameness of the regular compatible host

The literal labeled host has its constructed smooth atlas, smooth unit
normal, curvature bound, and full inward normal collar with smooth inverse.
They assemble a tame parameter at the same positive dimension-dependent
radius as the upper, lower and common native regions. No collar, atlas,
normal compatibility or tameness conclusion is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "I" => F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb
local notation "ν" => F.regularCompatibleHostUnitNormal i htame hΓ ha haR hL hcover hmargin hb
local notation "C" => F.regularCompatibleHostCollarChart i htame hΓ ha haR hL hcover hmargin hb

/-- The full actual inward collar uses the proved open chart and its proved
smooth inverse, with exactly the compatible tame radius. -/
def regularCompatibleHostNormalCollar :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (I).InnerNormalCollar ν (regularCompatibleTameRadius d a) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  exact {
    chart := C
    source_eq := rfl
    smooth := F.contMDiffOn_regularCompatibleHostCollarChart i htame hΓ ha haR hL hcover hmargin hb
    smooth_symm := F.contMDiffOn_regularCompatibleHostCollarInverse i htame hΓ ha haR hL hcover hmargin hb
      C rfl (fun _ _ => rfl)
    boundary_eq := F.regularCompatibleHostCollarChart_zero i htame hΓ ha haR hL hcover hmargin hb
    normal_formula := F.regularCompatibleHostCollarChart_normal_formula i htame hΓ ha haR hL hcover hmargin hb }

/-- The collar's total forward function is the actual occurrence-preserving
extension, including its harmless boundary fallback outside the strip. -/
@[simp] theorem regularCompatibleHostNormalCollar_chart_apply (z : N × EuclideanHalfSpace 1) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostNormalCollar i htame hΓ ha haR hL hcover hmargin hb).chart z=
      F.regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb z := rfl

/-- The actual compact host determines a genuine tame parameter with the
constructed normal and a witness of the complete smooth collar. -/
def regularCompatibleHostPoint :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    TameParameterSpace.Point (I).boundary (regularCompatibleTameRadius d a) := by
  letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  exact {
    f := I
    boundary_eq := rfl
    normal := ν
    positive := regularCompatibleTameRadius_pos d ha
    curvature := F.regularCompatibleHost_curvatureBound i htame hΓ ha haR hL hcover hmargin hb
    collar_exists := ⟨F.regularCompatibleHostNormalCollar i htame hΓ ha haR hL hcover hmargin hb⟩ }

/-- Tameness is proved for the actual host immersion, not a replacement source. -/
theorem regularCompatibleHost_isTame :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (I).IsTame (regularCompatibleTameRadius d a) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  exact (F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb).isTame

/-- The radius is a positive dimension-only ratio of the original scale. -/
theorem regularCompatibleHost_isTame_ratio :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (I).IsTame (regularCompatibleTameRatio d*a) := by
  let := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  let := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
  rw [← regularCompatibleTameRadius_eq_ratio d ha.le]
  exact F.regularCompatibleHost_isTame i htame hΓ ha haR hL hcover hmargin hb

@[simp] theorem regularCompatibleHostPoint_f :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb).f=I := rfl

/-- The tame parameter retains the literal physical projection of every
source occurrence, including distinct copies with the same physical point. -/
@[simp] theorem regularCompatibleHostPoint_map (x : H) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb).f.map x=
      F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha x := rfl

@[simp] theorem regularCompatibleHostPoint_normal_map (x : N) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostPoint i htame hΓ ha haR hL hcover hmargin hb).normal.map x=
      F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb x := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalCollar,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNormalCollar_chart_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_isTame,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_isTame_ratio,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPoint_f,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPoint_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPoint_normal_map] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
