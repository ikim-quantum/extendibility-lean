import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffsetOpen
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffsetSmooth
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostBoundaryNonempty

/-!
# The actual compatible host's normal collar chart

The source-valued normal displacement is injective and open on its full
quantitative strip. These proved properties give an open partial homeomorphism
with exactly that strip as source, retaining the original labeled host.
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
local notation "D" => F.RegularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb
local notation "Ψ" => F.regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb
local notation "S" => F.regularCompatibleHostOffsetStrip i htame hΓ ha haR hL hcover hmargin hb
local notation "Φ" => F.regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb

/-- Injectivity on the whole admissible strip, including collisions between copies. -/
theorem regularCompatibleHostInwardOffsetExtension_injOn : InjOn Φ S := by
  intro x hx y hy hxy
  rw [F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb x hx,
    F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb y hy] at hxy
  exact congrArg Subtype.val
    (F.regularCompatibleHostInwardOffset_injective i htame hΓ ha haR hL hcover hmargin hb hxy)

/-- A genuine open partial homeomorphism onto a neighborhood of the boundary. -/
def regularCompatibleHostCollarChart : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) H := by
  letI : Nonempty N := F.nonempty_regularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
  let e := (F.regularCompatibleHostInwardOffsetExtension_injOn i htame hΓ ha haR hL hcover hmargin hb).toPartialEquiv Φ S
  apply OpenPartialHomeomorph.ofContinuousOpenRestrict e
    (F.continuousOn_regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb) ?_
    (F.isOpen_regularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb)
  change IsOpenMap (fun z : D => Φ z.val)
  rw [F.regularCompatibleHostInwardOffsetExtension_restrict i htame hΓ ha haR hL hcover hmargin hb]
  exact F.isOpenMap_regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb

local notation "C" => F.regularCompatibleHostCollarChart i htame hΓ ha haR hL hcover hmargin hb

@[simp] theorem regularCompatibleHostCollarChart_source : (C).source=S := rfl

@[simp] theorem regularCompatibleHostCollarChart_apply (z : N × EuclideanHalfSpace 1) :
    C z=Φ z := rfl

theorem regularCompatibleHostCollarChart_of_mem (z : N × EuclideanHalfSpace 1) (hz : z∈S) :
    C z=Ψ ⟨z,hz⟩ :=
  F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb z hz

/-- The target consists exactly of actual admissible inward offsets. -/
theorem regularCompatibleHostCollarChart_target : (C).target=Set.range Ψ := by
  change Φ '' S=Set.range Ψ
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb x hx).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,F.regularCompatibleHostInwardOffsetExtension_of_mem i htame hΓ ha haR hL hcover hmargin hb x.val x.property⟩

@[simp] theorem regularCompatibleHostCollarChart_zero (x : N) : C (x,0)=x.val :=
  F.regularCompatibleHostInwardOffsetExtension_zero i htame hΓ ha haR hL hcover hmargin hb x

theorem contMDiffOn_regularCompatibleHostCollarChart :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ C (C).source :=
  F.contMDiffOn_regularCompatibleHostInwardOffsetExtension i htame hΓ ha haR hL hcover hmargin hb

theorem regularCompatibleHostCollarChart_normal_formula
    (z : N × EuclideanHalfSpace 1) (hz : z∈(C).source) :
    letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    letI := F.regularCompatibleHostBoundaryChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).map (C z)=
      (F.regularCompatibleHostImmersion i htame hΓ ha haR hL hcover hmargin hb).boundaryMap z.1-
        z.2.val 0 • (F.regularCompatibleHostUnitNormal i htame hΓ ha haR hL hcover hmargin hb).map z.1 :=
  F.regularCompatibleHostInwardOffsetExtension_normal_formula i htame hΓ ha haR hL hcover hmargin hb z hz

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffsetExtension_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCollarChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCollarChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCollarChart_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCollarChart_of_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCollarChart_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCollarChart_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiffOn_regularCompatibleHostCollarChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostCollarChart_normal_formula] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
