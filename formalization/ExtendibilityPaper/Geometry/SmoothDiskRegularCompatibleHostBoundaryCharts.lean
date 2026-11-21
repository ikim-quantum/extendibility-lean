import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostRegion
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostGerms
import ExtendibilityPaper.Geometry.OpenPartialHomeomorphSetRestriction

/-!
# The three actual boundary charts of the compatible host

The source charts restrict to the intrinsic boundary because boundary
membership agrees with the respective scalar product equation throughout
each chart source. A point in the source supplies total-function defaults;
the open source itself is the entire positive, negative, or exterior piece.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

/-- Remove the redundant sublevel membership from its zero-level subtype. -/
def sublevelZeroHomeomorph {E : Type*} [TopologicalSpace E] (f : E → ℝ) :
    {z : {x : E | f x ≤ 0} | f z.val = 0} ≃ₜ {x : E | f x = 0} where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,z.property.le⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Restrict a genuine sublevel chart to its matching intrinsic boundary. -/
def restrictSublevelZero {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (f : E → ℝ) (e : OpenPartialHomeomorph X {z | f z ≤ 0}) (S : Set X)
    (hST : ∀ x ∈ e.source, x ∈ S ↔ f (e x).val = 0)
    (x₀ : S) (hx₀ : x₀.val ∈ e.source) : OpenPartialHomeomorph S {z | f z = 0} :=
  (restrictMatchingSets e S {z | f z.val=0} hST x₀ hx₀).transHomeomorph
    (sublevelZeroHomeomorph f)

@[simp] theorem restrictSublevelZero_source {X E : Type*}
    [TopologicalSpace X] [TopologicalSpace E]
    (f : E → ℝ) (e : OpenPartialHomeomorph X {z | f z ≤ 0}) (S : Set X)
    (hST : ∀ x ∈ e.source, x ∈ S ↔ f (e x).val = 0)
    (x₀ : S) (hx₀ : x₀.val ∈ e.source) :
    (restrictSublevelZero f e S hST x₀ hx₀).source = Subtype.val ⁻¹' e.source := rfl

theorem restrictSublevelZero_apply {X E : Type*}
    [TopologicalSpace X] [TopologicalSpace E]
    (f : E → ℝ) (e : OpenPartialHomeomorph X {z | f z ≤ 0}) (S : Set X)
    (hST : ∀ x ∈ e.source, x ∈ S ↔ f (e x).val = 0)
    (x₀ : S) (hx₀ : x₀.val ∈ e.source) (x : S) (hx : x.val ∈ e.source) :
    (restrictSublevelZero f e S hST x₀ hx₀ x).val = (e x.val).val :=
  congrArg Subtype.val (restrictMatchingSets_apply e S {z | f z.val=0} hST x₀ hx₀ x hx)

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)

local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "S" => ImmersedHalfSpaceAtlas.AtlasData.boundarySet (F.regularCompatibleHostAtlasData i htame hΓ ha haR hL hcover hmargin hb)
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "Q" => F.regularCompatibleHostLocalFunction i ha (L+b)
local notation "C" => F.regularCompatibleCommonDefiningFunction i a ha (L+b)
local notation "U" => F.regularCompatibleLeftDefiningFunction i a ha (L+b)
local notation "V" => F.regularCompatibleRightDefiningFunction i a ha (L+b)

include ha hcover hmargin hb in
private theorem boundaryCharts_outerCover : thickening (2*a) F.image⊆ball F.outerBallCenter (L+b) :=
  hcover.trans (ball_subset_ball (by linarith))

/-- The left equation characterizes the intrinsic boundary at every
positive-height source occurrence, not only at a selected chart center. -/
theorem regularCompatibleHost_mem_boundary_iff_left (x : H) (hx : 0<x.val.2) :
    x∈S ↔ U (P x)=0 := by
  classical
  change (letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (𝓡∂ d).IsBoundaryPoint x) ↔ _
  rw [F.regularCompatibleHost_isBoundaryPoint_iff i htame hΓ ha haR hL hcover hmargin hb x]
  by_cases he : P x∉F.image
  · simp only [regularCompatibleHostLocalFunction,ite_eq_left he]
    rw [(F.regularCompatibleHost_positive_exterior_germ i ha htame hΓ haR (L+b) x hx he).eq_of_nhds]
  · simp only [regularCompatibleHostLocalFunction,ite_eq_right he,ite_eq_left hx]

/-- The symmetric equation on the negative-height source chart. -/
theorem regularCompatibleHost_mem_boundary_iff_right (x : H) (hx : x.val.2<0) :
    x∈S ↔ V (P x)=0 := by
  classical
  change (letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (𝓡∂ d).IsBoundaryPoint x) ↔ _
  rw [F.regularCompatibleHost_isBoundaryPoint_iff i htame hΓ ha haR hL hcover hmargin hb x]
  by_cases he : P x∉F.image
  · simp only [regularCompatibleHostLocalFunction,ite_eq_left he]
    rw [(F.regularCompatibleHost_negative_exterior_germ i ha htame hΓ haR (L+b) x hx he).eq_of_nhds]
  · simp only [regularCompatibleHostLocalFunction,ite_eq_right he,ite_eq_right (not_lt_of_ge hx.le)]

/-- The exterior equation characterizes all intrinsic boundary occurrences
in the exterior chart, including its shared seam. -/
theorem regularCompatibleHost_mem_boundary_iff_common (x : H) (hx : P x∉F.image) :
    x∈S ↔ C (P x)=0 := by
  classical
  change (letI := F.regularCompatibleHostChartedSpace i htame hΓ ha haR hL hcover hmargin hb
    (𝓡∂ d).IsBoundaryPoint x) ↔ _
  rw [F.regularCompatibleHost_isBoundaryPoint_iff i htame hΓ ha haR hL hcover hmargin hb x]
  simp only [regularCompatibleHostLocalFunction,ite_eq_left hx]

/-- The actual positive-height boundary chart into the native left level.
The anchor is used only outside the chart's open source. -/
def regularCompatibleHostPositiveBoundaryChart (x₀ : N) (hx₀ : 0<x₀.val.val.2) :
    OpenPartialHomeomorph N {z | U z=0} :=
  restrictSublevelZero U
    (F.regularCompatiblePositiveSublevelChart i htame hΓ ha haR (by linarith)
      (F.boundaryCharts_outerCover ha hcover hmargin hb)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)) S
    (by
      intro x hx
      rw [F.regularCompatiblePositiveSublevelChart_physical]
      exact F.regularCompatibleHost_mem_boundary_iff_left i htame hΓ ha haR hL hcover hmargin hb x hx
      exact hx)
    x₀ hx₀

/-- The actual negative-height boundary chart into the native right level. -/
def regularCompatibleHostNegativeBoundaryChart (x₀ : N) (hx₀ : x₀.val.val.2<0) :
    OpenPartialHomeomorph N {z | V z=0} :=
  restrictSublevelZero V
    (F.regularCompatibleNegativeSublevelChart i htame hΓ ha haR (by linarith)
      (F.boundaryCharts_outerCover ha hcover hmargin hb)
      (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)) S
    (by
      intro x hx
      rw [F.regularCompatibleNegativeSublevelChart_physical]
      exact F.regularCompatibleHost_mem_boundary_iff_right i htame hΓ ha haR hL hcover hmargin hb x hx
      exact hx)
    x₀ hx₀

/-- The exterior boundary chart into the native common product level. -/
def regularCompatibleHostExteriorBoundaryChart (x₀ : N) (hx₀ : P x₀.val∉F.image) :
    OpenPartialHomeomorph N {z | C z=0} :=
  restrictSublevelZero C
    (F.regularCompatibleExteriorSublevelChart i htame hΓ ha haR (by linarith)
      (F.boundaryCharts_outerCover ha hcover hmargin hb)) S
    (by
      intro x hx
      rw [F.regularCompatibleExteriorSublevelChart_physical]
      exact F.regularCompatibleHost_mem_boundary_iff_common i htame hΓ ha haR hL hcover hmargin hb x hx)
    x₀ hx₀

@[simp] theorem regularCompatibleHostPositiveBoundaryChart_source (x₀ : N) (hx₀ : 0<x₀.val.val.2) :
    (F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).source=
      {x | 0<x.val.val.2} := rfl

@[simp] theorem regularCompatibleHostNegativeBoundaryChart_source (x₀ : N) (hx₀ : x₀.val.val.2<0) :
    (F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).source=
      {x | x.val.val.2<0} := rfl

@[simp] theorem regularCompatibleHostExteriorBoundaryChart_source (x₀ : N) (hx₀ : P x₀.val∉F.image) :
    (F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).source=
      {x | P x.val∉F.image} := rfl

theorem regularCompatibleHostPositiveBoundaryChart_physical (x₀ : N) (hx₀ : 0<x₀.val.val.2)
    (x : N) (hx : x∈(F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).source) :
    (F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀ x).val=P x.val := by
  unfold regularCompatibleHostPositiveBoundaryChart
  erw [restrictSublevelZero_apply _ _ _ _ _ _ x hx]
  exact F.regularCompatiblePositiveSublevelChart_physical i htame hΓ ha haR (by linarith)
    (F.boundaryCharts_outerCover ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) x.val hx

theorem regularCompatibleHostPositiveBoundaryChart_symm_physical (x₀ : N) (hx₀ : 0<x₀.val.val.2)
    (z : {z | U z=0})
    (hz : z∈(F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).target) :
    P ((F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).symm z).val=z.val := by
  let e := F.regularCompatibleHostPositiveBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
  have hp := F.regularCompatibleHostPositiveBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
    (e.symm z) (e.map_target hz)
  change (e (e.symm z)).val=P (e.symm z).val at hp
  rw [e.right_inv hz] at hp
  exact hp.symm

theorem regularCompatibleHostNegativeBoundaryChart_physical (x₀ : N) (hx₀ : x₀.val.val.2<0)
    (x : N) (hx : x∈(F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).source) :
    (F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀ x).val=P x.val := by
  unfold regularCompatibleHostNegativeBoundaryChart
  erw [restrictSublevelZero_apply _ _ _ _ _ _ x hx]
  exact F.regularCompatibleNegativeSublevelChart_physical i htame hΓ ha haR (by linarith)
    (F.boundaryCharts_outerCover ha hcover hmargin hb)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) x.val hx

theorem regularCompatibleHostNegativeBoundaryChart_symm_physical (x₀ : N) (hx₀ : x₀.val.val.2<0)
    (z : {z | V z=0})
    (hz : z∈(F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).target) :
    P ((F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).symm z).val=z.val := by
  let e := F.regularCompatibleHostNegativeBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
  have hp := F.regularCompatibleHostNegativeBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
    (e.symm z) (e.map_target hz)
  change (e (e.symm z)).val=P (e.symm z).val at hp
  rw [e.right_inv hz] at hp
  exact hp.symm

theorem regularCompatibleHostExteriorBoundaryChart_physical (x₀ : N) (hx₀ : P x₀.val∉F.image)
    (x : N) (hx : x∈(F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).source) :
    (F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀ x).val=P x.val := by
  unfold regularCompatibleHostExteriorBoundaryChart
  erw [restrictSublevelZero_apply _ _ _ _ _ _ x hx]
  exact F.regularCompatibleExteriorSublevelChart_physical i htame hΓ ha haR (by linarith)
    (F.boundaryCharts_outerCover ha hcover hmargin hb) x.val

theorem regularCompatibleHostExteriorBoundaryChart_symm_physical (x₀ : N) (hx₀ : P x₀.val∉F.image)
    (z : {z | C z=0})
    (hz : z∈(F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).target) :
    P ((F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀).symm z).val=z.val := by
  let e := F.regularCompatibleHostExteriorBoundaryChart i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
  have hp := F.regularCompatibleHostExteriorBoundaryChart_physical i htame hΓ ha haR hL hcover hmargin hb x₀ hx₀
    (e.symm z) (e.map_target hz)
  change (e (e.symm z)).val=P (e.symm z).val at hp
  rw [e.right_inv hz] at hp
  exact hp.symm

/-- Each intrinsic boundary point lies in one of the three literal chart
sources; shared points are handled by the exterior chart. -/
theorem regularCompatibleHostBoundary_chart_cases (x : N) :
    0<x.val.val.2 ∨ x.val.val.2<0 ∨ P x.val∉F.image := by
  rcases lt_trichotomy 0 x.val.val.2 with hp | hz | hn
  · exact Or.inl hp
  · exact Or.inr (Or.inr (F.regularCompatibleSharedRegion_subset_exterior i ha
      (DoubledCompactSource.physical_mem_shared_of_height_zero
        (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
        (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) x.val hz.symm)))
  · exact Or.inr (Or.inl hn)

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.sublevelZeroHomeomorph,
      ``ExtendibilityPaper.Geometry.restrictSublevelZero,
      ``ExtendibilityPaper.Geometry.restrictSublevelZero_source,
      ``ExtendibilityPaper.Geometry.restrictSublevelZero_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_mem_boundary_iff_left,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_mem_boundary_iff_right,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHost_mem_boundary_iff_common,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPositiveBoundaryChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNegativeBoundaryChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostExteriorBoundaryChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPositiveBoundaryChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNegativeBoundaryChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostExteriorBoundaryChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPositiveBoundaryChart_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostPositiveBoundaryChart_symm_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNegativeBoundaryChart_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostNegativeBoundaryChart_symm_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostExteriorBoundaryChart_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostExteriorBoundaryChart_symm_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostBoundary_chart_cases] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
