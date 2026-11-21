import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodChart
import ExtendibilityPaper.Geometry.QuarterNeighborhoodSmoothing

/-!
# Actual smoothed patch regions in smooth normal coordinates

A positive, shape-dependent scale puts every sufficiently small smoothed
hemisphere neighborhood inside the existing stereographic normal chart.
The pulled-back defining function is smooth and has nonzero differential on
its boundary. Restriction gives an actual homeomorphism of the closed regions,
whose two ambient maps are smooth on open neighborhoods of those regions.
This does not assert convexity, a smooth ball parametrization, or an annulus theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
  (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

/-- The literal compact hemisphere patch in rational coordinates. -/
def stereographicClosedPatch : Set (Ambient d) :=
  F.stereographicBoundaryParam n hn '' closedBall 0 1

theorem isCompact_stereographicClosedPatch : IsCompact (F.stereographicClosedPatch n hn) :=
  (isCompact_closedBall _ _).image (F.contDiff_stereographicBoundaryParam n hn).continuous

theorem stereographicClosedPatch_nonempty : (F.stereographicClosedPatch n hn).Nonempty :=
  ⟨_, 0, mem_closedBall_self (by norm_num), rfl⟩

/-- The concrete smoothed defining function, pulled back by the actual smooth chart. -/
def smoothedPatchCoordinateFunction (a : ℝ) (ha : 0 < a) : normalHyperplane n × ℝ → ℝ :=
  QuarterNeighborhood.definingFunction (F.stereographicClosedPatch n hn) a ha ∘
    F.stereographicNormalMap normal n hn

theorem contDiff_smoothedPatchCoordinateFunction (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (F.smoothedPatchCoordinateFunction normal n hn a ha) :=
  (QuarterNeighborhood.contDiff_definingFunction _ a ha).comp
    (F.contDiff_stereographicNormalMap normal n hn)

/-- The actual closed coordinate region; the strip restriction removes unrelated
values of the total normal-coordinate formula outside its injectivity domain. -/
def smoothedPatchCoordinateRegion (R a : ℝ) (ha : 0 < a) : Set (normalHyperplane n × ℝ) :=
  {p | |p.2| < R ∧ F.smoothedPatchCoordinateFunction normal n hn a ha p ≤ a/4}

variable {R : ℝ} (hR : 0 < R)
  (hc : F.toImmersedRegion.CurvatureBound normal R)
  (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))

include hR in
/-- The scale is constructed from compactness, and is explicitly qualitative.
No uniform multiple of the reach is asserted. -/
theorem exists_smoothedPatch_neighborhood_in_chart :
    ∃ ε, 0 < ε ∧ ε < R/2 ∧ ∀ a (ha : 0 < a), a ≤ ε →
      QuarterNeighborhood.region (F.stereographicClosedPatch n hn) a ha ⊆
        (F.stereographicNormalChart normal n hn hc hTube).target := by
  obtain ⟨δ,hδ,hδR,hcontain⟩ :=
    F.exists_closed_hemisphere_neighborhood_in_normal_image normal n hn hR hc hTube
  refine ⟨min δ (R/4),lt_min hδ (by positivity),
    (min_le_right _ _).trans_lt (by linarith),?_⟩
  intro a ha haε z hz
  have hz' := (QuarterNeighborhood.region_trapping
    (F.isCompact_stereographicClosedPatch n hn)
    (F.stereographicClosedPatch_nonempty n hn) a ha).2 hz
  have hsmall : a/4+a/4096 ≤ δ := by
    have hh := haε.trans (min_le_left δ (R/4))
    linarith
  have hzδ : z ∈ cthickening δ
      (F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ}) := by
    rw [← F.image_stereographicBoundaryParam_closedBall n hn]
    exact cthickening_mono hsmall _ hz'
  obtain ⟨p,hp,rfl⟩ := hcontain hzδ
  exact ⟨p,⟨mem_univ _,by constructor <;> linarith [hp.2.1,hp.2.2]⟩,rfl⟩

variable {a : ℝ} (ha : 0 < a)
  (hcontain : QuarterNeighborhood.region (F.stereographicClosedPatch n hn) a ha ⊆
    (F.stereographicNormalChart normal n hn hc hTube).target)

include hcontain in
/-- The image identity includes the entire closed region, not only its boundary. -/
theorem image_smoothedPatchCoordinateRegion :
    F.stereographicNormalMap normal n hn ''
      F.smoothedPatchCoordinateRegion normal n hn R a ha =
        QuarterNeighborhood.region (F.stereographicClosedPatch n hn) a ha := by
  let e := F.stereographicNormalChart normal n hn hc hTube
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.2
  · intro hz
    have hzt : z ∈ e.target := hcontain hz
    refine ⟨e.symm z,?_,e.right_inv hzt⟩
    constructor
    · exact abs_lt.mpr (e.map_target hzt).2
    · change QuarterNeighborhood.definingFunction _ a ha (e (e.symm z)) ≤ a/4
      rw [e.right_inv hzt]
      exact hz

/-- Restriction of the actual smooth ambient chart to the actual closed regions. -/
def smoothedPatchCoordinateHomeomorph :
    F.smoothedPatchCoordinateRegion normal n hn R a ha ≃ₜ
      QuarterNeighborhood.region (F.stereographicClosedPatch n hn) a ha :=
  (F.stereographicNormalChart normal n hn hc hTube).homeomorphOfImageSubsetSource
    (fun _ hp => ⟨mem_univ _,abs_lt.mp hp.1⟩)
    (F.image_smoothedPatchCoordinateRegion normal n hn hc hTube ha hcontain)

@[simp] theorem smoothedPatchCoordinateHomeomorph_apply
    (p : F.smoothedPatchCoordinateRegion normal n hn R a ha) :
    (F.smoothedPatchCoordinateHomeomorph normal n hn hc hTube ha hcontain p).val =
      F.stereographicNormalMap normal n hn p.val := rfl

include hcontain in
/-- The inverse used by this closed-region homeomorphism is genuinely smooth on
an ambient open neighborhood of the entire physical region. -/
theorem smoothedPatchCoordinateHomeomorph_smooth_neighborhood :
    ∃ U : Set (Ambient d), IsOpen U ∧
      QuarterNeighborhood.region (F.stereographicClosedPatch n hn) a ha ⊆ U ∧
      ContDiffOn ℝ ∞ (F.stereographicNormalChart normal n hn hc hTube).symm U :=
  ⟨_,(F.stereographicNormalChart normal n hn hc hTube).open_target,hcontain,
    F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube⟩

include hcontain in
theorem isCompact_smoothedPatchCoordinateRegion :
    IsCompact (F.smoothedPatchCoordinateRegion normal n hn R a ha) := by
  have hK := QuarterNeighborhood.isCompact_region
    (F.isCompact_stereographicClosedPatch n hn)
    (F.stereographicClosedPatch_nonempty n hn) a ha
  let e := F.smoothedPatchCoordinateHomeomorph normal n hn hc hTube ha hcontain
  have : CompactSpace (QuarterNeighborhood.region (F.stereographicClosedPatch n hn) a ha) :=
    isCompact_iff_compactSpace.mp hK
  have : CompactSpace (F.smoothedPatchCoordinateRegion normal n hn R a ha) :=
    e.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

include hc in
/-- No critical point is introduced on the boundary by the actual coordinate change. -/
theorem smoothedPatchCoordinateFunction_fderiv_ne_zero
    (hreach : HasReach (F.stereographicClosedPatch n hn) R) (haR : a ≤ R/2)
    {p : normalHyperplane n × ℝ} (hp : |p.2| < R)
    (hlevel : F.smoothedPatchCoordinateFunction normal n hn a ha p = a/4) :
    fderiv ℝ (F.smoothedPatchCoordinateFunction normal n hn a ha) p ≠ 0 := by
  let φ := QuarterNeighborhood.definingFunction (F.stereographicClosedPatch n hn) a ha
  let Φ := F.stereographicNormalMap normal n hn
  let e := F.stereographicNormalDerivativeEquiv normal n hn hc p hp
  have hD := F.hasFDerivAt_stereographicNormalMap normal n hn hc p hp
  have hφ := ((QuarterNeighborhood.contDiff_definingFunction
    (F.stereographicClosedPatch n hn) a ha).differentiable (by simp) (Φ p)).hasFDerivAt
  have hcomp : fderiv ℝ (F.smoothedPatchCoordinateFunction normal n hn a ha) p =
      (fderiv ℝ φ (Φ p)).comp e.toContinuousLinearMap := (hφ.comp p hD).fderiv
  have hfront : Φ p ∈ frontier (QuarterNeighborhood.region (F.stereographicClosedPatch n hn) a ha) := by
    rw [QuarterNeighborhood.frontier_region (F.isCompact_stereographicClosedPatch n hn)
      R hreach ha haR]
    exact hlevel
  have hbound := (QuarterNeighborhood.frontier_regular
    (F.isCompact_stereographicClosedPatch n hn) R hreach ha haR hfront).1
  intro he
  have hzero : fderiv ℝ φ (Φ p) = 0 := by
    ext u
    have hh := congrArg (fun L : (normalHyperplane n × ℝ) →L[ℝ] ℝ => L (e.symm u))
      (hcomp.symm.trans he)
    simpa using hh
  change (1/2 : ℝ) ≤ ‖fderiv ℝ φ (Φ p)‖ at hbound
  rw [hzero,norm_zero] at hbound
  norm_num at hbound

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicClosedPatch,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_stereographicClosedPatch,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicClosedPatch_nonempty,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchCoordinateFunction,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_smoothedPatchCoordinateFunction,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchCoordinateRegion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_smoothedPatch_neighborhood_in_chart,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.image_smoothedPatchCoordinateRegion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchCoordinateHomeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchCoordinateHomeomorph_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchCoordinateHomeomorph_smooth_neighborhood,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_smoothedPatchCoordinateRegion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedPatchCoordinateFunction_fderiv_ne_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
