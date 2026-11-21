import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskFamily

/-!
# The slid bodies as regular sublevels

For every center height `h` with `b/2 ≤ h` and `2h ≤ s/4`, the slid body is
the sublevel, on the open normal tube of the sphere, of the single function
`slideWhole = max` of the two slid rounded functions. That function is `C∞`
on the tube, its zero set there is exactly the frontier of the slid body, and
its gradient has norm at least `1/6` on that zero set. Each slid body and its
frontier are compact.

The topological part is a general statement about a set which is a regular
sublevel on an open set and interior elsewhere.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T Ω : Set E} {Φ : E → ℝ}

/-- A set which is the sublevel of a function on an open set, with regular
zeros there, and all of whose closure points outside that open set are
interior, has frontier exactly the zero set. -/
theorem frontier_of_regular_sublevel (hΩ : IsOpen Ω) (hcont : ContinuousOn Φ Ω)
    (hmem : ∀ x ∈ Ω, (x ∈ T ↔ Φ x ≤ 0))
    (hout : ∀ x ∈ closure T, x ∉ Ω → x ∈ interior T)
    (hreg : ∀ x ∈ Ω, Φ x = 0 → ∃ L : E →L[ℝ] ℝ, HasFDerivAt Φ L x ∧ L ≠ 0) :
    frontier T = {x | x ∈ Ω ∧ Φ x = 0} := by
  have hcontAt {x : E} (hx : x ∈ Ω) : ContinuousAt Φ x :=
    (hcont x hx).continuousAt (hΩ.mem_nhds hx)
  ext x
  constructor
  · rintro ⟨hcl,hni⟩
    have hx : x ∈ Ω := by
      by_contra hxo
      exact hni (hout x hcl hxo)
    refine ⟨hx,?_⟩
    rcases lt_trichotomy (Φ x) 0 with neg | zero | pos
    · exfalso
      apply hni
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(hcontAt hx).eventually (eventually_lt_nhds neg),hΩ.mem_nhds hx] with z hz hzt
      exact (hmem z hzt).mpr hz.le
    · exact zero
    · exfalso
      have hev : ∀ᶠ z in 𝓝 x, z ∉ T := by
        filter_upwards [(hcontAt hx).eventually (eventually_gt_nhds pos),hΩ.mem_nhds hx]
          with z hz hzt hzT
        exact absurd ((hmem z hzt).mp hzT) (not_le.mpr hz)
      obtain ⟨z,hzT,hzn⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hev).exists
      exact hzn hzT
  · rintro ⟨hx,hzero⟩
    refine ⟨subset_closure ((hmem x hx).mpr hzero.le),?_⟩
    intro hint
    have hnhds := Filter.inter_mem (mem_interior_iff_mem_nhds.mp hint) (hΩ.mem_nhds hx)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨L,hd,hne⟩ := hreg x hx hzero
    obtain ⟨z,hz,hpos⟩ := exists_pos_near_regular_zero hd hne hzero hε
    obtain ⟨hzT,hzt⟩ := hball hz
    exact absurd ((hmem z hzt).mp hzT) (not_le.mpr hpos)

/-- Such a set is closed. -/
theorem isClosed_of_regular_sublevel (hΩ : IsOpen Ω) (hcont : ContinuousOn Φ Ω)
    (hmem : ∀ x ∈ Ω, (x ∈ T ↔ Φ x ≤ 0))
    (hout : ∀ x ∈ closure T, x ∉ Ω → x ∈ interior T)
    (hreg : ∀ x ∈ Ω, Φ x = 0 → ∃ L : E →L[ℝ] ℝ, HasFDerivAt Φ L x ∧ L ≠ 0) :
    IsClosed T := by
  apply isClosed_of_closure_subset
  intro x hcl
  by_contra hx
  have hfr : x ∈ frontier T := ⟨hcl,fun hint => hx (interior_subset hint)⟩
  rw [frontier_of_regular_sublevel hΩ hcont hmem hout hreg] at hfr
  exact hx ((hmem x hfr.1).mpr hfr.2.le)

end Generic

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The single defining function of the slid body on the normal tube. -/
def slideWhole (b c h : ℝ) (x : Ambient d) : ℝ :=
  max (slideTrench F outN outTube (F.boundaryMap '' rim i false) b c h x)
    (slideTrench F outN outTube (F.boundaryMap '' rim i true) b c h x)

variable {b c h : ℝ}

theorem slideWhole_le_zero_iff {x : Ambient d} :
    slideWhole F i ν hs tube b c h x ≤ 0 ↔
      ∀ j, slideTrench F outN outTube (F.boundaryMap '' rim i j) b c h x ≤ 0 := by
  rw [slideWhole,max_le_iff]
  exact ⟨fun h j => by cases j <;> [exact h.1; exact h.2],fun h => ⟨h false,h true⟩⟩

section Data
variable (H : TubeData F i ν s b c) (hbh : b/2 ≤ h)
include H hbh

theorem slideWhole_eq_of_near {j : Bool} {x : Ambient d}
    (near : infDist x (F.boundaryMap '' rim i j) < 3*b/4) :
    slideWhole F i ν hs tube b c h x =
      slideTrench F outN outTube (F.boundaryMap '' rim i j) b c h x := by
  have other := slideTrench_eq_seamTop_of_far F outN outTube
    (physical_rim_nonempty F i H.dim (!j)) (image_subset_range _ _) H.hb H.hc0 H.hc1 hbh
    (far_other_rim F i ν H near)
  have le := seamTop_le_slideTrench F outN outTube (rim := F.boundaryMap '' rim i j)
    H.hb H.hc0 h x
  rw [slideWhole]
  cases j
  · exact max_eq_left (by simp only [Bool.not_false] at other; rw [other]; exact le)
  · exact max_eq_right (by simp only [Bool.not_true] at other; rw [other]; exact le)

theorem slideWhole_eq_top {x : Ambient d}
    (far : ∀ j, 5*b/8 ≤ infDist x (F.boundaryMap '' rim i j)) :
    slideWhole F i ν hs tube b c h x = seamTop F outN outTube b x := by
  rw [slideWhole,
    slideTrench_eq_seamTop_of_far F outN outTube (physical_rim_nonempty F i H.dim false)
      (image_subset_range _ _) H.hb H.hc0 H.hc1 hbh (far false),
    slideTrench_eq_seamTop_of_far F outN outTube (physical_rim_nonempty F i H.dim true)
      (image_subset_range _ _) H.hb H.hc0 H.hc1 hbh (far true),max_self]

theorem slideWhole_eventuallyEq_near {j : Bool} {x : Ambient d}
    (near : infDist x (F.boundaryMap '' rim i j) < 3*b/4) :
    slideWhole F i ν hs tube b c h =ᶠ[𝓝 x]
      slideTrench F outN outTube (F.boundaryMap '' rim i j) b c h := by
  filter_upwards [(continuous_infDist_pt _).continuousAt.eventually (eventually_lt_nhds near)]
    with z hz
  exact slideWhole_eq_of_near F i ν hs tube H hbh hz

theorem slideWhole_eventuallyEq_top {x : Ambient d}
    (far : ∀ j, 5*b/8 < infDist x (F.boundaryMap '' rim i j)) :
    slideWhole F i ν hs tube b c h =ᶠ[𝓝 x] seamTop F outN outTube b := by
  filter_upwards [(continuous_infDist_pt _).continuousAt.eventually (eventually_gt_nhds (far false)),
    (continuous_infDist_pt _).continuousAt.eventually (eventually_gt_nhds (far true))] with z h₀ h₁
  exact slideWhole_eq_top F i ν hs tube H hbh (fun j => by cases j <;> [exact h₀.le; exact h₁.le])

omit hbh in
/-- Each slid rounded function is `C∞` on the reach tube of its rim. -/
theorem contDiffOn_slideTrench_rim (j : Bool) (h : ℝ) :
    ContDiffOn ℝ ∞ (slideTrench F outN outTube (F.boundaryMap '' rim i j) b c h)
      (thickening s (F.boundaryMap '' rim i j)) := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  have hheight : ContDiffOn ℝ ∞ (F.signedNormalHeight outN outTube)
      (thickening s (F.boundaryMap '' rim i j)) := fun x hx =>
    (F.contDiffAt_signedNormalHeight outN outTube curvOut
      (thickening_subset_of_subset s (image_subset_range _ _) hx)).contDiffWithinAt
  have htop : ContDiffOn ℝ ∞ (seamTop F outN outTube b)
      (thickening s (F.boundaryMap '' rim i j)) := hheight.sub contDiffOn_const
  have hwall : ContDiffOn ℝ ∞ (slideWall F outN outTube (F.boundaryMap '' rim i j) b h)
      (thickening s (F.boundaryMap '' rim i j)) :=
    (contDiffOn_const.sub
      (contDiffOn_trenchFunction_rim F outN outTube i j curvOut hs (H.reach j) (2*h))).div_const b
  exact (contDiff_smoothMax (c*b)).comp_contDiffOn (htop.prodMk hwall)

/-- The slid defining function is `C∞` on the open normal tube of the sphere. -/
theorem contDiffOn_slideWhole :
    ContDiffOn ℝ ∞ (slideWhole F i ν hs tube b c h) (thickening s (range F.boundaryMap)) := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  rcases near_or_far F i H.hb x with ⟨j,near⟩ | far
  · have hmem := mem_rim_tube_of_near F i ν H near
    exact ((contDiffOn_slideTrench_rim F i ν hs tube H j h x hmem).contDiffAt
      (isOpen_thickening.mem_nhds hmem)).congr_of_eventuallyEq
      (slideWhole_eventuallyEq_near F i ν hs tube H hbh near)
  · have htop : ContDiffAt ℝ ∞ (seamTop F outN outTube b) x :=
      (F.contDiffAt_signedNormalHeight outN outTube curvOut hx).sub contDiffAt_const
    exact htop.congr_of_eventuallyEq (slideWhole_eventuallyEq_top F i ν hs tube H hbh far)

/-- On its zero set in the tube the slid defining function has gradient of
norm at least `1/6`, uniformly in the center height. -/
theorem slideWhole_gradient (hhs : 2*h ≤ s/4) {x : Ambient d}
    (hx : x ∈ thickening s (range F.boundaryMap))
    (hzero : slideWhole F i ν hs tube b c h x = 0) :
    1/6 ≤ ‖fderiv ℝ (slideWhole F i ν hs tube b c h) x‖ := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  rcases near_or_far F i H.hb x with ⟨j,near⟩ | far
  · rw [(slideWhole_eventuallyEq_near F i ν hs tube H hbh near).fderiv_eq]
    exact slideTrench_gradient F outN outTube (isCompact_rimImage F i j)
      (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curvOut H.hb hbh
      hhs H.hc0 H.hc1 ((slideWhole_eq_of_near F i ν hs tube H hbh near).symm.trans hzero)
      (by linarith [H.hb,H.hbs])
  · rw [(slideWhole_eventuallyEq_top F i ν hs tube H hbh far).fderiv_eq]
    have hd : HasFDerivAt (seamTop F outN outTube b) _ x :=
      (F.hasFDerivAt_signedNormalHeight outN outTube curvOut hx).sub_const (b/2)
    rw [hd.fderiv,innerSL_apply_norm,(outN).norm_one]
    norm_num

omit hbh in
/-- In the normal tube the slid body is the sublevel of its defining function. -/
theorem mem_slideBody_iff_of_tube {x : Ambient d}
    (hx : x ∈ thickening s (range F.boundaryMap)) :
    x ∈ slideBody F i ν hs tube b c h ↔ slideWhole F i ν hs tube b c h x ≤ 0 := by
  rw [slideWhole_le_zero_iff]
  refine ⟨fun hT => hT.2,fun hT => ⟨?_,hT⟩⟩
  have top : seamTop F outN outTube b x ≤ 0 :=
    (seamTop_le_slideTrench F outN outTube H.hb H.hc0 h x).trans (hT false)
  have height : F.signedNormalHeight outN outTube x ≤ b/2 := by
    rw [seamTop] at top; linarith
  have dst := F.infDist_image_eq_max_outwardSignedDistance ν hs tube hx
  have bound : infDist x F.image ≤ b/2 := by
    rw [dst]
    exact max_le (by linarith [H.hb]) height
  exact (ENNReal.le_ofReal_iff_toReal_le
    (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset))
    (by linarith [H.hb])).mpr bound

/-- Away from both rims the slid body is the parallel ball. -/
theorem mem_slideBody_iff_of_far {x : Ambient d}
    (far : ∀ j, 5*b/8 ≤ infDist x (F.boundaryMap '' rim i j)) :
    x ∈ slideBody F i ν hs tube b c h ↔ x ∈ cthickening (b/2) F.image := by
  refine ⟨fun hT => hT.1,fun hT => ⟨hT,fun j => ?_⟩⟩
  rw [slideTrench_eq_seamTop_of_far F outN outTube (physical_rim_nonempty F i H.dim j)
    (image_subset_range _ _) H.hb H.hc0 H.hc1 hbh (far j),seamTop]
  linarith [signedHeight_le_on_parallel_ball F ν hs tube (show 0 ≤ b/2 by linarith [H.hb]) hT]

/-- A point of the parallel ball outside the normal tube is interior to the slid body. -/
theorem mem_interior_slideBody_of_not_tube {x : Ambient d}
    (hx : x ∈ cthickening (b/2) F.image) (hout : x ∉ thickening s (range F.boundaryMap)) :
    x ∈ interior (slideBody F i ν hs tube b c h) := by
  have hb := H.hb
  have hbs := H.hbs
  have hlarge : x ∈ thickening s F.image :=
    cthickening_subset_thickening' hs (by linarith) _ hx
  rw [thickening_eq_interior_union_frontier F.isCompact_image hs,
    ← F.boundaryMap_range_eq_frontier] at hlarge
  have hint : x ∈ interior F.image := hlarge.resolve_right hout
  have hfar (j : Bool) : s ≤ infDist x (F.boundaryMap '' rim i j) := by
    have h₁ : ¬ infDist x (range F.boundaryMap) < s := fun h =>
      hout ((mem_thickening_iff_infDist_lt
        ((physical_rim_nonempty F i H.dim false).mono (image_subset_range _ _))).mpr h)
    have h₂ := infDist_le_infDist_of_subset (x := x)
      (image_subset_range F.boundaryMap (rim i j)) (physical_rim_nonempty F i H.dim j)
    linarith
  refine mem_interior.mpr ⟨interior F.image ∩
    ({z | 5*b/8 < infDist z (F.boundaryMap '' rim i false)} ∩
      {z | 5*b/8 < infDist z (F.boundaryMap '' rim i true)}),?_,?_,?_⟩
  · rintro z ⟨hz,h₀,h₁⟩
    exact (mem_slideBody_iff_of_far F i ν hs tube H hbh
      (fun j => by cases j <;> [exact (show _ < _ from h₀).le; exact (show _ < _ from h₁).le])).mpr
      (self_subset_cthickening _ (interior_subset hz))
  · exact isOpen_interior.inter ((isOpen_lt continuous_const (continuous_infDist_pt _)).inter
      (isOpen_lt continuous_const (continuous_infDist_pt _)))
  · exact ⟨hint,
      (by linarith [hfar false] : 5*b/8 < infDist x (F.boundaryMap '' rim i false)),
      (by linarith [hfar true] : 5*b/8 < infDist x (F.boundaryMap '' rim i true))⟩

/-- Regularity of the zeros of the slid defining function, in the form used
by the general frontier statement. -/
theorem slideWhole_regular (hhs : 2*h ≤ s/4) (x : Ambient d)
    (hx : x ∈ thickening s (range F.boundaryMap))
    (hzero : slideWhole F i ν hs tube b c h x = 0) :
    ∃ L : Ambient d →L[ℝ] ℝ, HasFDerivAt (slideWhole F i ν hs tube b c h) L x ∧ L ≠ 0 := by
  have hgrad := slideWhole_gradient F i ν hs tube H hbh hhs hx hzero
  refine ⟨_,(((contDiffOn_slideWhole F i ν hs tube H hbh x hx).contDiffAt
    (isOpen_thickening.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt,?_⟩
  intro h0
  rw [h0,norm_zero] at hgrad
  norm_num at hgrad

/-- The frontier of the slid body is exactly the zero set of its defining
function in the normal tube of the sphere. -/
theorem frontier_slideBody (hhs : 2*h ≤ s/4) :
    frontier (slideBody F i ν hs tube b c h) =
      {x | x ∈ thickening s (range F.boundaryMap) ∧ slideWhole F i ν hs tube b c h x = 0} :=
  frontier_of_regular_sublevel isOpen_thickening
    (contDiffOn_slideWhole F i ν hs tube H hbh).continuousOn
    (fun _ hx => mem_slideBody_iff_of_tube F i ν hs tube H hx)
    (fun _ hcl hout => mem_interior_slideBody_of_not_tube F i ν hs tube H hbh
      (closure_minimal (fun _ h => h.1) isClosed_cthickening hcl) hout)
    (slideWhole_regular F i ν hs tube H hbh hhs)

theorem isClosed_slideBody (hhs : 2*h ≤ s/4) : IsClosed (slideBody F i ν hs tube b c h) :=
  isClosed_of_regular_sublevel isOpen_thickening
    (contDiffOn_slideWhole F i ν hs tube H hbh).continuousOn
    (fun _ hx => mem_slideBody_iff_of_tube F i ν hs tube H hx)
    (fun _ hcl hout => mem_interior_slideBody_of_not_tube F i ν hs tube H hbh
      (closure_minimal (fun _ h => h.1) isClosed_cthickening hcl) hout)
    (slideWhole_regular F i ν hs tube H hbh hhs)

theorem isCompact_slideBody (hhs : 2*h ≤ s/4) : IsCompact (slideBody F i ν hs tube b c h) :=
  F.isCompact_image.cthickening.of_isClosed_subset (isClosed_slideBody F i ν hs tube H hbh hhs)
    fun _ h => h.1

theorem isCompact_frontier_slideBody (hhs : 2*h ≤ s/4) :
    IsCompact (frontier (slideBody F i ν hs tube b c h)) :=
  (isCompact_slideBody F i ν hs tube H hbh hhs).of_isClosed_subset isClosed_frontier
    (isClosed_slideBody F i ν hs tube H hbh hhs).frontier_subset

end Data

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.frontier_of_regular_sublevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.contDiffOn_slideWhole,
      ``ExtendibilityPaper.SectionNine.StandardMerging.slideWhole_gradient,
      ``ExtendibilityPaper.SectionNine.StandardMerging.mem_slideBody_iff_of_tube,
      ``ExtendibilityPaper.SectionNine.StandardMerging.frontier_slideBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isCompact_slideBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isCompact_frontier_slideBody] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
