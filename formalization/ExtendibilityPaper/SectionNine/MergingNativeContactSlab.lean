import ExtendibilityPaper.SectionNine.MergingEndCutRelativeSeam
import ExtendibilityPaper.SectionNine.MergingCutWallCoordinates

/-!
# The rounded middle in the open slab at a cut

The open slab `cutSlabRegion j b η` is the part of the normal tube over the
open cap at heights within `η` of the cut. With `t = U + b/16` the height
from the cut and `V` the wall function of the cap:

* `slab_tube_iff`: in the slab the tube is `V ≤ 0`;
* `slab_middle_iff`: in the slab a set `Dm` with the middle seam profile in
  a cut collar is exactly `smoothMax (c·b) t V ≤ 0`, also at slab points
  outside the tube;
* `continuousOn_slab`: the two functions are continuous on the slab;
* `slab_frontier_zero`: a frontier point of a closed such `Dm` in the slab
  is on the zero level of `smoothMax (c·b) t V`;
* `slab_submersion`: in the slab of width `b/48`, where the wall function is
  in `[-b/12, b/32]`, the pair of functions is smooth with surjective
  differential;
* `lost_slab_height`: a tube point of the slab outside `Dm` has
  `-(c·b) < t`.

The lemmas on the profile, for `smoothMax ε t v = 0` and `u = t - v`:
`profile_flat` (`ε ≤ u` gives `t = 0`, `v ≤ -ε`), `profile_band` (`u ≤ ε`
gives `-ε ≤ v`), `profile_cut`, `lost_height`.

`not_injective_into_kernel`: a linear map onto the plane and an injective
linear map from a space of one dimension less than its source do not
compose to zero.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-! ### The profile -/

theorem profile_flat {ε t v : ℝ} (hε : 0 < ε) (zero : smoothMax ε t v = 0) (h : ε ≤ t - v) :
    t = 0 ∧ v ≤ -ε := by
  rw [smoothMax,softPlus_of_ge ((one_le_div hε).mpr h),mul_div_cancel₀ _ hε.ne'] at zero
  constructor <;> linarith

theorem profile_band {ε t v : ℝ} (hε : 0 < ε) (zero : smoothMax ε t v = 0) (h : t - v ≤ ε) :
    -ε ≤ v := by
  have sp := mul_le_mul_of_nonneg_left (softPlus_le_one ((div_le_one hε).mpr h)) hε.le
  rw [smoothMax] at zero
  linarith

theorem profile_cut {ε v : ℝ} (hε : 0 < ε) (h : smoothMax ε 0 v ≤ 0) : v ≤ -ε :=
  ((CutReassembly.rounded_inter_iff hε).mp ⟨h,by rwa [neg_zero]⟩).2

theorem lost_height {ε t v : ℝ} (hε : 0 < ε) (hv : v ≤ 0) (lost : ¬smoothMax ε t v ≤ 0) :
    -ε < t := by
  by_contra h
  exact lost ((CutReassembly.rounded_iff_of_deep hε (not_lt.mp h)).mpr hv)

/-- A linear map onto the plane and an injective linear map from a space of
one dimension less than its source do not compose to zero. -/
theorem not_injective_into_kernel {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (dim : Module.finrank ℝ E + 1 = Module.finrank ℝ W) (L : W →L[ℝ] ℝ × ℝ) (S : E →L[ℝ] W)
    (surj : Surjective L) (inj : Injective S) (zero : L.comp S = 0) : False := by
  have rank := (L : W →ₗ[ℝ] ℝ × ℝ).finrank_range_add_finrank_ker
  have top : LinearMap.range (L : W →ₗ[ℝ] ℝ × ℝ) = ⊤ := LinearMap.range_eq_top.mpr surj
  rw [top,finrank_top] at rank
  have two : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have sub : LinearMap.range (S : E →ₗ[ℝ] W) ≤ LinearMap.ker (L : W →ₗ[ℝ] ℝ × ℝ) := by
    rintro _ ⟨w,rfl⟩
    have := congrArg (fun A : E →L[ℝ] ℝ × ℝ => A w) zero
    simpa using this
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at le
  omega

/-! ### The slab -/

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool)
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "U" => seamTop F outN outTube b
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
include H

theorem slab_height {η : ℝ} (hη : η ≤ b/32) (q : Boundary d) {n : ℝ}
    (hn : n ∈ Ioo (7*b/16 - η) (7*b/16 + η)) : U (ray (q,n)) = n - b/2 := by
  have hb := H.hb
  have bs := H.hbs
  have hns : |n| < s := by
    rw [abs_of_pos (by linarith [hn.1])]
    linarith [hn.2]
  rw [seamTop,F.signedNormalHeight_normalTube outN outTube q n hns]

/-- In the slab the tube is the nonpositive side of the wall function. -/
theorem slab_tube_iff {η : ℝ} (hη : η ≤ b/32) {x : Ambient d}
    (hx : x ∈ cutSlabRegion F i ν hs tube j b η) : x ∈ T ↔ V x ≤ 0 := by
  obtain ⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩ := hx
  constructor
  · intro h
    exact (le_smoothMax_right (mul_pos H.hc0 H.hb) _ _).trans (h.2 j)
  · intro h
    exact mem_tube_of_wall_nonpos F i ν hs tube H j (cutOpenCap_subset i j hq)
      (abs_le.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩) h

theorem slab_subset_thickening {η : ℝ} (hη : η ≤ b/32) :
    cutSlabRegion F i ν hs tube j b η ⊆ thickening s (range F.boundaryMap) := by
  have hb := H.hb
  have bs := H.hbs
  rintro _ ⟨⟨q,n⟩,⟨-,hn⟩,rfl⟩
  apply mem_thickening_iff.mpr
  refine ⟨F.boundaryMap q,mem_range_self q,?_⟩
  refine (F.toImmersedRegion.normalTube_dist outN q n).trans_lt ?_
  rw [abs_of_pos (by linarith [hn.1])]
  linarith [hn.2]

/-- The height and wall functions are continuous on the slab. -/
theorem continuousOn_slab {η : ℝ} (hη : η ≤ b/32) :
    ContinuousOn (fun x => (U x + b/16,V x)) (cutSlabRegion F i ν hs tube j b η) := by
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have hh : ContinuousOn (F.signedNormalHeight outN outTube)
      (thickening s (range F.boundaryMap)) := fun x hx =>
    (F.contDiffAt_signedNormalHeight outN outTube curv hx).continuousAt.continuousWithinAt
  have hU : ContinuousOn (fun x => F.signedNormalHeight outN outTube x - b/2 + b/16)
      (thickening s (range F.boundaryMap)) := (hh.sub continuousOn_const).add continuousOn_const
  have hV : ContinuousOn (fun x => (b^2/16 - (infDist x (F.boundaryMap '' rim i j) ^ 2 -
      b * F.signedNormalHeight outN outTube x + b^2/4))/b)
      (thickening s (range F.boundaryMap)) :=
    (continuousOn_const.sub ((((continuous_infDist_pt _).continuousOn.pow 2).sub
      (continuousOn_const.mul hh)).add continuousOn_const)).div_const b
  exact (hU.prodMk hV).mono (slab_subset_thickening F i ν hs tube H j hη)

section Middle
variable {η R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c η R Φ) {Dm Sh : Set (Ambient d)}
  (P : SeamProfile F i ν hs tube j b c η R Φ Dm Sh) (hη : η ≤ b/32)
  (sub : Dm ⊆ roundedTubeBody F i ν hs tube b c)
include C P hη sub

/-- **In the slab the rounded middle is the nonpositive set of the rounding
function**, also at slab points outside the tube. -/
theorem slab_middle_iff {x : Ambient d} (hx : x ∈ cutSlabRegion F i ν hs tube j b η) :
    x ∈ Dm ↔ smoothMax (c*b) (U x + b/16) (V x) ≤ 0 := by
  have collar : x ∈ T → ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∃ t ∈ Ioo (-η) η, Φ (v,t) = x ∧ U x + b/16 = t := by
    intro hT
    have mem : x ∈ Φ '' (closedBall 0 R ×ˢ Ioo (-η) η) := by
      rw [C.image_eq F i ν hs tube H hη]
      exact ⟨hT,hx⟩
    obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := mem
    exact ⟨v,hv,t,ht,rfl,by rw [C.height v t ht]; ring⟩
  constructor
  · intro h
    obtain ⟨v,hv,t,ht,rfl,e⟩ := collar (sub h)
    rw [e]
    exact (P.middle v hv t ht).mp h
  · intro h
    have wall := (le_smoothMax_right (mul_pos H.hc0 H.hb) _ _).trans h
    obtain ⟨v,hv,t,ht,rfl,e⟩ := collar ((slab_tube_iff F i ν hs tube H j hη hx).mpr wall)
    rw [e] at h
    exact (P.middle v hv t ht).mpr h

/-- A frontier point of the closed rounded middle in the slab is on the
zero level of the rounding function. -/
theorem slab_frontier_zero (closed : IsClosed Dm) {x : Ambient d}
    (hx : x ∈ cutSlabRegion F i ν hs tube j b η) (fr : x ∈ frontier Dm) :
    smoothMax (c*b) (U x + b/16) (V x) = 0 := by
  have inD : x ∈ Dm := closed.frontier_subset fr
  have le := (slab_middle_iff F i ν hs tube H j C P hη sub hx).mp inD
  by_contra ne
  have lt := lt_of_le_of_ne le ne
  have contz : ContinuousOn (fun x => smoothMax (c*b) (U x + b/16) (V x))
      (cutSlabRegion F i ν hs tube j b η) :=
    (contDiff_smoothMax (c*b)).continuous.comp_continuousOn
      (continuousOn_slab F i ν hs tube H j hη)
  have openSet := contz.isOpen_inter_preimage (isOpen_cutSlabRegion_of_le F i ν hs tube H j hη)
    (isOpen_Iio (a := (0:ℝ)))
  have inner : x ∈ interior Dm := interior_maximal
    (fun y hy => (slab_middle_iff F i ν hs tube H j C P hη sub hy.1).mpr (le_of_lt hy.2))
    openSet ⟨hx,lt⟩
  exact fr.2 inner

/-- A tube point of the slab outside the rounded middle is within `c·b`
below the cut. -/
theorem lost_slab_height {x : Ambient d} (hx : x ∈ cutSlabRegion F i ν hs tube j b η)
    (hT : x ∈ T) (out : x ∉ Dm) : -(c*b) < U x + b/16 :=
  lost_height (mul_pos H.hc0 H.hb) ((slab_tube_iff F i ν hs tube H j hη hx).mp hT)
    (fun h => out ((slab_middle_iff F i ν hs tube H j C P hη sub hx).mpr h))

end Middle

/-- In the slab of width `b/48`, where the wall function is in
`[-b/12, b/32]`, the height and wall functions are smooth with surjective
differential. -/
theorem slab_submersion {x : Ambient d} (hx : x ∈ cutSlabRegion F i ν hs tube j b (b/48))
    (hV : V x ∈ Icc (-b/12) (b/32)) :
    x ∈ thickening s (F.boundaryMap '' rim i j) ∧
      Surjective (fderiv ℝ (cutWallCoordinates F i ν hs tube j b) x) := by
  have hb := H.hb
  obtain ⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩ := hx
  apply cut_wall_submersion_wide F i ν hs tube H j
  · change |U (ray (q,n))| ≤ b/12
    rw [slab_height F i ν hs tube H (by linarith : b/48 ≤ b/32) q hn,abs_le]
    constructor <;> linarith [hn.1,hn.2]
  · exact hV

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.profile_flat,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.profile_band,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.profile_cut,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lost_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.not_injective_into_kernel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_tube_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.continuousOn_slab,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_middle_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_frontier_zero,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lost_slab_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_submersion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_frontier_zero
