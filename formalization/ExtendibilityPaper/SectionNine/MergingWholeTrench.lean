import ExtendibilityPaper.SectionNine.MergingRoundedTubeBody
import ExtendibilityPaper.SectionNine.MergingSmoothRimDistancePatch

/-!
# The whole frontier of the rounded tube body

The rounded tube body is the parallel ball of depth `b/2` cut by the two
rounded trench inequalities. At distance at least `5b/8` from a rim its
rounded function equals the top function `height - b/2` exactly, and the two
rims are farther apart than `3b/4 + 5b/8`. Hence on the open normal tube of
the sphere the body is the sublevel of the single function
`wholeTrench = max` of the two rounded functions, which is `C∞` there: near a
rim it is that rim's rounded function, elsewhere it is the top function.

The frontier of the body is exactly the zero set of `wholeTrench` in the
tube. It is compact, the gradient has norm at least one third on it, and it
is the union of the two rounded patches and the far part of the offset
sphere. Only the convex ball is treated; nothing is claimed for the annuli.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall

section Generic

/-- Near a regular zero a scalar function takes positive values. -/
theorem exists_pos_near_regular_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (hφ : HasFDerivAt φ L x) (hL : L ≠ 0) (hx : φ x = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ z, dist z x < ε ∧ 0 < φ z := by
  obtain ⟨w₀,hw₀⟩ : ∃ w, L w ≠ 0 := by
    by_contra hall
    exact hL (ContinuousLinearMap.ext fun w => not_not.mp (not_exists.mp hall w))
  obtain ⟨w,hw⟩ : ∃ w, 0 < L w := by
    rcases lt_or_gt_of_ne hw₀ with h | h
    · exact ⟨-w₀,by rw [map_neg]; linarith⟩
    · exact ⟨w₀,h⟩
  have hwne : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hsmall := hφ.isLittleO.def (show 0 < L w/(2*‖w‖) by positivity)
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  set t := min δ ε/(2*‖w‖) with ht
  have htpos : 0 < t := by positivity
  have hdist : dist (x + t • w) x = t*‖w‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg htpos.le]
  have htw : t*‖w‖ = min δ ε/2 := by rw [ht]; field_simp
  have hmin : 0 < min δ ε := lt_min hδ hε
  refine ⟨x + t • w,?_,?_⟩
  · rw [hdist,htw]
    linarith [min_le_right δ ε]
  · have hb := hball (show dist (x + t • w) x < δ by
      rw [hdist,htw]; linarith [min_le_left δ ε])
    rw [hx,sub_zero,add_sub_cancel_left,map_smul,smul_eq_mul,Real.norm_eq_abs,norm_smul,
      Real.norm_of_nonneg htpos.le] at hb
    have hlow := (abs_le.mp hb).1
    have hhalf : L w/(2*‖w‖) * (t*‖w‖) = t * L w/2 := by field_simp
    rw [hhalf] at hlow
    nlinarith [mul_pos htpos hw]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- At distance at least `5b/8` from the rim the rounded function is exactly
the top function. No condition on the height is needed. -/
theorem roundedTrench_eq_seamTop_of_far {rim : Set (Ambient d)} {b c : ℝ} (hb : 0 < b)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32) {x : Ambient d} (far : 5*b/8 ≤ infDist x rim) :
    roundedTrench F ν tube rim b c x = seamTop F ν tube b x := by
  apply roundedTrench_eq_seamTop F ν tube hb hc0
  have sq := mul_self_le_mul_self (show 0 ≤ 5*b/8 by positivity) far
  rw [seamWall,seamTop,trenchFunction,div_add' _ _ _ hb.ne',div_le_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg b)]

end Generic

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The standing data: dimension at least two, the curvature bound of the
tame sphere, the scales, the separation of the caps and the reach of each rim. -/
structure TubeData (s b c : ℝ) : Prop where
  dim : 2 ≤ d
  curv : F.toImmersedRegion.CurvatureBound ν s
  hb : 0 < b
  hbs : b ≤ s/4
  hc0 : 0 < c
  hc1 : c ≤ 1/32
  sep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q
  reach : ∀ j, HasReach (F.boundaryMap '' rim i j) s

/-- The single defining function of the body on the normal tube. -/
def wholeTrench (b c : ℝ) (x : Ambient d) : ℝ :=
  max (roundedTrench F outN outTube (F.boundaryMap '' rim i false) b c x)
    (roundedTrench F outN outTube (F.boundaryMap '' rim i true) b c x)

theorem rimImage_subset_capImage (j : Bool) : F.boundaryMap '' rim i j ⊆ capImage F i j := by
  rintro _ ⟨n,hn,rfl⟩
  cases j with
  | false => exact ⟨n,(show n.val i = -1/2 from hn).le,rfl⟩
  | true => exact ⟨n,(show n.val i = 1/2 from hn).ge,rfl⟩

variable {b c : ℝ}

theorem wholeTrench_le_zero_iff {x : Ambient d} :
    wholeTrench F i ν hs tube b c x ≤ 0 ↔
      ∀ j, roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x ≤ 0 := by
  rw [wholeTrench,max_le_iff]
  exact ⟨fun h j => by cases j <;> [exact h.1; exact h.2],fun h => ⟨h false,h true⟩⟩

section Data
variable (H : TubeData F i ν s b c)
include H

/-- The distances to the two rims add up to at least the cap separation. -/
theorem rim_infDist_add (x : Ambient d) :
    s ≤ infDist x (F.boundaryMap '' rim i false) + infDist x (F.boundaryMap '' rim i true) := by
  obtain ⟨p,hp,hpd⟩ := (isCompact_rimImage F i false).exists_infDist_eq_dist
    (physical_rim_nonempty F i H.dim false) x
  obtain ⟨q,hq,hqd⟩ := (isCompact_rimImage F i true).exists_infDist_eq_dist
    (physical_rim_nonempty F i H.dim true) x
  have h := H.sep p (rimImage_subset_capImage F i false hp) q (rimImage_subset_capImage F i true hq)
  have tri := dist_triangle p x q
  rw [dist_comm p x] at tri
  linarith

/-- Within `3b/4` of one rim the other rim is at distance at least `5b/8`. -/
theorem far_other_rim {j : Bool} {x : Ambient d}
    (near : infDist x (F.boundaryMap '' rim i j) < 3*b/4) :
    5*b/8 ≤ infDist x (F.boundaryMap '' rim i (!j)) := by
  have h := rim_infDist_add F i ν H x
  have hb := H.hb
  have hbs := H.hbs
  cases j <;> simp only [Bool.not_false,Bool.not_true] <;> linarith

/-- Near a rim the defining function is that rim's rounded function. -/
theorem wholeTrench_eq_of_near {j : Bool} {x : Ambient d}
    (near : infDist x (F.boundaryMap '' rim i j) < 3*b/4) :
    wholeTrench F i ν hs tube b c x =
      roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x := by
  have other := roundedTrench_eq_seamTop_of_far F outN outTube H.hb H.hc0 H.hc1
    (far_other_rim F i ν H near)
  have le : seamTop F outN outTube b x ≤
      roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c x :=
    le_smoothMax_left (mul_pos H.hc0 H.hb) _ _
  rw [wholeTrench]
  cases j
  · exact max_eq_left (by simp only [Bool.not_false] at other; rw [other]; exact le)
  · exact max_eq_right (by simp only [Bool.not_true] at other; rw [other]; exact le)

/-- Away from both rims the defining function is the top function. -/
theorem wholeTrench_eq_top {x : Ambient d}
    (far : ∀ j, 5*b/8 ≤ infDist x (F.boundaryMap '' rim i j)) :
    wholeTrench F i ν hs tube b c x = seamTop F outN outTube b x := by
  rw [wholeTrench,roundedTrench_eq_seamTop_of_far F outN outTube H.hb H.hc0 H.hc1 (far false),
    roundedTrench_eq_seamTop_of_far F outN outTube H.hb H.hc0 H.hc1 (far true),max_self]

theorem wholeTrench_eventuallyEq_near {j : Bool} {x : Ambient d}
    (near : infDist x (F.boundaryMap '' rim i j) < 3*b/4) :
    wholeTrench F i ν hs tube b c =ᶠ[𝓝 x]
      roundedTrench F outN outTube (F.boundaryMap '' rim i j) b c := by
  filter_upwards [(continuous_infDist_pt _).continuousAt.eventually (eventually_lt_nhds near)]
    with z hz
  exact wholeTrench_eq_of_near F i ν hs tube H hz

theorem wholeTrench_eventuallyEq_top {x : Ambient d}
    (far : ∀ j, 5*b/8 < infDist x (F.boundaryMap '' rim i j)) :
    wholeTrench F i ν hs tube b c =ᶠ[𝓝 x] seamTop F outN outTube b := by
  filter_upwards [(continuous_infDist_pt _).continuousAt.eventually (eventually_gt_nhds (far false)),
    (continuous_infDist_pt _).continuousAt.eventually (eventually_gt_nhds (far true))] with z h₀ h₁
  exact wholeTrench_eq_top F i ν hs tube H (fun j => by cases j <;> [exact h₀.le; exact h₁.le])

omit H in
/-- Every point is within `3b/4` of a rim or farther than `5b/8` from both. -/
theorem near_or_far (hb : 0 < b) (x : Ambient d) :
    (∃ j, infDist x (F.boundaryMap '' rim i j) < 3*b/4) ∨
      ∀ j, 5*b/8 < infDist x (F.boundaryMap '' rim i j) := by
  by_cases h : ∃ j, infDist x (F.boundaryMap '' rim i j) < 3*b/4
  · exact Or.inl h
  · exact Or.inr fun j => by linarith [not_lt.mp (not_exists.mp h j)]

/-- A point within `3b/4` of a rim lies in the normal tube of the rim. -/
theorem mem_rim_tube_of_near {j : Bool} {x : Ambient d}
    (near : infDist x (F.boundaryMap '' rim i j) < 3*b/4) :
    x ∈ thickening s (F.boundaryMap '' rim i j) :=
  (mem_thickening_iff_infDist_lt (physical_rim_nonempty F i H.dim j)).mpr
    (by linarith [H.hb,H.hbs])

/-- The defining function is `C∞` on the open normal tube of the sphere. -/
theorem contDiffOn_wholeTrench :
    ContDiffOn ℝ ∞ (wholeTrench F i ν hs tube b c) (thickening s (range F.boundaryMap)) := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  rcases near_or_far F i H.hb x with ⟨j,near⟩ | far
  · have hf := contDiffOn_roundedTrench_rim F outN outTube i j curvOut hs (H.reach j) b c
    have hmem := mem_rim_tube_of_near F i ν H near
    exact ((hf x hmem).contDiffAt (isOpen_thickening.mem_nhds hmem)).congr_of_eventuallyEq
      (wholeTrench_eventuallyEq_near F i ν hs tube H near)
  · have htop : ContDiffAt ℝ ∞ (seamTop F outN outTube b) x :=
      (F.contDiffAt_signedNormalHeight outN outTube curvOut hx).sub contDiffAt_const
    exact htop.congr_of_eventuallyEq (wholeTrench_eventuallyEq_top F i ν hs tube H far)

/-- On the zero set in the tube the gradient has norm at least one third. -/
theorem wholeTrench_gradient {x : Ambient d} (hx : x ∈ thickening s (range F.boundaryMap))
    (hzero : wholeTrench F i ν hs tube b c x = 0) :
    1/3 ≤ ‖fderiv ℝ (wholeTrench F i ν hs tube b c) x‖ := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  rcases near_or_far F i H.hb x with ⟨j,near⟩ | far
  · rw [(wholeTrench_eventuallyEq_near F i ν hs tube H near).fderiv_eq]
    exact rounded_trench_gradient F outN outTube (isCompact_rimImage F i j)
      (physical_rim_nonempty F i H.dim j) (image_subset_range _ _) (H.reach j) curvOut H.hb H.hbs
      H.hc0 H.hc1 ⟨(wholeTrench_eq_of_near F i ν hs tube H near).symm.trans hzero,near⟩
  · rw [(wholeTrench_eventuallyEq_top F i ν hs tube H far).fderiv_eq]
    have hd : HasFDerivAt (seamTop F outN outTube b) _ x :=
      (F.hasFDerivAt_signedNormalHeight outN outTube curvOut hx).sub_const (b/2)
    rw [hd.fderiv,innerSL_apply_norm,(outN).norm_one]
    norm_num

/-! ### The body as a sublevel -/

/-- In the normal tube the body is the sublevel of the defining function. -/
theorem mem_roundedTubeBody_iff_of_tube {x : Ambient d}
    (hx : x ∈ thickening s (range F.boundaryMap)) :
    x ∈ roundedTubeBody F i ν hs tube b c ↔ wholeTrench F i ν hs tube b c x ≤ 0 := by
  rw [wholeTrench_le_zero_iff]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have top : seamTop F outN outTube b x ≤ 0 :=
    (le_smoothMax_left (mul_pos H.hc0 H.hb) _ _).trans (h false)
  have height : F.signedNormalHeight outN outTube x ≤ b/2 := by
    rw [seamTop] at top; linarith
  have dst := F.infDist_image_eq_max_outwardSignedDistance ν hs tube hx
  have bound : infDist x F.image ≤ b/2 := by
    rw [dst]
    exact max_le (by linarith [H.hb]) height
  exact (ENNReal.le_ofReal_iff_toReal_le
    (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset))
    (by linarith [H.hb])).mpr bound

/-- Away from both rims the body is the parallel ball. -/
theorem mem_roundedTubeBody_iff_of_far {x : Ambient d}
    (far : ∀ j, 5*b/8 ≤ infDist x (F.boundaryMap '' rim i j)) :
    x ∈ roundedTubeBody F i ν hs tube b c ↔ x ∈ cthickening (b/2) F.image := by
  refine ⟨fun h => h.1,fun h => ⟨h,fun j => ?_⟩⟩
  rw [roundedTrench_eq_seamTop_of_far F outN outTube H.hb H.hc0 H.hc1 (far j),seamTop]
  linarith [signedHeight_le_on_parallel_ball F ν hs tube (show 0 ≤ b/2 by linarith [H.hb]) h]

/-- A point of the parallel ball outside the normal tube is interior to the body. -/
theorem mem_interior_roundedTubeBody_of_not_tube {x : Ambient d}
    (hx : x ∈ cthickening (b/2) F.image) (hout : x ∉ thickening s (range F.boundaryMap)) :
    x ∈ interior (roundedTubeBody F i ν hs tube b c) := by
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
    exact (mem_roundedTubeBody_iff_of_far F i ν hs tube H
      (fun j => by cases j <;> [exact (show _ < _ from h₀).le; exact (show _ < _ from h₁).le])).mpr
      (self_subset_cthickening _ (interior_subset hz))
  · exact isOpen_interior.inter ((isOpen_lt continuous_const (continuous_infDist_pt _)).inter
      (isOpen_lt continuous_const (continuous_infDist_pt _)))
  · exact ⟨hint,
      (by linarith [hfar false] : 5*b/8 < infDist x (F.boundaryMap '' rim i false)),
      (by linarith [hfar true] : 5*b/8 < infDist x (F.boundaryMap '' rim i true))⟩

/-- The frontier of the body is exactly the zero set of the defining function
in the normal tube of the sphere. -/
theorem frontier_roundedTubeBody :
    frontier (roundedTubeBody F i ν hs tube b c) =
      {x | x ∈ thickening s (range F.boundaryMap) ∧ wholeTrench F i ν hs tube b c x = 0} := by
  have hsmooth := contDiffOn_wholeTrench F i ν hs tube H
  have hopen : IsOpen (thickening s (range F.boundaryMap)) := isOpen_thickening
  have hcont {x : Ambient d} (hx : x ∈ thickening s (range F.boundaryMap)) :
      ContinuousAt (wholeTrench F i ν hs tube b c) x :=
    (hsmooth.continuousOn x hx).continuousAt (hopen.mem_nhds hx)
  ext x
  constructor
  · rintro ⟨hcl,hni⟩
    have hP : x ∈ cthickening (b/2) F.image :=
      closure_minimal (fun _ h => h.1) isClosed_cthickening hcl
    have hx : x ∈ thickening s (range F.boundaryMap) := by
      by_contra hout
      exact hni (mem_interior_roundedTubeBody_of_not_tube F i ν hs tube H hP hout)
    refine ⟨hx,?_⟩
    rcases lt_trichotomy (wholeTrench F i ν hs tube b c x) 0 with neg | zero | pos
    · exfalso
      apply hni
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(hcont hx).eventually (eventually_lt_nhds neg),hopen.mem_nhds hx] with z hz hzt
      exact (mem_roundedTubeBody_iff_of_tube F i ν hs tube H hzt).mpr hz.le
    · exact zero
    · exfalso
      have hev : ∀ᶠ z in 𝓝 x, z ∉ roundedTubeBody F i ν hs tube b c := by
        filter_upwards [(hcont hx).eventually (eventually_gt_nhds pos),hopen.mem_nhds hx]
          with z hz hzt hzT
        exact absurd ((mem_roundedTubeBody_iff_of_tube F i ν hs tube H hzt).mp hzT) (not_le.mpr hz)
      obtain ⟨z,hzT,hzn⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hev).exists
      exact hzn hzT
  · rintro ⟨hx,hzero⟩
    refine ⟨subset_closure ((mem_roundedTubeBody_iff_of_tube F i ν hs tube H hx).mpr hzero.le),?_⟩
    intro hint
    have hnhds := Filter.inter_mem (mem_interior_iff_mem_nhds.mp hint) (hopen.mem_nhds hx)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hgrad := wholeTrench_gradient F i ν hs tube H hx hzero
    have hd : HasFDerivAt (wholeTrench F i ν hs tube b c) _ x :=
      (((hsmooth x hx).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hne : fderiv ℝ (wholeTrench F i ν hs tube b c) x ≠ 0 := by
      intro h0
      rw [h0,norm_zero] at hgrad
      norm_num at hgrad
    obtain ⟨z,hz,hpos⟩ := exists_pos_near_regular_zero hd hne hzero hε
    obtain ⟨hzT,hzt⟩ := hball hz
    exact absurd ((mem_roundedTubeBody_iff_of_tube F i ν hs tube H hzt).mp hzT) (not_le.mpr hpos)

/-- The body is closed. -/
theorem isClosed_roundedTubeBody : IsClosed (roundedTubeBody F i ν hs tube b c) := by
  apply isClosed_of_closure_subset
  intro x hcl
  by_contra hx
  have hfr : x ∈ frontier (roundedTubeBody F i ν hs tube b c) :=
    ⟨hcl,fun hint => hx (interior_subset hint)⟩
  rw [frontier_roundedTubeBody F i ν hs tube H] at hfr
  exact hx ((mem_roundedTubeBody_iff_of_tube F i ν hs tube H hfr.1).mpr hfr.2.le)

/-- The body is compact. -/
theorem isCompact_roundedTubeBody : IsCompact (roundedTubeBody F i ν hs tube b c) :=
  F.isCompact_image.cthickening.of_isClosed_subset (isClosed_roundedTubeBody F i ν hs tube H)
    fun _ h => h.1

/-- The frontier of the body is compact. -/
theorem isCompact_frontier_roundedTubeBody :
    IsCompact (frontier (roundedTubeBody F i ν hs tube b c)) :=
  (isCompact_roundedTubeBody F i ν hs tube H).of_isClosed_subset isClosed_frontier
    (isClosed_roundedTubeBody F i ν hs tube H).frontier_subset

/-- The frontier is the union of the two rounded patches and the part of the
offset sphere at distance at least `3b/4` from both rims. -/
theorem frontier_roundedTubeBody_eq_patches :
    frontier (roundedTubeBody F i ν hs tube b c) =
      (⋃ j, roundedTrenchPatch F outN outTube (F.boundaryMap '' rim i j) b c) ∪
        {x | x ∈ thickening s (range F.boundaryMap) ∧
          F.signedNormalHeight outN outTube x = b/2 ∧
          ∀ j, 3*b/4 ≤ infDist x (F.boundaryMap '' rim i j)} := by
  rw [frontier_roundedTubeBody F i ν hs tube H]
  ext x
  constructor
  · rintro ⟨hx,hzero⟩
    by_cases h : ∃ j, infDist x (F.boundaryMap '' rim i j) < 3*b/4
    · obtain ⟨j,near⟩ := h
      exact Or.inl (mem_iUnion.mpr ⟨j,
        (wholeTrench_eq_of_near F i ν hs tube H near).symm.trans hzero,near⟩)
    · have h' : ∀ j, 3*b/4 ≤ infDist x (F.boundaryMap '' rim i j) := fun j =>
        not_lt.mp (not_exists.mp h j)
      refine Or.inr ⟨hx,?_,h'⟩
      have htop := wholeTrench_eq_top F i ν hs tube H (x := x)
        (fun j => by linarith [h' j,H.hb])
      rw [hzero,seamTop] at htop
      linarith
  · rintro (hpatch | ⟨hx,height,far⟩)
    · obtain ⟨j,level,near⟩ := mem_iUnion.mp hpatch
      exact ⟨thickening_subset_of_subset s (image_subset_range _ _)
        (mem_rim_tube_of_near F i ν H near),
        (wholeTrench_eq_of_near F i ν hs tube H near).trans level⟩
    · refine ⟨hx,?_⟩
      rw [wholeTrench_eq_top F i ν hs tube H (x := x) (fun j => by linarith [far j,H.hb]),
        seamTop,height,sub_self]

end Data

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.roundedTrench_eq_seamTop_of_far,
      ``ExtendibilityPaper.SectionNine.StandardMerging.contDiffOn_wholeTrench,
      ``ExtendibilityPaper.SectionNine.StandardMerging.wholeTrench_gradient,
      ``ExtendibilityPaper.SectionNine.StandardMerging.mem_roundedTubeBody_iff_of_tube,
      ``ExtendibilityPaper.SectionNine.StandardMerging.frontier_roundedTubeBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isCompact_roundedTubeBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.isCompact_frontier_roundedTubeBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.frontier_roundedTubeBody_eq_patches] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
