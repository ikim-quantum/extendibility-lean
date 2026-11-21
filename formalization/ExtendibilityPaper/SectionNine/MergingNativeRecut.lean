import ExtendibilityPaper.SectionNine.MergingNativeRecutTransfer
import ExtendibilityPaper.SectionNine.MergingMarkedShellCollarChart
import ExtendibilityPaper.SectionNine.MergingNativeRoundSourceDisk

/-!
# The end disk with its cut lowered

The rounded filling `D` of an end of the merging tube is cut at the height
`7b/16` of the cap. In the whole-disk cut collar `Φ` of width `b/32` its
interior is `0 < smoothMax (c·b) (-t) (V (Φ (v,t)))`
(`filling_interior_iff`). This module moves that cut down by any amount
`0 ≤ ℓ ≤ b/100`, for a smoothing parameter `c ≤ 1/256`, by the weighted
vertical shear of the collar (`recutMotion`), and gives the resulting smooth
disk exactly. The drop may exceed the width `2·c·b` of the rounding of the
cut.

* `exists_annulus_in_filling`: the collar extends past the lateral wall, and
  a neighborhood of the closed cylinder outside the wall is in the interior
  of the filling.
* `exists_recut_motion`: the motion `Θ` (`RecutMotion`): a bijection of the
  ambient space, smooth with injective differential, the identity off the
  cylinder of radius `R + r₁`, preserving the fibers of that cylinder and
  the rounded tube; and the disk `D' = Θ ∘ D` with the description below.
* `exists_lowered_end`: a smooth disk `D'` with, over the closed ball of
  radius `R`,
  - `Φ (v,t) ∈ interior D' ↔ Φ (v,t + ℓ) ∈ interior D` for
    `-b/256 ≤ t + ℓ ≤ b/256`,
  - the column below `-b/256 - ℓ` in the interior of `D'` and the column
    above `b/256 - ℓ` outside it,
  with the collar past the wall in the interior of `D'`, and with `D'` and
  `D`, and their interiors, having the same points off the closed cylinder
  `Φ '' (closedBall 0 R × [-31b/1024,31b/1024])`.
* `exists_lowered_end_profile`: the same disk by the profile of the cut. Its
  interior in the collar is
  `0 < smoothMax (c·b) (-(t + ℓ)) (V (Φ (v,t + ℓ)))` wherever `t + ℓ` is in
  the collar; every slice at height at least `c·b - ℓ` is outside the
  interior of `D'`, and every slice at height at most `-(c·b) - ℓ` is in it.

The disk is constructed: it is `D` followed by the motion, which is smooth
and injective with injective differential on the whole ambient space. No
property of the motion other than these is assumed.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m] (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-- The re-cut motion of end `j`: a bijection of the ambient space, smooth
with injective differential, which is the identity off the cylinder of
radius `R + r₁` of the cut collar `Φ`, preserves the fibers of that cylinder
and preserves the rounded tube. The cylinder is in the end window. -/
structure RecutMotion (j : Bool) (b c R r₁ : ℝ)
    (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1))
    (Θ : Ambient (m+1) → Ambient (m+1)) : Prop where
  smooth : ∀ y, ContDiffAt ℝ ∞ Θ y
  regular : ∀ y, Injective (fderiv ℝ Θ y)
  bijective : Bijective Θ
  fixed : ∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) (R + r₁) ×ˢ
    Icc (-(31*b/1024)) (31*b/1024)) → Θ y = y
  fiber : ∀ v : normalHyperplane (capAxis i j), ‖v‖ ≤ R + r₁ →
    ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024), ∃ t' ∈ Icc (-(31*b/1024)) (31*b/1024),
      Θ (Φ (v,t)) = Φ (v,t')
  preserves : Θ '' roundedTubeBody F i ν hs tube b c = roundedTubeBody F i ν hs tube b c
  window : ∀ v : normalHyperplane (capAxis i j), ‖v‖ ≤ R + r₁ →
    ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024), Φ (v,t) ∈ cutEndWindow F i ν hs tube j b

variable {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool)
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "W" => cutEndWindow F i ν hs tube j b
local notation "T" => roundedTubeBody F i ν hs tube b c

variable {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)}
  (C : CutCollar F i ν hs tube j b c (b/32) R Φ)
include H C

/-- **Outside the wall the collar is in the filling.** A neighborhood of the
closed cylinder of half-height `31b/1024`, outside the ball of radius `R`, is
in the interior of an exact end filling and on the positive side of the
wall. -/
theorem exists_annulus_in_filling (hΦ : ContDiff ℝ ∞ Φ) (hR : 0 < R) (hc : c ≤ 1/128)
    {I₁ D : Set (Ambient (m+1))} (E : EndExact F i ν hs tube j b c I₁ D) :
    ∃ r₁ > 0, ∀ v : normalHyperplane (capAxis i j), R < ‖v‖ → ‖v‖ ≤ R + r₁ →
      ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024),
        Φ (v,t) ∈ interior D ∧ 0 < V (Φ (v,t)) ∧ Φ (v,t) ∈ W := by
  have hb := H.hb
  have hbs := H.hbs
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have openW := (exists_endSelector F i ν hs tube H j).1
  have openPre : IsOpen (Φ ⁻¹' W) := openW.preimage hΦ.continuous
  have compact : IsCompact (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
      Icc (-(31*b/1024)) (31*b/1024)) := (isCompact_closedBall 0 R).prod isCompact_Icc
  have sub : closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
      Icc (-(31*b/1024)) (31*b/1024) ⊆ Φ ⁻¹' W := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    exact collar_mem_window F i ν hs tube H j C le_rfl hv
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨δ,hδ,thick⟩ := compact.exists_thickening_subset_open openPre sub
  refine ⟨δ/2,by positivity,fun v far near t ht => ?_⟩
  have tI : t ∈ Ioo (-(b/32)) (b/32) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have vpos : 0 < ‖v‖ := hR.trans far
  have d1 : dist v ((R/‖v‖) • v) = ‖v‖ - R := by
    have diff : v - (R/‖v‖) • v = (1 - R/‖v‖) • v := by rw [sub_smul,one_smul]
    have nonneg : 0 ≤ 1 - R/‖v‖ := by
      rw [sub_nonneg,div_le_one vpos]
      exact far.le
    rw [dist_eq_norm,diff,norm_smul,Real.norm_of_nonneg nonneg,sub_mul,one_mul,
      div_mul_cancel₀ _ vpos.ne']
  have hW : Φ (v,t) ∈ W := by
    apply thick
    rw [mem_thickening_iff]
    refine ⟨((R/‖v‖) • v,t),⟨?_,ht⟩,?_⟩
    · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ vpos.ne']
    · have dd : dist ((v,t) : normalHyperplane (capAxis i j) × ℝ) ((R/‖v‖) • v,t) = ‖v‖ - R := by
        rw [Prod.dist_eq]
        change max (dist v ((R/‖v‖) • v)) (dist t t) = ‖v‖ - R
        rw [dist_self,max_eq_left dist_nonneg,d1]
      rw [dd]
      linarith
  have key := E.window _ hW
  have hW' := hW
  obtain ⟨q,hq,n,hn,eq,-⟩ := hW
  have ns : |n| < s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
  have nval : n = 7*b/16 + t := C.ray_height F i ν hs tube tI ns eq
  subst nval
  have wallPos : 0 < V (Φ (v,t)) := by
    by_contra no
    have wall : V (ray (q,7*b/16 + t)) ≤ 0 := by
      rw [eq]
      exact not_lt.mp no
    have inT : ray (q,7*b/16 + t) ∈ T :=
      mem_tube_of_wall_nonpos F i ν hs tube H j (interior_subset hq)
        (by
          rw [abs_le]
          constructor <;> linarith [tI.1,tI.2]) wall
    rw [eq] at inT
    have inBall := (C.mem_tube_iff F i ν hs tube tI ⟨q,interior_subset hq,eq⟩).mp inT
    rw [mem_closedBall,dist_zero_right] at inBall
    linarith
  refine ⟨key.mpr ?_,wallPos,hW'⟩
  have hU := C.height v t tI
  have inner : smoothMax (c*b) (seamTop F outN outTube b (Φ (v,t))) (-V (Φ (v,t))) < 0 := by
    rw [hU]
    by_cases g : -V (Φ (v,t)) ≤ -b/16 + t + c*b
    · have := CutReassembly.smoothMax_le_left_add pos g
      linarith [ht.2]
    · rw [smoothMax_of_ge pos (not_le.mp g).le]
      linarith
  exact (smoothMin_le_right pos _ _).trans_lt inner

/-- **The re-cut motion and the end disk with its cut lowered by `ℓ`.** The
disk `D'` is `D` followed by the motion `Θ`. -/
theorem exists_recut_motion (hΦ : ContDiff ℝ ∞ Φ) (hR : 0 < R) (hc : c ≤ 1/256)
    {O I₁ : Set (Ambient (m+1))} (buf : cthickening b (capImage F i j) ⊆ O)
    (D : SmoothDiskEmbedding (m+1)) (E : EndExact F i ν hs tube j b c I₁ D.image)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓb : ℓ ≤ b/100) :
    ∃ r₁ > 0, ∃ Θ : Ambient (m+1) → Ambient (m+1), RecutMotion F i ν hs tube j b c R r₁ Φ Θ ∧
    ∃ D' : SmoothDiskEmbedding (m+1), (∀ x, D'.map x = Θ (D.map x)) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t : ℝ,
        -(b/256) ≤ t + ℓ → t + ℓ ≤ b/256 →
          (Φ (v,t) ∈ interior D'.image ↔ Φ (v,t + ℓ) ∈ interior D.image)) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/32)) (b/32),
        t ≤ -(b/256) - ℓ → Φ (v,t) ∈ interior D'.image) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/32)) (b/32),
        b/256 - ℓ ≤ t → Φ (v,t) ∉ interior D'.image) ∧
      (∀ v : normalHyperplane (capAxis i j), R < ‖v‖ → ‖v‖ ≤ R + r₁ →
        ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024), Φ (v,t) ∈ interior D'.image) ∧
      (∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ D'.image ↔ y ∈ D.image)) ∧
      (∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ interior D'.image ↔ y ∈ interior D.image)) := by
  classical
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/256 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hc128 : c ≤ 1/128 := by linarith
  have ksum : b/256 + 4*(27*b/4096) = 31*b/1024 := by ring
  let : Fact (Module.finrank ℝ (Ambient (m+1)) = m+1) := ⟨by simp [Ambient]⟩
  have hfin : Module.finrank ℝ (normalHyperplane (capAxis i j) × ℝ) =
      Module.finrank ℝ (Ambient (m+1)) :=
    (normalFrame (capAxis i j) (capAxis_norm i j)).toLinearEquiv.finrank_eq
  obtain ⟨e,hes,val,hesm,heism⟩ := CutUndo.exists_chart_of_injOn_immersion hfin hΦ
    (isOpen_univ.prod isOpen_Ioo) C.injOn (fun p hp => C.immersion p.1 p.2 hp.2)
  obtain ⟨r₁,hr₁,annulus⟩ := exists_annulus_in_filling F i ν hs tube H j C hΦ hR hc128 E
  let w : ContDiffBump (0 : normalHyperplane (capAxis i j)) := ⟨R,R + r₁,hR,by linarith⟩
  have coe : (e : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)) = Φ := funext val
  have P : RecutData e (w : normalHyperplane (capAxis i j) → ℝ) (b/256) (27*b/4096) ℓ (b/32) R
      (R + r₁) :=
    { src := hes
      se := hesm
      si := heism
      immersion := fun p hp => by
        rw [coe]
        rw [hes] at hp
        exact C.immersion p.1 p.2 hp.2
      hw := by positivity
      hk := by positivity
      hη := by linarith
      hℓ := hℓ
      hℓw := by linarith
      sν := w.contDiff
      ν0 := fun v => w.nonneg
      ν1 := fun v => w.le_one
      one := fun v hv => w.one_of_mem_closedBall (by
        rw [mem_closedBall,dist_zero_right]
        exact hv)
      zero := fun v hv => w.zero_of_le_dist (by
        rw [dist_zero_right]
        exact hv) }
  obtain ⟨D',hD'⟩ := exists_disk_comp D
    (recutMotion e (w : normalHyperplane (capAxis i j) → ℝ) (b/256) (27*b/4096) ℓ)
    (fun y _ => P.contDiffAt y) (fun y _ => P.regular y) P.injective.injOn
  have img : D'.image = recutMotion e (w : normalHyperplane (capAxis i j) → ℝ) (b/256)
      (27*b/4096) ℓ '' D.image := disk_comp_image hD'
  have int : interior D'.image = recutMotion e (w : normalHyperplane (capAxis i j) → ℝ) (b/256)
      (27*b/4096) ℓ '' interior D.image := disk_comp_interior hD' P.injective.injOn
  have nrm : ∀ {v : normalHyperplane (capAxis i j)}, v ∈ closedBall (0 : _) R → ‖v‖ ≤ R :=
    fun h => by rwa [mem_closedBall,dist_zero_right] at h
  have cyl : Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
      Icc (-(31*b/1024)) (31*b/1024)) = e '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
      Icc (-(31*b/1024)) (31*b/1024)) := by rw [coe]
  have annI : ∀ v : normalHyperplane (capAxis i j), R < ‖v‖ → ‖v‖ ≤ R + r₁ →
      ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024), e (v,t) ∈ interior D.image :=
    fun v h1 h2 t ht => by
      rw [val]
      exact (annulus v h1 h2 t ht).1
  have offP : ∀ S : Set (Ambient (m+1)),
      (∀ v : normalHyperplane (capAxis i j), R < ‖v‖ → ‖v‖ ≤ R + r₁ →
        ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024), e (v,t) ∈ S) →
      ∀ y, y ∉ e '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Icc (-(31*b/1024)) (31*b/1024)) →
        (y ∈ recutMotion e (w : normalHyperplane (capAxis i j) → ℝ) (b/256) (27*b/4096) ℓ '' S ↔
          y ∈ S) := by
    intro S ann y hy
    rw [← ksum] at ann hy
    exact P.mem_image_off S ann hy
  have deepIn : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t' ∈ Ioo (-(b/32)) (b/32), t' ≤ -(b/256) → e (v,t') ∈ interior D.image := by
    intro v hv t' ht' low
    rw [val,filling_interior_iff F i ν hs tube H j C le_rfl hc128 buf E hv ht']
    exact lt_of_lt_of_le (by linarith) (le_smoothMax_left pos _ _)
  have highOut : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t' ∈ Ioo (-(b/32)) (b/32), b/256 ≤ t' → e (v,t') ∉ interior D.image := by
    intro v hv t' ht' high
    rw [val,filling_interior_iff F i ν hs tube H j C le_rfl hc128 buf E hv ht',not_lt]
    exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith)
      (C.wall_nonpos F i ν hs tube H.hc0 hb hv ht') (Or.inl (by linarith))
  have offInt : ∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
      Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ interior D'.image ↔ y ∈ interior D.image) := by
    intro y hy
    rw [cyl] at hy
    rw [int]
    exact offP _ annI y hy
  have motion : RecutMotion F i ν hs tube j b c R r₁ Φ
      (recutMotion e (w : normalHyperplane (capAxis i j) → ℝ) (b/256) (27*b/4096) ℓ) :=
    { smooth := P.contDiffAt
      regular := P.regular
      bijective := P.bijective
      fixed := by
        intro y hy
        rw [← ksum,← coe] at hy
        exact P.eq_self hy
      fiber := by
        intro v hv t ht
        rw [← ksum] at ht ⊢
        refine ⟨t - w v * recutDrop (b/256) (27*b/4096) ℓ t,
          recutShear_snd_mem_Icc P.hw P.hk P.hℓ P.hℓw P.ν0 P.ν1 (p := (v,t)) ht.1 ht.2,?_⟩
        rw [← val (v,t),← val]
        exact P.apply ⟨by linarith [ht.1],by linarith [ht.2]⟩
      preserves := by
        apply P.image_eq_of_saturated
        intro v hv t ht t' ht' hT
        rw [ksum] at ht ht'
        rw [val] at hT ⊢
        by_cases far : R < ‖v‖
        · have wpos := (annulus v far hv t ht).2.1
          have neg : V (Φ (v,t)) ≤ 0 := (le_smoothMax_right pos _ _).trans (hT.2 j)
          linarith
        · have hv' : v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R := by
            rw [mem_closedBall,dist_zero_right]
            exact not_lt.mp far
          exact (C.over_cap F i ν hs tube hv'
            ⟨by linarith [ht'.1],by linarith [ht'.2]⟩).choose_spec.2.2
      window := by
        intro v hv t ht
        by_cases far : R < ‖v‖
        · exact (annulus v far hv t ht).2.2
        · exact collar_mem_window F i ν hs tube H j C le_rfl (by
            rw [mem_closedBall,dist_zero_right]
            exact not_lt.mp far) ⟨by linarith [ht.1],by linarith [ht.2]⟩ }
  refine ⟨r₁,hr₁,_,motion,D',hD',?_,?_,?_,?_,?_,offInt⟩
  · intro v hv t lo hi
    rw [int,← val (v,t),← val (v,t + ℓ)]
    exact P.mem_image_band _ (nrm hv) lo hi
  · intro v hv t ht low
    rw [int,← val (v,t)]
    exact P.mem_image_low _ (nrm hv) ht low (deepIn v hv)
  · intro v hv t ht high
    rw [int,← val (v,t)]
    exact P.not_mem_image_high _ (nrm hv) ht high (highOut v hv)
  · intro v far near t ht
    refine (offInt _ ?_).mpr (annulus v far near t ht).1
    rintro ⟨⟨v',t'⟩,⟨hv',ht'⟩,eq⟩
    have same := C.injOn (show (v',t') ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ
        Ioo (-(b/32)) (b/32) from ⟨trivial,by linarith [ht'.1],by linarith [ht'.2]⟩)
      (show (v,t) ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/32)) (b/32) from
        ⟨trivial,by linarith [ht.1],by linarith [ht.2]⟩) eq
    have ev : v' = v := congrArg Prod.fst same
    rw [ev] at hv'
    linarith [nrm hv']
  · intro y hy
    rw [cyl] at hy
    rw [img]
    exact offP _ (fun v h1 h2 t ht => interior_subset (annI v h1 h2 t ht)) y hy

/-- **The end disk with its cut lowered by `ℓ`.** -/
theorem exists_lowered_end (hΦ : ContDiff ℝ ∞ Φ) (hR : 0 < R) (hc : c ≤ 1/256)
    {O I₁ : Set (Ambient (m+1))} (buf : cthickening b (capImage F i j) ⊆ O)
    (D : SmoothDiskEmbedding (m+1)) (E : EndExact F i ν hs tube j b c I₁ D.image)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓb : ℓ ≤ b/100) :
    ∃ r₁ > 0, ∃ D' : SmoothDiskEmbedding (m+1),
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t : ℝ,
        -(b/256) ≤ t + ℓ → t + ℓ ≤ b/256 →
          (Φ (v,t) ∈ interior D'.image ↔ Φ (v,t + ℓ) ∈ interior D.image)) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/32)) (b/32),
        t ≤ -(b/256) - ℓ → Φ (v,t) ∈ interior D'.image) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/32)) (b/32),
        b/256 - ℓ ≤ t → Φ (v,t) ∉ interior D'.image) ∧
      (∀ v : normalHyperplane (capAxis i j), R < ‖v‖ → ‖v‖ ≤ R + r₁ →
        ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024), Φ (v,t) ∈ interior D'.image) ∧
      (∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ D'.image ↔ y ∈ D.image)) ∧
      (∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ interior D'.image ↔ y ∈ interior D.image)) := by
  obtain ⟨r₁,hr₁,Θ,-,D',-,rest⟩ :=
    exists_recut_motion F i ν hs tube H j C hΦ hR hc buf D E hℓ hℓb
  exact ⟨r₁,hr₁,D',rest⟩

/-- **The lowered end disk by the profile of its cut.** The cut of `D'` is
the cut of `D` at the height `-ℓ` of the collar: the interior of `D'` is the
positive set of the rounding profile at the height `t + ℓ`; over the closed
ball every slice at height at least `c·b - ℓ` is outside the interior and
every slice at height at most `-(c·b) - ℓ` is in it; past the wall the
collar is in the interior. -/
theorem exists_lowered_end_profile (hΦ : ContDiff ℝ ∞ Φ) (hR : 0 < R) (hc : c ≤ 1/256)
    {O I₁ : Set (Ambient (m+1))} (buf : cthickening b (capImage F i j) ⊆ O)
    (D : SmoothDiskEmbedding (m+1)) (E : EndExact F i ν hs tube j b c I₁ D.image)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓb : ℓ ≤ b/100) :
    ∃ r₁ > 0, ∃ Θ : Ambient (m+1) → Ambient (m+1), RecutMotion F i ν hs tube j b c R r₁ Φ Θ ∧
    ∃ D' : SmoothDiskEmbedding (m+1), (∀ x, D'.map x = Θ (D.map x)) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/32)) (b/32),
        t + ℓ < b/32 → (Φ (v,t) ∈ interior D'.image ↔
          0 < smoothMax (c*b) (-(t + ℓ)) (V (Φ (v,t + ℓ))))) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/32)) (b/32),
        c*b - ℓ ≤ t → Φ (v,t) ∉ interior D'.image) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/32)) (b/32),
        t ≤ -(c*b) - ℓ → Φ (v,t) ∈ interior D'.image) ∧
      (∀ v : normalHyperplane (capAxis i j), R < ‖v‖ → ‖v‖ ≤ R + r₁ →
        ∀ t ∈ Icc (-(31*b/1024)) (31*b/1024), Φ (v,t) ∈ interior D'.image) ∧
      (∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ D'.image ↔ y ∈ D.image)) ∧
      (∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ interior D'.image ↔ y ∈ interior D.image)) := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/256 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hc128 : c ≤ 1/128 := by linarith
  obtain ⟨r₁,hr₁,Θ,motion,D',hD',band,low,high,ann,off,offInt⟩ :=
    exists_recut_motion F i ν hs tube H j C hΦ hR hc buf D E hℓ hℓb
  have old : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t ∈ Ioo (-(b/32)) (b/32), (Φ (v,t) ∈ interior D.image ↔
        0 < smoothMax (c*b) (-t) (V (Φ (v,t)))) :=
    fun v hv t ht => filling_interior_iff F i ν hs tube H j C le_rfl hc128 buf E hv ht
  have wall : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t ∈ Ioo (-(b/32)) (b/32), V (Φ (v,t)) ≤ 0 :=
    fun v hv t ht => C.wall_nonpos F i ν hs tube H.hc0 hb hv ht
  refine ⟨r₁,hr₁,Θ,motion,D',hD',?_,?_,?_,ann,off,offInt⟩
  · intro v hv t ht top
    have up : t + ℓ ∈ Ioo (-(b/32)) (b/32) := ⟨by linarith [ht.1],top⟩
    by_cases lo : t ≤ -(b/256) - ℓ
    · exact iff_of_true (low v hv t ht lo)
        (lt_of_lt_of_le (by linarith) (le_smoothMax_left pos _ _))
    · by_cases hi : t + ℓ ≤ b/256
      · rw [band v hv t (by linarith) hi,old v hv _ up]
      · refine iff_of_false (high v hv t ht (by linarith)) (not_lt.mpr ?_)
        exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith) (wall v hv _ up)
          (Or.inl (by linarith))
  · intro v hv t ht above
    by_cases hi : b/256 - ℓ ≤ t
    · exact high v hv t ht hi
    · have up : t + ℓ ∈ Ioo (-(b/32)) (b/32) := ⟨by linarith [ht.1],by linarith⟩
      rw [band v hv t (by linarith) (by linarith),old v hv _ up,not_lt]
      exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith) (wall v hv _ up)
        (Or.inl (by linarith))
  · intro v hv t ht below
    by_cases lo : t ≤ -(b/256) - ℓ
    · exact low v hv t ht lo
    · have up : t + ℓ ∈ Ioo (-(b/32)) (b/32) := ⟨by linarith [ht.1],by linarith⟩
      rw [band v hv t (by linarith) (by linarith),old v hv _ up]
      exact lt_of_lt_of_le (by linarith) (le_smoothMax_left pos _ _)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_annulus_in_filling,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_recut_motion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_lowered_end,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_lowered_end_profile] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
