import ExtendibilityPaper.SectionNine.MergingFullCutCollarPlanar
import ExtendibilityPaper.SectionNine.MergingCutCornerChart

/-!
# The whole-disk product collar across each physical cut of the merging tube

For each cap `j` of the merging bridge, the actual rounded tube is cut at
the height `U = -b/16`, i.e. at normal height `7b/16`. This module proves one
product collar of the entire closed cutting disk:

* `exists_full_cut_collar`: a width `η > 0`, a radius `R > 0` and one map
  `Φ : hyperplane × ℝ → ambient`, `C∞`, injective and with injective
  differential on `hyperplane × (-η,η)`, such that for every `|t| < η`
  - `Φ(·,t)` has height coordinate `U = -b/16 + t`;
  - the slice `Φ(closedBall 0 R × {t})` is exactly the cap-side portion of
    the actual rounded tube at normal height `7b/16 + t`;
  - the lateral boundary `sphere 0 R × {t}` lies on the wall `V_j = 0`;
  - on the closed disk the sign of `t` selects the piece: the point lies in
    the middle piece iff `t ≤ 0` and in the end piece iff `0 ≤ t`.
* `CutCollar.cut_disk`: the slice `t = 0` is the physical cutting disk of
  `material_cut_decomposition`.
* `exists_full_cut_collars`: one width serves both caps.

The map is the planar cut family of `MergingFullCutCollarPlanar` followed by
the signed-normal coordinates of `F` over the stereographic chart of the cap.
The hyperplane and the ambient space have the same dimension, so an injective
immersion of the open product is an open embedding.

Not proved here: the smooth type of the two rounded pieces, anything about
generic bridges, and the quantum readout.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-! ### The smooth maximum below its first argument -/

private theorem softPlus_le_add_one {x : ℝ} (hx : -1 ≤ x) : softPlus x ≤ x + 1 := by
  have hanti : Antitone (fun y : ℝ => softPlus y - y) := by
    apply antitone_of_deriv_nonpos (differentiable_softPlus.sub differentiable_id)
    intro y
    rw [((hasDerivAt_softPlus y).sub (hasDerivAt_id y)).deriv]
    linarith [softStep_le_one y]
  have h := hanti hx
  simp only [softPlus_of_le (le_refl (-1 : ℝ))] at h
  linarith

private theorem smoothMax_le_left_add {ε u v : ℝ} (hε : 0 < ε) (h : v ≤ u + ε) :
    smoothMax ε u v ≤ u + ε := by
  rw [smoothMax]
  have hx : -1 ≤ (u - v)/ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hmul := mul_le_mul_of_nonneg_left (softPlus_le_add_one hx) hε.le
  rw [mul_add,mul_div_cancel₀ _ hε.ne'] at hmul
  linarith

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

include F in
private theorem mem_cap_iff_stereo (j : Bool) (q : Boundary d) :
    q ∈ cap i j ↔ ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) capRadius,
      inverseStereoSphere (capAxis i j) (capAxis_norm i j) v = q := by
  have hcap := cap_stereographic F i j
  constructor
  · intro hq
    have hmem : F.boundaryMap q ∈ capImage F i j := ⟨q,hq,rfl⟩
    rw [← hcap] at hmem
    obtain ⟨v,hv,hveq⟩ := hmem
    exact ⟨v,hv,F.boundaryMap_injective hveq⟩
  · rintro ⟨v,hv,rfl⟩
    have hmem : F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v ∈
        capImage F i j := by
      rw [← hcap]
      exact ⟨v,hv,rfl⟩
    obtain ⟨q',hq',hqeq⟩ := hmem
    have : q' = inverseStereoSphere (capAxis i j) (capAxis_norm i j) v :=
      F.boundaryMap_injective hqeq
    exact this ▸ hq'

private theorem mem_offset_iff {r : ℝ} (hr : 0 ≤ r) (x : Ambient d) :
    x ∈ cthickening r F.image ↔ infDist x F.image ≤ r :=
  ENNReal.le_ofReal_iff_toReal_le
    (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) hr

/-- **The whole-disk product collar across the cut of cap `j`.** The map
`Φ` is a jointly smooth injective immersion of `hyperplane × (-η,η)`; its
slices over the closed ball of radius `R` are the cap-side portions of the
actual rounded tube at the heights `7b/16 + t`. -/
structure CutCollar (j : Bool) (b c η R : ℝ)
    (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d) : Prop where
  /-- Joint smoothness on the open product. -/
  smooth : ContDiffOn ℝ ∞ Φ (univ ×ˢ Ioo (-η) η)
  /-- Injectivity on the open product. -/
  injOn : InjOn Φ (univ ×ˢ Ioo (-η) η)
  /-- The differential is injective at every point of the open product. -/
  immersion : ∀ v, ∀ t ∈ Ioo (-η) η, Injective (fderiv ℝ Φ (v,t))
  /-- The collar parameter is the height coordinate measured from the cut. -/
  height : ∀ v, ∀ t ∈ Ioo (-η) η, seamTop F outN outTube b (Φ (v,t)) = -b/16 + t
  /-- The disk slices are the cap-side portions of the actual rounded tube. -/
  slice : ∀ t ∈ Ioo (-η) η, Φ '' (closedBall 0 R ×ˢ {t}) =
    (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ roundedTubeBody F i ν hs tube b c
  /-- The lateral boundary lies on the unrounded wall. -/
  wall : ∀ v ∈ sphere (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
    seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) = 0
  /-- The nonpositive side is the middle piece. -/
  middle : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
    (Φ (v,t) ∈ roundedTubeBody F i ν hs tube b c ∩ centralCutRegion F i ν hs tube b ↔ t ≤ 0)
  /-- The nonnegative side is the end piece. -/
  ends : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
    (Φ (v,t) ∈ roundedTubeBody F i ν hs tube b c ∩ raisedEndCaps F i ν hs tube b ↔ 0 ≤ t)

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c
include H

/-! ### The slices of the actual tube -/

/-- On the raised cap at any height within `b/32` of the cut, the actual
rounded tube is one closed superlevel of the squared rim distance. -/
theorem cut_slice_point (j : Bool) {q : Boundary d} (hq : q ∈ cap i j) {τ : ℝ}
    (hτ : |τ| ≤ b/32) :
    F.outerBoundaryMap ν hs tube (7*b/16 + τ) q ∈ T ↔
      b^2/4 + b*τ ≤ infDist (F.outerBoundaryMap ν hs tube (7*b/16 + τ) q)
        (F.boundaryMap '' rim i j) ^ 2 := by
  obtain ⟨τlo,τhi⟩ := abs_le.mp hτ
  have hb := H.hb
  have hbs := H.hbs
  have hn : 0 < 7*b/16 + τ := by linarith
  have hns : 7*b/16 + τ < s := by linarith
  let x := F.outerBoundaryMap ν hs tube (7*b/16 + τ) q
  let Γ := F.boundaryMap '' rim i j
  have height : F.signedNormalHeight outN outTube x = 7*b/16 + τ :=
    F.signedNormalHeight_normalTube outN outTube q (7*b/16 + τ) (by rwa [abs_of_pos hn])
  have near : dist x (F.boundaryMap q) = 7*b/16 + τ :=
    (F.toImmersedRegion.normalTube_dist outN q (7*b/16 + τ)).trans (abs_of_pos hn)
  have inside : x ∈ thickening s (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨_,mem_range_self _,near ▸ hns⟩
  have far : 5*b/8 ≤ infDist x (F.boundaryMap '' rim i (!j)) := by
    apply (le_infDist (physical_rim_nonempty F i H.dim (!j))).mpr
    intro y hy
    have hc := rimImage_subset_capImage F i (!j) hy
    have sep : s ≤ dist (F.boundaryMap q) y := by
      cases j
      · exact H.sep _ ⟨q,hq,rfl⟩ _ hc
      · exact dist_comm y _ ▸ H.sep _ hc _ ⟨q,hq,rfl⟩
    have tri := dist_triangle y x (F.boundaryMap q)
    rw [near,dist_comm y x,dist_comm y (F.boundaryMap q)] at tri
    linarith
  let u := seamTop F outN outTube b x
  let v := seamWall F outN outTube Γ b x
  have hu : u = -b/16 + τ := by
    dsimp [u,seamTop]
    rw [height]
    ring
  have margin : c*b ≤ b/32 := by linarith [mul_le_mul_of_nonneg_right H.hc1 hb.le]
  have pos := mul_pos H.hc0 hb
  have rnon : roundedTrench F outN outTube Γ b c x ≤ 0 ↔ v ≤ 0 := by
    change smoothMax (c*b) u v ≤ 0 ↔ v ≤ 0
    refine ⟨(le_smoothMax_right pos _ _).trans,fun hv => ?_⟩
    by_cases h : u + c*b ≤ v
    · rwa [smoothMax_of_ge pos h]
    · exact (smoothMax_le_left_add pos (by linarith)).trans (by linarith)
  change x ∈ _ ↔ _
  rw [mem_roundedTubeBody_iff_of_tube F i ν hs tube H inside,wholeTrench_le_zero_iff]
  have own : (∀ k, roundedTrench F outN outTube (F.boundaryMap '' rim i k) b c x ≤ 0) ↔ v ≤ 0 := by
    refine ⟨fun h => rnon.mp (h j),fun hv k => ?_⟩
    by_cases eq : k = j
    · exact eq ▸ rnon.mpr hv
    · have e : k = !j := by cases k <;> cases j <;> simp_all
      rw [e,roundedTrench_eq_seamTop_of_far F outN outTube hb H.hc0 H.hc1 far]
      change u ≤ 0
      linarith
  rw [own]
  dsimp [v,seamWall,trenchFunction]
  rw [height,div_le_iff₀ hb]
  dsimp [x,Γ]
  constructor <;> intro h <;> nlinarith

/-- The planar slice is carried by the chart onto the cap-side portion of the
actual tube at the same height. -/
theorem cut_slice_image (j : Bool) {τ : ℝ} (hτ : |τ| ≤ b/32) :
    (fun w => cutChart F i ν hs tube j b (w,τ)) '' cutPlanar F i ν hs tube j b τ =
      (F.outerBoundaryMap ν hs tube (7*b/16 + τ) '' cap i j) ∩ T := by
  ext x
  constructor
  · rintro ⟨w,⟨hw,hlev⟩,rfl⟩
    have hq : inverseStereoSphere (capAxis i j) (capAxis_norm i j) w ∈ cap i j :=
      (mem_cap_iff_stereo F i j _).mpr ⟨w,hw,rfl⟩
    have hlev' : b^2/4 + b*τ - infDist (F.outerBoundaryMap ν hs tube (7*b/16 + τ)
        (inverseStereoSphere (capAxis i j) (capAxis_norm i j) w))
        (F.boundaryMap '' rim i j) ^ 2 ≤ 0 := hlev
    exact ⟨⟨_,hq,rfl⟩,(cut_slice_point F i ν hs tube H j hq hτ).mpr (by linarith)⟩
  · rintro ⟨⟨q,hq,rfl⟩,hT⟩
    obtain ⟨w,hw,rfl⟩ := (mem_cap_iff_stereo F i j q).mp hq
    have hlev := (cut_slice_point F i ν hs tube H j hq hτ).mp hT
    refine ⟨w,⟨hw,?_⟩,rfl⟩
    change b^2/4 + b*τ - infDist (F.outerBoundaryMap ν hs tube (7*b/16 + τ)
      (inverseStereoSphere (capAxis i j) (capAxis_norm i j) w))
      (F.boundaryMap '' rim i j) ^ 2 ≤ 0
    linarith

/-- On the cap-side tube points near the cut, the height decides the piece. -/
theorem cut_piece_tests (j : Bool) {q : Boundary d} (hq : q ∈ cap i j) {τ : ℝ}
    (hτ : |τ| ≤ b/32) (hT : F.outerBoundaryMap ν hs tube (7*b/16 + τ) q ∈ T) :
    (F.outerBoundaryMap ν hs tube (7*b/16 + τ) q ∈ centralCutRegion F i ν hs tube b ↔ τ ≤ 0) ∧
      (F.outerBoundaryMap ν hs tube (7*b/16 + τ) q ∈ raisedEndCaps F i ν hs tube b ↔ 0 ≤ τ) := by
  obtain ⟨τlo,τhi⟩ := abs_le.mp hτ
  have hb := H.hb
  have hbs := H.hbs
  have hn : 0 < 7*b/16 + τ := by linarith
  have hn' : |7*b/16 + τ| < s := by
    rw [abs_of_pos hn]
    linarith
  have dist : infDist (F.outerBoundaryMap ν hs tube (7*b/16 + τ) q) F.image = 7*b/16 + τ :=
    (F.infDist_image_normalRay ν hs tube q (7*b/16 + τ) hn').trans (max_eq_right hn.le)
  refine ⟨⟨fun hm => ?_,fun hle => ?_⟩,⟨?_,fun h => ?_⟩⟩
  · by_contra hpos
    rw [not_le] at hpos
    have := cap_height_eq_cut_of_mem_middle F i ν hs tube H hq (n := 7*b/16 + τ)
      ⟨by linarith,by linarith⟩ hT hm
    linarith
  · exact Or.inl ((mem_offset_iff F (by positivity) _).mpr (dist.trans_le (by linarith)))
  · rintro ⟨k,p,-,t,slab,eq⟩
    have ht : |t| < s := by
      rw [abs_of_pos (by linarith [slab.1])]
      linarith [slab.2]
    have id : (p,t) = (q,7*b/16 + τ) :=
      outTube ⟨trivial,abs_lt.mp ht⟩ ⟨trivial,abs_lt.mp hn'⟩ eq
    have e : t = 7*b/16 + τ := congrArg Prod.snd id
    linarith [slab.1]
  · exact ⟨j,q,hq,_,⟨by linarith,by linarith⟩,rfl⟩

/-! ### The collar -/

/-- **Whole-disk product collar across the physical cut of cap `j`.** -/
theorem exists_full_cut_collar (j : Bool) :
    ∃ η > 0, ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d,
      CutCollar F i ν hs tube j b c η R Φ := by
  obtain ⟨η,hη,hηb,R,hR,M,hM,hdiffeo,himg,hwall⟩ := exists_planar_cut_family F i ν hs tube j H
  have hb := H.hb
  have hbs := H.hbs
  have hstrip : ∀ t ∈ Ioo (-η) η, |t| ≤ b/32 := fun t ht => (abs_lt.mpr ht).le.trans hηb
  have habs : ∀ t ∈ Ioo (-η) η, |7*b/16 + t| < s := by
    intro t ht
    obtain ⟨lo,hi⟩ := abs_le.mp (hstrip t ht)
    rw [abs_of_pos (by linarith)]
    linarith
  have hcurv := F.outwardNormal_curvatureBound ν hs tube H.curv
  let Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d :=
    fun p => cutChart F i ν hs tube j b (M (p.2,p.1),p.2)
  have hheight : ∀ v, ∀ t ∈ Ioo (-η) η,
      F.signedNormalHeight outN outTube (Φ (v,t)) = 7*b/16 + t := fun v t ht =>
    F.signedNormalHeight_normalTube outN outTube
      (inverseStereoSphere (capAxis i j) (capAxis_norm i j) (M (t,v))) (7*b/16 + t) (habs t ht)
  have hslice : ∀ t ∈ Ioo (-η) η, Φ '' (closedBall 0 R ×ˢ {t}) =
      (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
    intro t ht
    have hΦimg : Φ '' (closedBall 0 R ×ˢ {t}) =
        (fun w => cutChart F i ν hs tube j b (w,t)) '' ((fun v => M (t,v)) '' closedBall 0 R) := by
      ext x
      constructor
      · rintro ⟨⟨v,t'⟩,⟨hv,ht'⟩,rfl⟩
        obtain rfl : t' = t := ht'
        exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    rw [hΦimg,himg t ht,cut_slice_image F i ν hs tube H j (hstrip t ht)]
  have hpieces : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
      Φ (v,t) ∈ T ∧ (Φ (v,t) ∈ centralCutRegion F i ν hs tube b ↔ t ≤ 0) ∧
        (Φ (v,t) ∈ raisedEndCaps F i ν hs tube b ↔ 0 ≤ t) := by
    intro v hv t ht
    have hmem : Φ (v,t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
      rw [← hslice t ht]
      exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    obtain ⟨⟨q,hq,hqe⟩,hT⟩ := hmem
    rw [← hqe] at hT ⊢
    exact ⟨hT,cut_piece_tests F i ν hs tube H j hq (hstrip t ht) hT⟩
  refine ⟨η,hη,R,hR,Φ,?_,?_,?_,?_,hslice,?_,?_,?_⟩
  · exact (contDiff_cutChart F i ν hs tube j b).comp_contDiffOn
      ((hM.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
        (fun p hp => ⟨hp.2,trivial⟩)).prodMk contDiffOn_snd)
  · rintro ⟨v,t⟩ ⟨-,ht⟩ ⟨v',t'⟩ ⟨-,ht'⟩ heq
    have hpair := F.stereographicNormalMap_injOn outN (capAxis i j) (capAxis_norm i j) outTube
      (show (M (t,v),7*b/16 + t) ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-s) s
        from ⟨trivial,abs_lt.mp (habs t ht)⟩)
      (show (M (t',v'),7*b/16 + t') ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-s) s
        from ⟨trivial,abs_lt.mp (habs t' ht')⟩) heq
    have htt : t = t' := by
      have := congrArg Prod.snd hpair
      change 7*b/16 + t = 7*b/16 + t' at this
      linarith
    subst htt
    obtain ⟨Θ,hΘ⟩ := hdiffeo t ht
    have hMM : M (t,v) = M (t,v') := congrArg Prod.fst hpair
    rw [hΘ,hΘ] at hMM
    rw [Θ.injective hMM]
  · intro v t ht
    have hMd : HasFDerivAt M (fderiv ℝ M (t,v)) (t,v) :=
      ((hM.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).differentiableAt
        (by simp)).hasFDerivAt
    have hswap : HasFDerivAt (fun q : normalHyperplane (capAxis i j) × ℝ => (q.2,q.1))
        ((ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ).prod
          (ContinuousLinearMap.fst ℝ (normalHyperplane (capAxis i j)) ℝ)) (v,t) :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have hA : HasFDerivAt (fun q : normalHyperplane (capAxis i j) × ℝ =>
        (M (q.2,q.1),7*b/16 + q.2))
        (((fderiv ℝ M (t,v)).comp
          ((ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ).prod
            (ContinuousLinearMap.fst ℝ (normalHyperplane (capAxis i j)) ℝ))).prod
          (ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ)) (v,t) :=
      (hMd.comp (v,t) hswap).prodMk (hasFDerivAt_snd.const_add (7*b/16))
    have hS : HasFDerivAt (F.stereographicNormalMap outN (capAxis i j) (capAxis_norm i j))
        (fderiv ℝ (F.stereographicNormalMap outN (capAxis i j) (capAxis_norm i j))
          (M (t,v),7*b/16 + t)) (M (t,v),7*b/16 + t) :=
      ((F.contDiff_stereographicNormalMap outN (capAxis i j) (capAxis_norm i j)).differentiable
        (by simp) _).hasFDerivAt
    have hΦd := hS.comp (v,t) hA
    have hpart : fderiv ℝ (fun w => M (t,w)) v =
        (fderiv ℝ M (t,v)).comp (ContinuousLinearMap.inr ℝ ℝ (normalHyperplane (capAxis i j))) :=
      (hMd.comp v (hasFDerivAt_prodMk_right t v)).fderiv
    obtain ⟨Θ,hΘ⟩ := hdiffeo t ht
    have hfun : (fun w => M (t,w)) = Θ := funext hΘ
    have hinjΘ : Injective (fderiv ℝ (fun w => M (t,w)) v) := by
      rw [hfun]
      exact Seed.fderiv_diffeomorph_injective Θ v
    change Injective (fderiv ℝ (F.stereographicNormalMap outN (capAxis i j) (capAxis_norm i j) ∘
      fun q : normalHyperplane (capAxis i j) × ℝ => (M (q.2,q.1),7*b/16 + q.2)) (v,t))
    rw [hΦd.fderiv]
    intro x y hxy
    have h1 := F.fderiv_stereographicNormalMap_injective outN (capAxis i j) (capAxis_norm i j)
      hcurv (M (t,v),7*b/16 + t) (habs t ht) hxy
    have h2 : x.2 = y.2 := by
      have h := congrArg Prod.snd h1
      exact h
    have h3 : fderiv ℝ M (t,v) (x.2,x.1) = fderiv ℝ M (t,v) (y.2,y.1) := by
      have h := congrArg Prod.fst h1
      exact h
    have e : ∀ z : normalHyperplane (capAxis i j) × ℝ,
        fderiv ℝ M (t,v) (z.2,z.1) = fderiv ℝ M (t,v) (z.2,0) + fderiv ℝ M (t,v) (0,z.1) := by
      intro z
      rw [← map_add]
      simp
    rw [e x,e y,h2] at h3
    have h4 : fderiv ℝ (fun w => M (t,w)) v x.1 = fderiv ℝ (fun w => M (t,w)) v y.1 := by
      rw [hpart]
      exact add_left_cancel h3
    exact Prod.ext (hinjΘ h4) h2
  · intro v t ht
    rw [seamTop,hheight v t ht]
    ring
  · intro v hv t ht
    have hzero := hwall t ht v hv
    change b^2/4 + b*t - infDist (Φ (v,t)) (F.boundaryMap '' rim i j) ^ 2 = 0 at hzero
    rw [seamWall,trenchFunction,hheight v t ht,div_eq_zero_iff]
    left
    linarith
  · intro v hv t ht
    obtain ⟨hT,hmid,-⟩ := hpieces v hv t ht
    exact ⟨fun h => hmid.mp h.2,fun h => ⟨hT,hmid.mpr h⟩⟩
  · intro v hv t ht
    obtain ⟨hT,-,hend⟩ := hpieces v hv t ht
    exact ⟨fun h => hend.mp h.2,fun h => ⟨hT,hend.mpr h⟩⟩

omit H in
/-- A collar of one width is a collar of every smaller width. -/
theorem CutCollar.mono {j : Bool} {η η' R : ℝ}
    {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
    (C : CutCollar F i ν hs tube j b c η R Φ) (hη : η' ≤ η) :
    CutCollar F i ν hs tube j b c η' R Φ := by
  have hsub : Ioo (-η') η' ⊆ Ioo (-η) η := Ioo_subset_Ioo (neg_le_neg hη) hη
  have hprod : (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-η') η' ⊆
      univ ×ˢ Ioo (-η) η := prod_mono_right hsub
  exact ⟨C.smooth.mono hprod,C.injOn.mono hprod,fun v t ht => C.immersion v t (hsub ht),
    fun v t ht => C.height v t (hsub ht),fun t ht => C.slice t (hsub ht),
    fun v hv t ht => C.wall v hv t (hsub ht),fun v hv t ht => C.middle v hv t (hsub ht),
    fun v hv t ht => C.ends v hv t (hsub ht)⟩

/-- The central slice of a collar is the physical cutting disk. -/
theorem CutCollar.cut_disk {j : Bool} {η R : ℝ}
    {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
    (C : CutCollar F i ν hs tube j b c η R Φ) (hη : 0 < η) :
    Φ '' (closedBall 0 R ×ˢ {0}) = attachingDisk F i ν hs tube j (7*b/8) (11/784) := by
  have h := C.slice 0 ⟨by linarith,hη⟩
  rw [add_zero] at h
  rw [h,tube_cut_eq_disk F i ν hs tube H j]

omit H in
/-- The whole closed collar lies on the cap side of the wall. -/
theorem CutCollar.wall_nonpos {j : Bool} {η R : ℝ}
    {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
    (C : CutCollar F i ν hs tube j b c η R Φ) (hc : 0 < c) (hb : 0 < b)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) :
    seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) ≤ 0 := by
  have hmem : Φ (v,t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
    rw [← C.slice t ht]
    exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
  exact (le_smoothMax_right (mul_pos hc hb) _ _).trans (hmem.2.2 j)

/-- **Both cuts, one width.** -/
theorem exists_full_cut_collars :
    ∃ η > 0, ∀ j : Bool, ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d,
      CutCollar F i ν hs tube j b c η R Φ := by
  obtain ⟨η₀,hη₀,R₀,hR₀,Φ₀,C₀⟩ := exists_full_cut_collar F i ν hs tube H false
  obtain ⟨η₁,hη₁,R₁,hR₁,Φ₁,C₁⟩ := exists_full_cut_collar F i ν hs tube H true
  refine ⟨min η₀ η₁,lt_min hη₀ hη₁,fun j => ?_⟩
  cases j
  · exact ⟨R₀,hR₀,Φ₀,C₀.mono F i ν hs tube (min_le_left _ _)⟩
  · exact ⟨R₁,hR₁,Φ₁,C₁.mono F i ν hs tube (min_le_right _ _)⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_slice_point,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_slice_image,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_piece_tests,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_full_cut_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.mono,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.cut_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.wall_nonpos,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_full_cut_collars] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_full_cut_collar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_full_cut_collars
