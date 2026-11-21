import ExtendibilityPaper.SectionNine.MergingFixedCutCollarStep
import ExtendibilityPaper.SectionNine.MergingFullCutCollar

/-!
# The whole-disk cut collar of fixed width `b/32`

For the same material and the same fixed rounding parameter `c`, the product
collar across the physical cut of cap `j` is built on the fixed slab
`|t| < b/32` around `U = -b/16`. The width does not depend on the embedding
`F`, on the tube radius of any level, or on `c`.

* `exists_fixed_planar_family`: one family `Ψ : ℝ → hyperplane ≃ₘ hyperplane`,
  jointly `C∞` on all of `ℝ × hyperplane`, with
  `Ψ τ '' closedBall 0 R = cutPlanar τ` for every `|τ| ≤ b/32`. It is the chain
  of the local families of `MergingFixedCutCollarStep` over the compact
  interval `[-b/32, b/32]`.
* `exists_fixed_cut_collar`: a radius `R > 0` and a map `Φ`, `C∞` on the
  whole of `hyperplane × ℝ`, which is a `CutCollar` of width `b/32`.
* `exists_fixed_cut_collar_disk`: the same, with the slice `t = 0` identified as the
  physical cutting disk of `material_cut_decomposition`.
* `CutCollar.image_eq`: the image of `closedBall 0 R × (-η,η)` under any cut
  collar of width `η ≤ b/32` is exactly the intersection of the actual
  rounded tube with the open set `cutSlabRegion`, the normal-coordinate image
  of the open cap times the open height interval. Thus the collar is an
  open relative neighborhood of the cutting disk inside the tube material.

The lateral boundary lies on the wall by a topological argument only: each
`Ψ τ` is a homeomorphism, so it carries the boundary sphere onto the
frontier of the slice, and the frontier of a slice is contained in the zero
set of its level function because the slice stays off the stereographic rim
sphere.

Not proved here: the smooth type of the two rounded pieces, the smoothing or
regluing of the pieces, anything about generic bridges, and the quantum
readout.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The open cap: the cap without its rim. -/
def cutOpenCap (j : Bool) : Set (Boundary d) :=
  if j then {p | 1/2 < p.val i} else {p | p.val i < -1/2}

omit [NeZero d] in
theorem isOpen_cutOpenCap (j : Bool) : IsOpen (cutOpenCap i j) := by
  cases j
  · exact isOpen_lt (continuous_boundary_coordinate i) continuous_const
  · exact isOpen_lt continuous_const (continuous_boundary_coordinate i)

omit [NeZero d] in
theorem cutOpenCap_subset (j : Bool) : cutOpenCap i j ⊆ cap i j := by
  intro q h
  cases j
  · exact (show q.val i < -(1:ℝ)/2 from h).le
  · exact (show (1:ℝ)/2 < q.val i from h).le

/-- The part of the normal tube over the open cap with heights within `η` of
the cutting height. -/
def cutSlabRegion (j : Bool) (b η : ℝ) : Set (Ambient d) :=
  WorkingCollar.normalTube F.toImmersedRegion outN ''
    (cutOpenCap i j ×ˢ Ioo (7*b/16 - η) (7*b/16 + η))

theorem isOpen_cutSlabRegion (j : Bool) {b η : ℝ} (hlo : -s ≤ 7*b/16 - η)
    (hhi : 7*b/16 + η ≤ s) : IsOpen (cutSlabRegion F i ν hs tube j b η) := by
  let e := F.toImmersedRegion.normalTubeHomeomorph outN outTube hs
  let P := {p : Boundary d × ℝ // p ∈ (univ : Set (Boundary d)) ×ˢ Ioo (-s) s}
  let S : Set P := Subtype.val ⁻¹' (cutOpenCap i j ×ˢ Ioo (7*b/16 - η) (7*b/16 + η))
  let f : P → Ambient d := Subtype.val ∘ e
  have fo : IsOpenMap f := isOpen_thickening.isOpenEmbedding_subtypeVal.isOpenMap.comp e.isOpenMap
  have hS : IsOpen S := ((isOpen_cutOpenCap i j).prod isOpen_Ioo).preimage continuous_subtype_val
  have heq : cutSlabRegion F i ν hs tube j b η = f '' S := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,trivial,lt_of_le_of_lt hlo hp.2.1,lt_of_lt_of_le hp.2.2 hhi⟩,hp,rfl⟩
    · rintro ⟨⟨p,hpP⟩,hp,rfl⟩
      exact ⟨p,hp,rfl⟩
  rw [heq]
  exact fo S hS

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c
include H

/-! ### The slices stay off the rim -/

/-- Over the rim, every point of the slab is closer to the rim than the wall
level allows. -/
theorem rim_distance_lt_level (j : Bool) {q : Boundary d} (hq : q ∈ rim i j) {τ : ℝ}
    (hτ : |τ| ≤ b/32) :
    infDist (F.outerBoundaryMap ν hs tube (7*b/16 + τ) q) (F.boundaryMap '' rim i j) ^ 2 <
      b^2/4 + b*τ := by
  obtain ⟨lo,hi⟩ := abs_le.mp hτ
  have hb := H.hb
  have hn : 0 < 7*b/16 + τ := by linarith
  have near : dist (F.outerBoundaryMap ν hs tube (7*b/16 + τ) q) (F.boundaryMap q) = 7*b/16 + τ :=
    (F.toImmersedRegion.normalTube_dist outN q (7*b/16 + τ)).trans (abs_of_pos hn)
  have close : infDist (F.outerBoundaryMap ν hs tube (7*b/16 + τ) q) (F.boundaryMap '' rim i j) ≤
      7*b/16 + τ :=
    (infDist_le_dist_of_mem (mem_image_of_mem F.boundaryMap hq)).trans_eq near
  have sq := mul_self_le_mul_self infDist_nonneg close
  have hprod : 0 ≤ (b/32 - τ)*(b/32 + τ) := mul_nonneg (by linarith) (by linarith)
  have hbτ : 0 ≤ b*(τ + b/32) := mul_nonneg hb.le (by linarith)
  nlinarith [mul_pos hb hb]

/-- No tube point of the slab projects normally onto the rim of the cap. -/
theorem not_mem_tube_of_rim (j : Bool) {q : Boundary d} (hq : q ∈ rim i j) {τ : ℝ}
    (hτ : |τ| ≤ b/32) : F.outerBoundaryMap ν hs tube (7*b/16 + τ) q ∉ T := by
  intro hT
  have hcap : q ∈ cap i j := by
    cases j
    · exact (show q.val i = -(1:ℝ)/2 from hq).le
    · exact (show q.val i = (1:ℝ)/2 from hq).ge
  have h := (cut_slice_point F i ν hs tube H j hcap hτ).mp hT
  linarith [rim_distance_lt_level F i ν hs tube H j hq hτ]

/-- The level function is positive on the stereographic rim sphere. -/
theorem cutLevel_pos_of_norm (j : Bool) {τ : ℝ} (hτ : |τ| ≤ b/32)
    {w : normalHyperplane (capAxis i j)} (hw : ‖w‖ = capRadius) :
    0 < cutLevel F i ν hs tube j b (τ,w) := by
  have hq : inverseStereoSphere (capAxis i j) (capAxis_norm i j) w ∈ rim i j :=
    (inverseStereoSphere_mem_rim i j w).mpr (by rw [hw])
  have h := rim_distance_lt_level F i ν hs tube H j hq hτ
  change 0 < b^2/4 + b*τ - infDist (F.outerBoundaryMap ν hs tube (7*b/16 + τ)
    (inverseStereoSphere (capAxis i j) (capAxis_norm i j) w)) (F.boundaryMap '' rim i j) ^ 2
  linarith

/-- The frontier of a planar slice lies on the wall. -/
theorem frontier_cutPlanar_subset (j : Bool) {τ : ℝ} (hτ : |τ| ≤ b/32) :
    frontier (cutPlanar F i ν hs tube j b τ) ⊆ {w | cutLevel F i ν hs tube j b (τ,w) = 0} := by
  intro w hw
  have hcont : Continuous (fun v : normalHyperplane (capAxis i j) =>
      cutLevel F i ν hs tube j b (τ,v)) :=
    (continuous_cutLevel F i ν hs tube j b).comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed (cutPlanar F i ν hs tube j b τ) :=
    isClosed_closedBall.inter (isClosed_le hcont continuous_const)
  have hmem := hclosed.frontier_subset hw
  by_contra hne
  have hlt : cutLevel F i ν hs tube j b (τ,w) < 0 := lt_of_le_of_ne hmem.2 hne
  have hball : w ∈ ball (0 : normalHyperplane (capAxis i j)) capRadius := by
    rw [mem_ball_zero_iff]
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hmem.1)
    intro heq
    linarith [cutLevel_pos_of_norm F i ν hs tube H j hτ heq]
  have hint : w ∈ interior (cutPlanar F i ν hs tube j b τ) :=
    mem_interior.mpr ⟨ball (0 : normalHyperplane (capAxis i j)) capRadius ∩
      {v | cutLevel F i ν hs tube j b (τ,v) < 0},
      fun v hv => ⟨ball_subset_closedBall hv.1,le_of_lt hv.2⟩,
      isOpen_ball.inter (isOpen_lt hcont continuous_const),hball,hlt⟩
  exact hw.2 hint

/-! ### The planar family on the fixed slab -/

/-- **The planar cut family on the fixed interval.** -/
theorem exists_fixed_planar_family (j : Bool) :
    ∃ R > 0, ∃ Ψ : ℝ → normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) => Ψ p.1 p.2) ∧
      ∀ τ, |τ| ≤ b/32 → Ψ τ '' closedBall 0 R = cutPlanar F i ν hs tube j b τ := by
  have hb := H.hb
  have hbs := H.hbs
  obtain ⟨Ψ₁,hΨ₁,hg⟩ := CutChain.exists_chain (Q := cutPlanar F i ν hs tube j b)
    (A := -(b/32)) (B := b/32)
    (fun τ₀ hτ₀ => exists_local_cut_family F i ν hs tube H j (abs_le.mpr hτ₀))
  obtain ⟨R,hR,Φ₀,hΦ₀⟩ := exists_diffeomorph_attachingPlanar F i ν hs tube H.curv H.dim j
    (H.reach j) (b := 7*b/8) (c := 11/784) (by positivity) (by linarith) (by norm_num)
    (by norm_num)
  have hP₀ : attachingPlanar F i ν hs tube j (7*b/8) (11/784) =
      cutPlanar F i ν hs tube j b 0 := by
    rw [attachingPlanar_eq_capSuperlevel,cutPlanar_eq_capSuperlevel]
    congr 1 <;> ring
  rw [hP₀] at hΦ₀
  have h0 : (0:ℝ) ∈ Icc (-(b/32)) (b/32) := ⟨by linarith,by linarith⟩
  refine ⟨R,hR,fun τ => Φ₀.trans ((Ψ₁ 0).symm.trans (Ψ₁ τ)),?_,?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) =>
      Ψ₁ p.1 ((Ψ₁ 0).symm (Φ₀ p.2)))
    exact hΨ₁.comp (contDiff_fst.prodMk
      ((Ψ₁ 0).symm.contDiff.comp (Φ₀.contDiff.comp contDiff_snd)))
  · intro τ hτ
    have hfun : (⇑(Φ₀.trans ((Ψ₁ 0).symm.trans (Ψ₁ τ))) :
        normalHyperplane (capAxis i j) → normalHyperplane (capAxis i j)) =
        ⇑(Ψ₁ τ) ∘ ⇑(Ψ₁ 0).symm ∘ ⇑Φ₀ := rfl
    change ⇑(Φ₀.trans ((Ψ₁ 0).symm.trans (Ψ₁ τ))) '' closedBall 0 R = _
    rw [hfun,image_comp,image_comp,hΦ₀,← hg 0 h0,(Ψ₁ 0).symm_image_image,hg τ (abs_le.mp hτ)]

/-! ### The collar of width `b/32` -/

/-- **Whole-disk cut collar on the fixed slab.** The width `b/32` exceeds
every strip of height `2·c·b` with `c ≤ 1/128`, and does not depend on the
embedding. The map is `C∞` on the whole product. -/
theorem exists_fixed_cut_collar (j : Bool) :
    ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d,
      ContDiff ℝ ∞ Φ ∧ CutCollar F i ν hs tube j b c (b/32) R Φ := by
  obtain ⟨R,hR,Ψ,hΨ,himg⟩ := exists_fixed_planar_family F i ν hs tube H j
  have hb := H.hb
  have hbs := H.hbs
  have hstrip : ∀ t ∈ Ioo (-(b/32)) (b/32), |t| ≤ b/32 := fun t ht => (abs_lt.mpr ht).le
  have habs : ∀ t ∈ Ioo (-(b/32)) (b/32), |7*b/16 + t| < s := by
    intro t ht
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.2]
  have hcurv := F.outwardNormal_curvatureBound ν hs tube H.curv
  let M : ℝ × normalHyperplane (capAxis i j) → normalHyperplane (capAxis i j) :=
    fun p => Ψ p.1 p.2
  let Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d :=
    fun p => cutChart F i ν hs tube j b (M (p.2,p.1),p.2)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (contDiff_cutChart F i ν hs tube j b).comp
      ((hΨ.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd)
  have hheight : ∀ v, ∀ t ∈ Ioo (-(b/32)) (b/32),
      F.signedNormalHeight outN outTube (Φ (v,t)) = 7*b/16 + t := fun v t ht =>
    F.signedNormalHeight_normalTube outN outTube
      (inverseStereoSphere (capAxis i j) (capAxis_norm i j) (M (t,v))) (7*b/16 + t) (habs t ht)
  have hslice : ∀ t ∈ Ioo (-(b/32)) (b/32), Φ '' (closedBall 0 R ×ˢ {t}) =
      (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
    intro t ht
    have hΦimg : Φ '' (closedBall 0 R ×ˢ {t}) =
        (fun w => cutChart F i ν hs tube j b (w,t)) '' (Ψ t '' closedBall 0 R) := by
      ext x
      constructor
      · rintro ⟨⟨v,t'⟩,⟨hv,ht'⟩,rfl⟩
        obtain rfl : t' = t := ht'
        exact ⟨_,⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    rw [hΦimg,himg t (hstrip t ht),cut_slice_image F i ν hs tube H j (hstrip t ht)]
  have hpieces : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t ∈ Ioo (-(b/32)) (b/32),
      Φ (v,t) ∈ T ∧ (Φ (v,t) ∈ centralCutRegion F i ν hs tube b ↔ t ≤ 0) ∧
        (Φ (v,t) ∈ raisedEndCaps F i ν hs tube b ↔ 0 ≤ t) := by
    intro v hv t ht
    have hmem : Φ (v,t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
      rw [← hslice t ht]
      exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    obtain ⟨⟨q,hq,hqe⟩,hT⟩ := hmem
    rw [← hqe] at hT ⊢
    exact ⟨hT,cut_piece_tests F i ν hs tube H j hq (hstrip t ht) hT⟩
  refine ⟨R,hR,Φ,hΦ,hΦ.contDiffOn,?_,?_,?_,hslice,?_,?_,?_⟩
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
    have hMM : Ψ t v = Ψ t v' := congrArg Prod.fst hpair
    rw [(Ψ t).injective hMM]
  · intro v t ht
    have hMd : HasFDerivAt M (fderiv ℝ M (t,v)) (t,v) :=
      (hΨ.differentiable (by simp) (t,v)).hasFDerivAt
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
    have hfun : (fun w => M (t,w)) = Ψ t := rfl
    have hinjΘ : Injective (fderiv ℝ (fun w => M (t,w)) v) := by
      rw [hfun]
      exact Seed.fderiv_diffeomorph_injective (Ψ t) v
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
    have fr : Ψ t v ∈ frontier (cutPlanar F i ν hs tube j b t) := by
      rw [← himg t (hstrip t ht)]
      change Ψ t v ∈ frontier ((Ψ t).toHomeomorph ''
        closedBall (0 : normalHyperplane (capAxis i j)) R)
      rw [← (Ψ t).toHomeomorph.image_frontier,frontier_closedBall _ hR.ne']
      exact mem_image_of_mem _ hv
    have hzero : cutLevel F i ν hs tube j b (t,Ψ t v) = 0 :=
      frontier_cutPlanar_subset F i ν hs tube H j (hstrip t ht) fr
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

/-- The fixed collar together with its central slice, the physical cutting disk. -/
theorem exists_fixed_cut_collar_disk (j : Bool) :
    ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d,
      ContDiff ℝ ∞ Φ ∧ CutCollar F i ν hs tube j b c (b/32) R Φ ∧
      Φ '' (closedBall 0 R ×ˢ {0}) = attachingDisk F i ν hs tube j (7*b/8) (11/784) := by
  obtain ⟨R,hR,Φ,hΦ,C⟩ := exists_fixed_cut_collar F i ν hs tube H j
  exact ⟨R,hR,Φ,hΦ,C,C.cut_disk F i ν hs tube H (by linarith [H.hb])⟩

/-! ### The collar as an open relative neighborhood of the cut -/

/-- **The collar is the tube material inside an open set.** For any cut
collar of width `η ≤ b/32`, the image of the closed disk times the open
interval is exactly the actual rounded tube intersected with the open
normal-coordinate region over the open cap. -/
theorem CutCollar.image_eq {j : Bool} {η R : ℝ}
    {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
    (C : CutCollar F i ν hs tube j b c η R Φ) (hη : η ≤ b/32) :
    Φ '' (closedBall 0 R ×ˢ Ioo (-η) η) = T ∩ cutSlabRegion F i ν hs tube j b η := by
  have hb := H.hb
  ext x
  constructor
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    have ht32 : |t| ≤ b/32 := (abs_lt.mpr ht).le.trans hη
    have hmem : Φ (v,t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
      rw [← C.slice t ht]
      exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
    obtain ⟨⟨q,hq,hqe⟩,hT⟩ := hmem
    have noRim : q ∈ rim i j → False := fun hr =>
      not_mem_tube_of_rim F i ν hs tube H j hr ht32 (hqe ▸ hT)
    have hoc : q ∈ cutOpenCap i j := by
      cases j
      · exact lt_of_le_of_ne hq (fun eq => noRim eq)
      · exact lt_of_le_of_ne hq (fun eq => noRim eq.symm)
    exact ⟨hT,⟨(q,7*b/16 + t),⟨hoc,by linarith [ht.1],by linarith [ht.2]⟩,hqe⟩⟩
  · rintro ⟨hT,⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩⟩
    have ht : n - 7*b/16 ∈ Ioo (-η) η := ⟨by linarith [hn.1],by linarith [hn.2]⟩
    have hx : WorkingCollar.normalTube F.toImmersedRegion outN (q,n) =
        F.outerBoundaryMap ν hs tube (7*b/16 + (n - 7*b/16)) q := by
      rw [show 7*b/16 + (n - 7*b/16) = n by ring]
      rfl
    have hmem : WorkingCollar.normalTube F.toImmersedRegion outN (q,n) ∈
        (F.outerBoundaryMap ν hs tube (7*b/16 + (n - 7*b/16)) '' cap i j) ∩ T :=
      ⟨⟨q,cutOpenCap_subset i j hq,hx.symm⟩,hT⟩
    rw [← C.slice _ ht] at hmem
    obtain ⟨⟨v,t'⟩,⟨hv,ht'⟩,heq⟩ := hmem
    obtain rfl : t' = n - 7*b/16 := ht'
    exact ⟨(v,n - 7*b/16),⟨hv,ht⟩,heq⟩

/-- The open set of `CutCollar.image_eq` is open, for every width up to the
fixed one. -/
theorem isOpen_cutSlabRegion_of_le (j : Bool) {η : ℝ} (hη : η ≤ b/32) :
    IsOpen (cutSlabRegion F i ν hs tube j b η) := by
  have hb := H.hb
  have hbs := H.hbs
  exact isOpen_cutSlabRegion F i ν hs tube j (by linarith) (by linarith)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isOpen_cutSlabRegion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.not_mem_tube_of_rim,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.frontier_cutPlanar_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_fixed_planar_family,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_fixed_cut_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_fixed_cut_collar_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.image_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isOpen_cutSlabRegion_of_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_fixed_cut_collar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.CutCollar.image_eq
