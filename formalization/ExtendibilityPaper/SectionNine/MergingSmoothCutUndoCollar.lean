import ExtendibilityPaper.SectionNine.MergingFixedCutCollar
import ExtendibilityPaper.SectionNine.MergingCutReassembly
import ExtendibilityPaper.SectionNine.MergingSmoothCutUndoLevelMatch
import ExtendibilityPaper.SectionNine.MergingSmoothCutUndoChain

/-!
# The adapted cut collar: height and wall are both coordinates at the rim

The whole-disk collar of `MergingFixedCutCollar` has the height `U` as its
collar parameter, but the wall function `V_j` of the tube varies from slice
to slice. Here the collar is reparametrized inside its slices so that, in
addition,

  `V_j (Φ (v,t)) = V_j (Φ (v,0))`   whenever `V_j (Φ (v,0)) ≥ -b/24`.

So in the zone of depth `b/24` at the rim, the two physical functions used
by every rounding of the cut are the collar parameter and a function of the
disk variable alone.

* `LevelGood`, `levelGood_transport`: matching of the shallow levels of a
  moving defining function is a transported relation.
* `wallAt`: the wall function in the chart of a collar, as a globally
  continuous function of the parameter and the disk variable.
* `exists_adapted_cut_collar`: a cut collar of width `b/48`, `C∞` on the
  whole product, with the wall function constant along the collar lines in
  the zone `V_j ≥ -b/24`.

The reparametrization is the chain of the local level-matching families of
`MergingSmoothCutUndoLevelMatch` over the compact interval `[-b/48, b/48]`.
Regularity of the wall function inside the slices is the independence of
the height and wall functions on the band `|U| ≤ b/12`, `-b/12 ≤ V ≤ b/32`;
this is what limits the width to `b/48`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.SectionNine.StandardMerging.CutUndo
open Geometry

/-! ### Matching of shallow levels as a transported relation -/

/-- The diffeomorphism `f` preserves `K` and carries the levels of depth at
most `κ` of `W (a,·)` in `K` onto the levels of the same value of
`W (b,·)`. -/
def LevelGood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : ℝ × E → ℝ) (K : Set E)
    (κ a b : ℝ) (f : E ≃ₘ[ℝ] E) : Prop :=
  f '' K = K ∧ (∀ z ∈ K, -κ ≤ W (a,z) → W (b,f z) = W (a,z)) ∧
    (∀ y ∈ K, -κ ≤ W (b,y) → W (a,f.symm y) = W (b,y))

theorem levelGood_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ × E → ℝ) (K : Set E) (κ : ℝ) : CutChain.Transport (LevelGood W K κ) := by
  have fwd : ∀ {f : E ≃ₘ[ℝ] E}, f '' K = K → ∀ z ∈ K, f z ∈ K := by
    intro f h z hz
    rw [← h]
    exact mem_image_of_mem f hz
  have bwd : ∀ {f : E ≃ₘ[ℝ] E}, f '' K = K → ∀ z ∈ K, f.symm z ∈ K := by
    intro f h z hz
    have hz' : z ∈ f '' K := by rwa [h]
    obtain ⟨w,hw,rfl⟩ := hz'
    rwa [f.symm_apply_apply]
  constructor
  · intro a b c f g hf hg
    refine ⟨?_,?_,?_⟩
    · rw [Diffeomorph.coe_trans,image_comp,hf.1,hg.1]
    · intro z hz hd
      change W (c,g (f z)) = W (a,z)
      have e1 := hf.2.1 z hz hd
      have e2 := hg.2.1 (f z) (fwd hf.1 z hz) (by rw [e1]; exact hd)
      rw [e2,e1]
    · intro y hy hd
      change W (a,f.symm (g.symm y)) = W (c,y)
      have e1 := hg.2.2 y hy hd
      have e2 := hf.2.2 (g.symm y) (bwd hg.1 y hy) (by rw [e1]; exact hd)
      rw [e2,e1]
  · intro a b f hf
    refine ⟨?_,hf.2.2,fun y hy hd => hf.2.1 y hy hd⟩
    have h := f.symm_image_image K
    rw [hf.1] at h
    exact h

end ExtendibilityPaper.SectionNine.StandardMerging.CutUndo

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-- The differential of a slice-preserving shear by a jointly smooth family
of diffeomorphisms is injective. -/
theorem shear_fderiv_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ℝ → V ≃ₘ[ℝ] V) (hM : ContDiff ℝ ∞ (fun p : ℝ × V => M p.1 p.2)) (v : V) (t : ℝ) :
    ∃ L : V × ℝ →L[ℝ] V × ℝ,
      HasFDerivAt (fun q : V × ℝ => (M q.2 q.1,q.2)) L (v,t) ∧ Injective L := by
  let Mf : ℝ × V → V := fun p => M p.1 p.2
  have hMd : HasFDerivAt Mf (fderiv ℝ Mf (t,v)) (t,v) :=
    (hM.differentiable (by simp) (t,v)).hasFDerivAt
  have hswap : HasFDerivAt (fun q : V × ℝ => (q.2,q.1))
      ((ContinuousLinearMap.snd ℝ V ℝ).prod (ContinuousLinearMap.fst ℝ V ℝ)) (v,t) :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hA : HasFDerivAt (fun q : V × ℝ => (Mf (q.2,q.1),q.2))
      (((fderiv ℝ Mf (t,v)).comp
        ((ContinuousLinearMap.snd ℝ V ℝ).prod (ContinuousLinearMap.fst ℝ V ℝ))).prod
        (ContinuousLinearMap.snd ℝ V ℝ)) (v,t) :=
    (show HasFDerivAt (fun q : V × ℝ => Mf (q.2,q.1)) ((fderiv ℝ Mf (t,v)).comp
      ((ContinuousLinearMap.snd ℝ V ℝ).prod (ContinuousLinearMap.fst ℝ V ℝ))) (v,t)
      from HasFDerivAt.comp (g := Mf) (f := fun q : V × ℝ => (q.2,q.1)) (v,t) hMd hswap).prodMk
        hasFDerivAt_snd
  refine ⟨_,hA,?_⟩
  intro x y hxy
  have h2 : x.2 = y.2 := by
    have h := congrArg Prod.snd hxy
    exact h
  have h3 : fderiv ℝ Mf (t,v) (x.2,x.1) = fderiv ℝ Mf (t,v) (y.2,y.1) := by
    have h := congrArg Prod.fst hxy
    exact h
  have hpart : fderiv ℝ (fun w => Mf (t,w)) v =
      (fderiv ℝ Mf (t,v)).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
    (hMd.comp v (hasFDerivAt_prodMk_right t v)).fderiv
  have hfun : (fun w => Mf (t,w)) = M t := rfl
  have hinj : Injective (fderiv ℝ (fun w => Mf (t,w)) v) := by
    rw [hfun]
    exact Seed.fderiv_diffeomorph_injective (M t) v
  have e : ∀ z : V × ℝ,
      fderiv ℝ Mf (t,v) (z.2,z.1) = fderiv ℝ Mf (t,v) (z.2,0) + fderiv ℝ Mf (t,v) (0,z.1) := by
    intro z
    rw [← map_add]
    simp
  rw [e x,e y,h2] at h3
  have h4 : fderiv ℝ (fun w => Mf (t,w)) v x.1 = fderiv ℝ (fun w => Mf (t,w)) v y.1 := by
    rw [hpart]
    exact add_left_cancel h3
  exact Prod.ext (hinj h4) h2

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The wall function in the chart of a collar map. On the slab of the
collar it is the physical wall function; it is continuous everywhere. -/
def wallAt (j : Bool) (b : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d)
    (p : ℝ × normalHyperplane (capAxis i j)) : ℝ :=
  (b*(7*b/16 + p.1) - 3*b^2/16 - infDist (Φ (p.2,p.1)) (F.boundaryMap '' rim i j) ^ 2)/b

theorem continuous_wallAt (j : Bool) (b : ℝ)
    {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d} (hΦ : Continuous Φ) :
    Continuous (wallAt F i j b Φ) :=
  (((continuous_const.mul (continuous_const.add continuous_fst)).sub continuous_const).sub
    (((continuous_infDist_pt _).comp (hΦ.comp (continuous_snd.prodMk continuous_fst))).pow 2)).div_const b

/-- The cut collar `Φ` has its wall function constant along the collar lines
in the zone of depth `κ` at the rim: if the wall function is at least `-κ`
at the central point of a collar line or at the point of height `t`, it has
the same value at both. In particular a collar line which is deeper than `κ`
at its center is deeper than `κ` at every height. -/
def WallConstant (j : Bool) (b η κ R : ℝ)
    (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d) : Prop :=
  ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
    (-κ ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ∨
      -κ ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) →
    seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) =
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0))

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c

section Collar
variable {j : Bool} {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c (b/32) R Φ)
include C

theorem wallAt_eq (v : normalHyperplane (capAxis i j)) {t : ℝ}
    (ht : t ∈ Ioo (-(b/32)) (b/32)) :
    wallAt F i j b Φ (t,v) =
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) := by
  have hh : F.signedNormalHeight outN outTube (Φ (v,t)) = 7*b/16 + t := by
    have h := C.height v t ht
    unfold seamTop at h
    linarith
  unfold wallAt seamWall trenchFunction
  rw [hh]
  congr 1
  ring

include H in
/-- On the open set where the chart point is over the open cap in the slab,
the disk is the nonpositive set of the wall function. -/
theorem wallAt_side {p : ℝ × normalHyperplane (capAxis i j)}
    (ht : p.1 ∈ Ioo (-(b/32)) (b/32))
    (hslab : Φ (p.2,p.1) ∈ cutSlabRegion F i ν hs tube j b (b/32)) :
    p.2 ∈ closedBall (0 : normalHyperplane (capAxis i j)) R ↔ wallAt F i j b Φ p ≤ 0 := by
  have hb := H.hb
  have hW : wallAt F i j b Φ p =
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (p.2,p.1)) :=
    wallAt_eq F i ν hs tube C p.2 ht
  rw [hW]
  constructor
  · intro hv
    exact C.wall_nonpos F i ν hs tube H.hc0 hb hv ht
  · intro hwall
    obtain ⟨⟨q,n⟩,⟨hq,hn⟩,heq⟩ := hslab
    have hnabs : |n - 7*b/16| ≤ b/32 := by
      rw [abs_le]
      constructor <;> linarith [hn.1,hn.2]
    have hT : WorkingCollar.normalTube F.toImmersedRegion outN (q,n) ∈ T :=
      mem_tube_of_wall_nonpos F i ν hs tube H j (cutOpenCap_subset i j hq) hnabs (by rwa [heq])
    have hmem : Φ (p.2,p.1) ∈ T ∩ cutSlabRegion F i ν hs tube j b (b/32) :=
      ⟨heq ▸ hT,⟨(q,n),⟨hq,hn⟩,heq⟩⟩
    rw [← C.image_eq F i ν hs tube H le_rfl] at hmem
    obtain ⟨⟨v,t'⟩,⟨hv,ht'⟩,hΦeq⟩ := hmem
    have hpair := C.injOn (show (v,t') ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ
      Ioo (-(b/32)) (b/32) from ⟨trivial,ht'⟩) (show (p.2,p.1) ∈
      (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/32)) (b/32) from ⟨trivial,ht⟩) hΦeq
    have hv' : v = p.2 := congrArg Prod.fst hpair
    rwa [← hv']

end Collar

include H in
/-- **The adapted cut collar.** A whole-disk cut collar of width `b/48`,
`C∞` on the whole product, whose wall function is constant along the collar
lines in the zone of depth `b/24` at the rim, in both directions. -/
theorem exists_adapted_cut_collar (j : Bool) :
    ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d,
      ContDiff ℝ ∞ Φ ∧ CutCollar F i ν hs tube j b c (b/48) R Φ ∧
      WallConstant F i ν hs tube j b (b/48) (b/24) R Φ := by
  obtain ⟨R,hR,Φ,hΦ,C⟩ := exists_fixed_cut_collar F i ν hs tube H j
  have hb := H.hb
  have hbs := H.hbs
  let W := wallAt F i j b Φ
  have hWc : Continuous W := continuous_wallAt F i j b hΦ.continuous
  have hswapc : Continuous (fun p : ℝ × normalHyperplane (capAxis i j) => Φ (p.2,p.1)) :=
    hΦ.continuous.comp (continuous_snd.prodMk continuous_fst)
  let Ω : Set (ℝ × normalHyperplane (capAxis i j)) :=
    (Prod.fst ⁻¹' Ioo (-(b/32)) (b/32)) ∩
      ((fun p : ℝ × normalHyperplane (capAxis i j) => Φ (p.2,p.1)) ⁻¹'
        (cutSlabRegion F i ν hs tube j b (b/32) ∩ thickening s (F.boundaryMap '' rim i j)))
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (((isOpen_cutSlabRegion_of_le F i ν hs tube H j le_rfl).inter isOpen_thickening).preimage
        hswapc)
  have hWs : ContDiffOn ℝ ∞ W Ω := by
    have hK := contDiffOn_rim_infDist_sq F i j ν tube H.curv hs (H.reach j)
    have hchart : ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) => Φ (p.2,p.1)) :=
      hΦ.comp (contDiff_snd.prodMk contDiff_fst)
    exact (((contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst)).sub contDiffOn_const).sub
      (hK.comp hchart.contDiffOn (fun p hp => hp.2.2))).div_const b
  have hside : ∀ p ∈ Ω, p.2 ∈ closedBall (0 : normalHyperplane (capAxis i j)) R ↔ W p ≤ 0 :=
    fun p hp => wallAt_side F i ν hs tube H C hp.1 hp.2.1
  have hslab : Icc (-(b/48)) (b/48) ⊆ Ioo (-(b/32)) (b/32) := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  -- regularity of the wall function inside the slices
  have hreg : ∀ τ₀ ∈ Icc (-(b/48)) (b/48),
      ∀ z ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, -(b/12) ≤ W (τ₀,z) →
        (τ₀,z) ∈ Ω ∧ fderiv ℝ (fun y => W (τ₀,y)) z ≠ 0 := by
    intro τ₀ hτ₀ z hz hdepth
    have ht := hslab hτ₀
    have hWV : W (τ₀,z) = seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (z,τ₀)) :=
      wallAt_eq F i ν hs tube C z ht
    have hV0 := C.wall_nonpos F i ν hs tube H.hc0 hb hz ht
    have hU := C.height z τ₀ ht
    have h1 : |(cutWallCoordinates F i ν hs tube j b (Φ (z,τ₀))).1| ≤ b/12 := by
      change |seamTop F outN outTube b (Φ (z,τ₀))| ≤ b/12
      rw [hU,abs_le]
      constructor <;> linarith [hτ₀.1,hτ₀.2]
    have h2 : (cutWallCoordinates F i ν hs tube j b (Φ (z,τ₀))).2 ∈ Icc (-b/12) (b/32) := by
      change seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (z,τ₀)) ∈ Icc (-b/12) (b/32)
      rw [← hWV]
      exact ⟨by linarith,by rw [hWV]; linarith⟩
    obtain ⟨hxΓ,hsurj⟩ := cut_wall_submersion_wide F i ν hs tube H j (Φ (z,τ₀)) h1 h2
    have hmemimg : Φ (z,τ₀) ∈ T ∩ cutSlabRegion F i ν hs tube j b (b/32) := by
      rw [← C.image_eq F i ν hs tube H le_rfl]
      exact ⟨(z,τ₀),⟨hz,ht⟩,rfl⟩
    have hmemΩ : (τ₀,z) ∈ Ω := ⟨ht,hmemimg.2,hxΓ⟩
    refine ⟨hmemΩ,?_⟩
    intro hzero
    -- surjectivity of the differential of the collar
    have hinjΦ := C.immersion z τ₀ ht
    have hfin : Module.finrank ℝ (normalHyperplane (capAxis i j) × ℝ) =
        Module.finrank ℝ (Ambient d) :=
      (normalFrame (capAxis i j) (capAxis_norm i j)).toLinearEquiv.finrank_eq
    have hsurjΦ : Surjective (fderiv ℝ Φ (z,τ₀)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
        (f := (fderiv ℝ Φ (z,τ₀)).toLinearMap)).mp hinjΦ
    obtain ⟨ξ,hξ⟩ := hsurj ((0:ℝ),(1:ℝ))
    obtain ⟨w,hw⟩ := hsurjΦ ξ
    have hfx : HasFDerivAt (cutWallCoordinates F i ν hs tube j b)
        (fderiv ℝ (cutWallCoordinates F i ν hs tube j b) (Φ (z,τ₀))) (Φ (z,τ₀)) :=
      (((cut_coords_smooth F i ν hs tube H j).contDiffAt
        (isOpen_thickening.mem_nhds hxΓ)).differentiableAt (by simp)).hasFDerivAt
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (z,τ₀)) (z,τ₀) :=
      (hΦ.differentiable (by simp) (z,τ₀)).hasFDerivAt
    have hcomp := hfx.comp (z,τ₀) hΦd
    have hWd : HasFDerivAt W (fderiv ℝ W (τ₀,z)) (τ₀,z) :=
      ((hWs.contDiffAt (hΩ.mem_nhds hmemΩ)).differentiableAt (by simp)).hasFDerivAt
    have hswap : HasFDerivAt (fun q : normalHyperplane (capAxis i j) × ℝ => (q.2,q.1))
        ((ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ).prod
          (ContinuousLinearMap.fst ℝ (normalHyperplane (capAxis i j)) ℝ)) (z,τ₀) :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have hg : HasFDerivAt (fun q : normalHyperplane (capAxis i j) × ℝ => (-b/16 + q.2,W (q.2,q.1)))
        ((ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ).prod
          ((fderiv ℝ W (τ₀,z)).comp
            ((ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ).prod
              (ContinuousLinearMap.fst ℝ (normalHyperplane (capAxis i j)) ℝ)))) (z,τ₀) :=
      (hasFDerivAt_snd.const_add (-b/16)).prodMk
        (show HasFDerivAt (fun q : normalHyperplane (capAxis i j) × ℝ => W (q.2,q.1))
          ((fderiv ℝ W (τ₀,z)).comp
            ((ContinuousLinearMap.snd ℝ (normalHyperplane (capAxis i j)) ℝ).prod
              (ContinuousLinearMap.fst ℝ (normalHyperplane (capAxis i j)) ℝ))) (z,τ₀)
          from HasFDerivAt.comp (g := W)
            (f := fun q : normalHyperplane (capAxis i j) × ℝ => (q.2,q.1)) (z,τ₀) hWd hswap)
    have hev : (cutWallCoordinates F i ν hs tube j b ∘ Φ) =ᶠ[𝓝 (z,τ₀)]
        fun q : normalHyperplane (capAxis i j) × ℝ => (-b/16 + q.2,W (q.2,q.1)) := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (z,τ₀) ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/32)) (b/32)
          from ⟨trivial,ht⟩)] with q hq
      exact Prod.ext (C.height q.1 q.2 hq.2) (wallAt_eq F i ν hs tube C q.1 hq.2).symm
    have heq := hcomp.unique (hg.congr_of_eventuallyEq hev)
    have key := congrArg (fun L : normalHyperplane (capAxis i j) × ℝ →L[ℝ] ℝ × ℝ => L w) heq
    have key' : fderiv ℝ (cutWallCoordinates F i ν hs tube j b) (Φ (z,τ₀)) (fderiv ℝ Φ (z,τ₀) w) =
        (w.2,fderiv ℝ W (τ₀,z) (w.2,w.1)) := key
    rw [hw,hξ] at key'
    have k1 : (0:ℝ) = w.2 := congrArg Prod.fst key'
    have k2 : (1:ℝ) = fderiv ℝ W (τ₀,z) (w.2,w.1) := congrArg Prod.snd key'
    rw [← k1] at k2
    have hpart : fderiv ℝ (fun y => W (τ₀,y)) z =
        (fderiv ℝ W (τ₀,z)).comp (ContinuousLinearMap.inr ℝ ℝ (normalHyperplane (capAxis i j))) :=
      (hWd.comp z (hasFDerivAt_prodMk_right τ₀ z)).fderiv
    have k3 : fderiv ℝ (fun y => W (τ₀,y)) z w.1 = 1 := by
      rw [hpart]
      exact k2.symm
    rw [hzero] at k3
    simp at k3
  -- the chain of local level-matching families
  have G := CutUndo.levelGood_transport W (closedBall (0 : normalHyperplane (capAxis i j)) R) (b/24)
  obtain ⟨Ψ,hΨ,hΨg⟩ := G.exists_chain (A := -(b/48)) (B := b/48) (by linarith)
    (fun τ₀ hτ₀ => CutUndo.exists_level_matching_family hWc hΩ hWs
      (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) R) (κ := b/24) (κ₁ := b/12)
      (by positivity) (by linarith) (hreg τ₀ hτ₀) hside)
  have h0 : (0:ℝ) ∈ Icc (-(b/48)) (b/48) := ⟨by linarith,by linarith⟩
  let Cm : ℝ → normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j) :=
    fun τ => (Ψ 0).symm.trans (Ψ τ)
  have hCm : ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) => Cm p.1 p.2) := by
    change ContDiff ℝ ∞ (fun p : ℝ × normalHyperplane (capAxis i j) => Ψ p.1 ((Ψ 0).symm p.2))
    exact hΨ.comp (contDiff_fst.prodMk ((Ψ 0).symm.contDiff.comp contDiff_snd))
  have hgood : ∀ τ ∈ Icc (-(b/48)) (b/48),
      CutUndo.LevelGood W (closedBall (0 : normalHyperplane (capAxis i j)) R) (b/24) 0 τ (Cm τ) :=
    fun τ hτ => G.trans (G.symm (hΨg 0 h0)) (hΨg τ hτ)
  have hsub : Ioo (-(b/48)) (b/48) ⊆ Icc (-(b/48)) (b/48) := Ioo_subset_Icc_self
  have hmemK : ∀ t ∈ Ioo (-(b/48)) (b/48),
      ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
        Cm t v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R := by
    intro t ht v hv
    rw [← (hgood t (hsub ht)).1]
    exact mem_image_of_mem _ hv
  let Φa : normalHyperplane (capAxis i j) × ℝ → Ambient d := fun p => Φ (Cm p.2 p.1,p.2)
  have hΦa : ContDiff ℝ ∞ Φa :=
    hΦ.comp ((hCm.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd)
  refine ⟨R,hR,Φa,hΦa,⟨hΦa.contDiffOn,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro ⟨v,t⟩ ⟨-,ht⟩ ⟨v',t'⟩ ⟨-,ht'⟩ heq
    have hpair := C.injOn (show (Cm t v,t) ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ
      Ioo (-(b/32)) (b/32) from ⟨trivial,hslab (hsub ht)⟩) (show (Cm t' v',t') ∈
      (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/32)) (b/32)
        from ⟨trivial,hslab (hsub ht')⟩) heq
    have htt : t = t' := congrArg Prod.snd hpair
    subst htt
    have hvv : Cm t v = Cm t v' := congrArg Prod.fst hpair
    rw [(Cm t).injective hvv]
  · intro v t ht
    obtain ⟨L,hL,hLinj⟩ := shear_fderiv_injective Cm hCm v t
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (Cm t v,t)) (Cm t v,t) :=
      (hΦ.differentiable (by simp) _).hasFDerivAt
    have hcomp := hΦd.comp (v,t) hL
    change Injective (fderiv ℝ (Φ ∘ fun q : normalHyperplane (capAxis i j) × ℝ =>
      (Cm q.2 q.1,q.2)) (v,t))
    rw [hcomp.fderiv]
    exact (C.immersion (Cm t v) t (hslab (hsub ht))).comp hLinj
  · intro v t ht
    exact C.height (Cm t v) t (hslab (hsub ht))
  · intro t ht
    rw [← C.slice t (hslab (hsub ht))]
    ext x
    constructor
    · rintro ⟨⟨v,t'⟩,⟨hv,ht'⟩,rfl⟩
      obtain rfl : t' = t := ht'
      exact ⟨(Cm t' v,t'),⟨hmemK t' ht v hv,rfl⟩,rfl⟩
    · rintro ⟨⟨w,t'⟩,⟨hw,ht'⟩,rfl⟩
      obtain rfl : t' = t := ht'
      have hw' : w ∈ Cm t' '' closedBall (0 : normalHyperplane (capAxis i j)) R := by
        rw [(hgood t' (hsub ht)).1]
        exact hw
      obtain ⟨v,hv,rfl⟩ := hw'
      exact ⟨(v,t'),⟨hv,rfl⟩,rfl⟩
  · intro v hv t ht
    have hfr : Cm t v ∈ sphere (0 : normalHyperplane (capAxis i j)) R := by
      rw [← frontier_closedBall _ hR.ne'] at hv ⊢
      have himg := (Cm t).toHomeomorph.image_frontier
        (closedBall (0 : normalHyperplane (capAxis i j)) R)
      have hK : (Cm t).toHomeomorph '' closedBall (0 : normalHyperplane (capAxis i j)) R =
          closedBall (0 : normalHyperplane (capAxis i j)) R := (hgood t (hsub ht)).1
      rw [hK] at himg
      rw [← himg]
      exact mem_image_of_mem _ hv
    exact C.wall (Cm t v) hfr t (hslab (hsub ht))
  · intro v hv t ht
    exact C.middle (Cm t v) (hmemK t ht v hv) t (hslab (hsub ht))
  · intro v hv t ht
    exact C.ends (Cm t v) (hmemK t ht v hv) t (hslab (hsub ht))
  · intro v hv t ht hdepth
    have ht0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,by linarith⟩
    have e0 : W (0,Cm 0 v) =
        seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (Cm 0 v,0)) :=
      wallAt_eq F i ν hs tube C (Cm 0 v) (hslab h0)
    have et : W (t,Cm t v) =
        seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (Cm t v,t)) :=
      wallAt_eq F i ν hs tube C (Cm t v) (hslab (hsub ht))
    change seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (Cm t v,t)) =
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (Cm 0 v,0))
    have hW0 : -(b/24) ≤ W (0,v) := by
      rcases hdepth with h | h
      · have hdepth' : -(b/24) ≤ W (0,Cm 0 v) := by
          rw [e0]
          exact h
        have back := (hgood 0 h0).2.2 (Cm 0 v) (hmemK 0 ht0 v hv) hdepth'
        rw [(Cm 0).symm_apply_apply] at back
        rw [back]
        exact hdepth'
      · have hdepth' : -(b/24) ≤ W (t,Cm t v) := by
          rw [et]
          exact h
        have back := (hgood t (hsub ht)).2.2 (Cm t v) (hmemK t ht v hv) hdepth'
        rw [(Cm t).symm_apply_apply] at back
        rw [back]
        exact hdepth'
    have f0 := (hgood 0 h0).2.1 v hv hW0
    have ft := (hgood t (hsub ht)).2.1 v hv hW0
    rw [← et,← e0,ft,f0]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutUndo.levelGood_transport,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.shear_fderiv_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.wallAt_side,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_adapted_cut_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_adapted_cut_collar
