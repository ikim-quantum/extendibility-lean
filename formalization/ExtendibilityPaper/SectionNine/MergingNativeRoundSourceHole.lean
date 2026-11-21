import ExtendibilityPaper.SectionNine.MergingNativeEndContact
import ExtendibilityPaper.SectionNine.MergingNativeRoundSourceDisk

/-!
# The two hole fillings of the injection of the native merging material

For a `NativeContactChart`, `NativeContactChart.exists_evert_injection`
gives a smooth injective immersion `g` of the native material whose range
is the closed unit ball with the two everted ends. Here the two boundary
spheres of the range which are the images of the outer spheres
`∂ (O j)` are filled by smooth disks.

`NativeContactChart.exists_round_fillings_data` is the same statement with
the data of the construction: the parameters of the two eversions, the
value of `g` on the tight ends, its range, and the image of each hole.

`NativeContactChart.exists_round_fillings`: there are `g` and two smooth
disk embeddings `hole false`, `hole true` with

* `g` smooth, injective, with injective differential;
* the closed unit ball is in the range of `g`;
* the two holes are disjoint;
* the range of `g` misses the interior of each hole;
* the frontier of `hole j` is the image by `g` of the annulus points over
  the outer sphere `frontier (O j).image`, so it is in the range of `g`;
* each hole is in the interior of its union with the range of `g`.

The hole of end `j` is the image by the last two maps of the eversion,
`sphereInv ∘ squeeze`, of the inverted exterior
(`exists_inverted_exterior`) of the smooth disk
`pushOut ∘ Ψ'⁻¹ ∘ (O j)`. This disk contains the closed unit ball in its
interior: its frontier is outside the ball by the plate statement, and the
pole of the cap is a point of it in the ball.

No disk recognition is assumed. The filling of the third boundary sphere
of the range is not constructed in this file.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m]

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding (m+1))
variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)

variable {Dm' : SmoothDiskEmbedding (m+1)} {pole₀ : RoundBall.Boundary (m+1)} {a : ℝ}
  (ha : 0 < a) (ha₁ : a < 1) {Ψ' : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
  (B : NativeContactChart F i ν hs tube O I Q Dm' pole₀ a
    (BridgeSpine.TubeFaces.capRadius_pos (by linarith : (-1:ℝ) < a) ha₁) Ψ')

/-- A point of the normal tube over a cap, at height less than `b`, is in
the interior of the outer disk of that cap. -/
theorem cap_ray_mem_outer (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image) (j : Bool)
    {q : RoundBall.Boundary (m+1)} (hq : q ∈ cap i j) {n : ℝ} (hn : |n| < b) :
    ray (q,n) ∈ interior (O j).image := by
  have sub : thickening b (capImage F i j) ⊆ interior (O j).image :=
    interior_maximal ((thickening_subset_cthickening b _).trans (buf j)) isOpen_thickening
  apply sub
  rw [mem_thickening_iff]
  refine ⟨F.boundaryMap q,mem_image_of_mem _ hq,?_⟩
  exact (F.toImmersedRegion.normalTube_dist outN q n).trans_lt hn

section Fillings
variable (hc : c ≤ 1/128) (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
include H B hc small image nested apart ha

/-- **The injection of the native material with the fillings of its two
outer boundary spheres, with all their data.** The immersion is the
eversion at the pole of cap `j` after the ball chart on the tight end `j`,
its range is the closed unit ball with the two everted ends, and the hole
of end `j` is the image by `sphereInv ∘ squeeze` of the inverted exterior
of the pushed outer disk `pushOut ∘ Ψ'⁻¹ ∘ (O j)`, with the origin. -/
theorem NativeContactChart.exists_round_fillings_data
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (inner : ∀ j, (I j).image ⊆ interior (O j).image)
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    ∃ (g₀ g₁ : ℝ) (δ : Bool → ℝ) (g : Q.Bridge → Ambient (m+1))
      (hole : Bool → SmoothDiskEmbedding (m+1)),
      (∀ j, EvertParams (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)) ∧
      (∀ j, ∀ x : Ambient (m+1), ‖x‖ ≤ 1 → (1 - δ j)^2 < ‖x‖^2 →
        g₀ < ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,x⟫_ℝ →
        Ψ' x ∈ cutSlabRegion F i ν hs tube j b (b/32)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        1 ≤ ‖pushOut (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
          (ballChart Q Ψ' x)‖) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        g x = evert (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
          (ballChart Q Ψ' x)) ∧
      range g =
        (fun x => evert (BridgeSpine.TubeFaces.facePole pole₀ false).val g₀ g₁ (δ false)
          (ballChart Q Ψ' x)) '' nativeTightEnd F i ν hs tube O I Q Dm'.image false ∪
        closedBall (0 : Ambient (m+1)) 1 ∪
        (fun x => evert (BridgeSpine.TubeFaces.facePole pole₀ true).val g₀ g₁ (δ true)
          (ballChart Q Ψ' x)) '' nativeTightEnd F i ν hs tube O I Q Dm'.image true ∧
      (∀ j, (hole j).image =
        (sphereInv (X := Ambient (m+1)) ∘
            squeeze (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁) ''
          (sphereInv '' ((pushOut (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j) ∘
            Ψ'.symm) '' interior (O j).image)ᶜ ∪ {0})) ∧
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      closedBall (0 : Ambient (m+1)) 1 ⊆ range g ∧
      Disjoint (hole false).image (hole true).image ∧
      (∀ j, Disjoint (range g) (interior (hole j).image)) ∧
      (∀ j, frontier (hole j).image =
        g '' {x | x ∈ range Q.annulusPoint ∧ Q.phys x ∈ frontier (O j).image}) ∧
      (∀ j, (hole j).image ⊆ interior (range g ∪ (hole j).image)) := by
  let := A.chartedSpace
  have hb := H.hb
  obtain ⟨g₀,g₁,δ,g,P,plate,pushGe,sg,inj,regular,onA,rng⟩ :=
    B.exists_evert_injection F i ν hs tube H O I Q ha ha₁ hc hρ small image nested apart A
  let qv : Bool → Ambient (m+1) := fun j => (BridgeSpine.TubeFaces.facePole pole₀ j).val
  have unit : ∀ j, ‖qv j‖ = 1 := fun j => (P j).unit
  have flip : qv true = -qv false := rfl
  have neg : ∀ j j', j ≠ j' → qv j' = -qv j := by
    intro j j' ne
    cases j <;> cases j'
    · exact absurd rfl ne
    · exact flip
    · rw [flip,neg_neg]
    · exact absurd rfl ne
  -- the slab and the ends are in the outer disk
  have slabIn : ∀ j, cutSlabRegion F i ν hs tube j b (b/32) ⊆ interior (O j).image := by
    rintro j _ ⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩
    exact cap_ray_mem_outer F i ν hs tube O buf j (cutOpenCap_subset i j hq)
      (abs_lt.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩)
  have endIn : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      Q.phys x ∈ (O j).image := by
    rintro j x (hx|hx)
    · exact hx.2
    · obtain ⟨⟨⟨q,n⟩,⟨hq,hn⟩,eq⟩,-⟩ := hx
      rw [← eq]
      have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
      exact interior_subset (cap_ray_mem_outer F i ν hs tube O buf j hq
        (abs_lt.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩))
  -- the pushed outer disks
  let f : Bool → Ambient (m+1) → Ambient (m+1) := fun j =>
    pushOut (qv j) g₀ g₁ (δ j) ∘ Ψ'.symm
  have fInj : ∀ j, Injective (f j) := fun j => (P j).pushOut_injective.comp Ψ'.symm.injective
  have fSmooth : ∀ j y, ContDiffAt ℝ ∞ (f j) y := fun j y =>
    ((P j).contDiff_pushOut.comp Ψ'.symm.contDiff).contDiffAt
  have fRegular : ∀ j y, Injective (fderiv ℝ (f j) y) := fun j y =>
    injective_fderiv_comp (((P j).contDiff_pushOut.differentiable (by simp)) _)
      ((Ψ'.symm.contDiff.differentiable (by simp)) y) ((P j).pushOut_regular _)
      (diffeomorph_fderiv_injective Ψ'.symm y)
  choose K hK using fun j => exists_disk_comp (O j) (f j) (fun y _ => fSmooth j y)
    (fun y _ => fRegular j y) (fInj j).injOn
  have Kimage : ∀ j, (K j).image = f j '' (O j).image := fun j => disk_comp_image (hK j)
  have Kfront : ∀ j, frontier (K j).image = f j '' frontier (O j).image :=
    fun j => disk_comp_frontier (hK j)
  have Kint : ∀ j, interior (K j).image = f j '' interior (O j).image :=
    fun j => disk_comp_interior (hK j) (fInj j).injOn
  -- the frontier of the pushed disk is outside the unit ball
  have frontBig : ∀ j, ∀ p ∈ frontier (O j).image, 1 < ‖f j p‖ := by
    intro j p hp
    by_contra le
    obtain ⟨n1,n2,n3⟩ := (P j).pushOut_le_one (x := Ψ'.symm p) (le_of_not_gt le)
    have slab := plate j (Ψ'.symm p) n1 n2 n3
    rw [Ψ'.apply_symm_apply] at slab
    exact hp.2 (slabIn j slab)
  -- the pole of the cap is a point of the pushed disk in the ball
  have poleIn : ∀ j, qv j ∈ interior (K j).image := by
    intro j
    have dp := (P j).δpos
    have dl := (P j).δlt
    have self : ⟪qv j,qv j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,unit j,one_pow]
    have sqLt : (1 - δ j)^2 < ‖qv j‖^2 := by
      rw [unit j,one_pow]
      nlinarith
    have height : g₀ < ⟪qv j,qv j⟫_ℝ := by
      rw [self]
      linarith [(P j).lt,(P j).lt_one]
    have slab := plate j (qv j) (unit j).le sqLt height
    have wide : (1 + (1 - δ j)^2)/2 ≤ ‖qv j‖^2 := by
      rw [unit j,one_pow]
      nlinarith
    have high : g₁ ≤ ⟪qv j,qv j⟫_ℝ := by
      rw [self]
      exact (P j).lt_one.le
    have value : f j (Ψ' (qv j)) = qv j := by
      change pushOut (qv j) g₀ g₁ (δ j) (Ψ'.symm (Ψ' (qv j))) = qv j
      rw [Ψ'.symm_apply_apply]
      unfold pushOut
      rw [radialScale_of_one ((P j).weight_of_ge wide)]
      exact poleScale_of_one ((P j).pushFactor_of_ge high)
    rw [Kint j]
    exact ⟨Ψ' (qv j),slabIn j slab,value⟩
  have ballIn : ∀ j, closedBall (0 : Ambient (m+1)) 1 ⊆ interior (K j).image := by
    intro j
    have conn : IsPreconnected (closedBall (0 : Ambient (m+1)) 1) :=
      (convex_closedBall _ _).isPreconnected
    have cover : closedBall (0 : Ambient (m+1)) 1 ⊆ interior (K j).image ∪ (K j).imageᶜ := by
      intro z hz
      by_cases zk : z ∈ (K j).image
      · left
        by_contra out
        have onF : z ∈ frontier (K j).image := ⟨subset_closure zk,out⟩
        rw [Kfront j] at onF
        obtain ⟨p,hp,rfl⟩ := onF
        have := frontBig j p hp
        rw [mem_closedBall_zero_iff] at hz
        linarith
      · exact Or.inr zk
    rcases conn.subset_or_subset isOpen_interior (K j).isClosed_image.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) cover with all|none
    · exact all
    · exact (none (mem_closedBall_zero_iff.mpr (unit j).le) (interior_subset (poleIn j))).elim
  -- the inverted exteriors
  choose E Eimage Eint Efront using fun j => exists_inverted_exterior (K j)
    (ballIn j (mem_closedBall_self zero_le_one))
  have bigOff : ∀ j, ∀ u, u ∉ interior (K j).image → 1 < ‖u‖ := by
    intro j u hu
    by_contra le
    exact hu (ballIn j (mem_closedBall_zero_iff.mpr (le_of_not_gt le)))
  have Esmall : ∀ j, ∀ z ∈ (E j).image, ‖z‖ < 1 := by
    intro j z hz
    rw [Eimage j] at hz
    rcases hz with ⟨u,hu,rfl⟩|hz
    · rw [norm_sphereInv]
      exact inv_lt_one_of_one_lt₀ (bigOff j u hu)
    · rw [mem_singleton_iff.mp hz,norm_zero]
      exact one_pos
  -- the last two maps of the eversion
  let hf : Bool → Ambient (m+1) → Ambient (m+1) := fun j =>
    sphereInv (X := Ambient (m+1)) ∘ squeeze (qv j) g₀ g₁
  have evert_eq : ∀ j (x : Ambient (m+1)),
      evert (qv j) g₀ g₁ (δ j) (Ψ'.symm x) = hf j (sphereInv (f j x)) := fun _ _ => rfl
  have hfInj : ∀ j, InjOn (hf j) (closedBall (0 : Ambient (m+1)) 1) := by
    intro j z hz z' hz' eq
    exact (P j).squeeze_injective (sphereInv_inj
      ((P j).squeeze_ne_zero (mem_closedBall_zero_iff.mp hz))
      ((P j).squeeze_ne_zero (mem_closedBall_zero_iff.mp hz')) eq)
  have Esub : ∀ j, (E j).image ⊆ closedBall (0 : Ambient (m+1)) 1 := fun j z hz =>
    mem_closedBall_zero_iff.mpr (Esmall j z hz).le
  have hfSmooth : ∀ j, ∀ z ∈ (E j).image, ContDiffAt ℝ ∞ (hf j) z := fun j z hz =>
    ContDiffAt.comp (g := sphereInv (X := Ambient (m+1))) (f := squeeze (qv j) g₀ g₁) z
      (contDiffAt_sphereInv ((P j).squeeze_ne_zero (Esmall j z hz).le))
      (P j).contDiff_squeeze.contDiffAt
  have hfRegular : ∀ j, ∀ z ∈ (E j).image, Injective (fderiv ℝ (hf j) z) := fun j z hz =>
    injective_fderiv_comp
      ((contDiffAt_sphereInv ((P j).squeeze_ne_zero (Esmall j z hz).le)).differentiableAt
        (by simp))
      (((P j).contDiff_squeeze.differentiable (by simp)) z)
      (sphereInv_fderiv_injective ((P j).squeeze_ne_zero (Esmall j z hz).le))
      ((P j).squeeze_regular z)
  choose hole hh using fun j => exists_disk_comp (E j) (hf j) (hfSmooth j) (hfRegular j)
    ((hfInj j).mono (Esub j))
  have holeImage : ∀ j, (hole j).image = hf j '' (E j).image := fun j => disk_comp_image (hh j)
  have holeFront : ∀ j, frontier (hole j).image = hf j '' frontier (E j).image :=
    fun j => disk_comp_frontier (hh j)
  have holeInt : ∀ j, interior (hole j).image = hf j '' interior (E j).image :=
    fun j => disk_comp_interior (hh j) ((hfInj j).mono (Esub j))
  -- a value of the last two maps on the closed ball is on the side of its pole
  have side : ∀ j, ∀ z : Ambient (m+1), ‖z‖ ≤ 1 → 0 < ⟪qv j,hf j z⟫_ℝ := by
    intro j z hz
    have ne := (P j).squeeze_ne_zero hz
    change 0 < ⟪qv j,sphereInv (squeeze (qv j) g₀ g₁ z)⟫_ℝ
    rw [inner_sphereInv]
    exact div_pos ((P j).squeeze_ball hz).1 (pow_pos (norm_pos_iff.mpr ne) 2)
  have holeOut : ∀ j, ∀ y ∈ (hole j).image, 1 < ‖y‖ ∧ 0 < ⟪qv j,y⟫_ℝ := by
    intro j y hy
    rw [holeImage j] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    have lt := Esmall j z hz
    refine ⟨?_,side j z lt.le⟩
    change 1 < ‖sphereInv (squeeze (qv j) g₀ g₁ z)‖
    rw [norm_sphereInv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ((P j).squeeze_ne_zero lt.le))).mpr
      (((P j).squeeze_ball lt.le).2 lt)
  -- the value of the immersion on an end
  have endValue : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      g x = hf j (sphereInv (f j (Q.phys x))) := fun j x hx => onA j x hx
  have endBall : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      sphereInv (f j (Q.phys x)) ∈ closedBall (0 : Ambient (m+1)) 1 ∧ f j (Q.phys x) ≠ 0 := by
    intro j x hx
    have ge : 1 ≤ ‖f j (Q.phys x)‖ := pushGe j x hx
    refine ⟨?_,fun zero => ?_⟩
    · rw [mem_closedBall_zero_iff,norm_sphereInv]
      exact inv_le_one_of_one_le₀ ge
    · rw [zero,norm_zero] at ge
      linarith
  -- an end misses the interior of its own hole
  have same : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      g x ∉ interior (hole j).image := by
    intro j x hx mem
    obtain ⟨inBall,ne⟩ := endBall j x hx
    rw [endValue j x hx,holeInt j] at mem
    obtain ⟨z,hz,eq⟩ := mem
    have zE : z ∈ (E j).image := interior_subset hz
    have zeq := hfInj j (Esub j zE) inBall eq
    rw [Eint j,zeq] at hz
    rcases hz with ⟨u,hu,eqU⟩|hz
    · have une : u ≠ 0 := by
        intro zero
        apply hu
        rw [zero]
        exact interior_subset (ballIn j (mem_closedBall_self zero_le_one))
      have val := sphereInv_inj une ne eqU
      apply hu
      rw [val,Kimage j]
      exact mem_image_of_mem _ (endIn j x hx)
    · exact sphereInv_ne_zero ne (mem_singleton_iff.mp hz)
  -- the annulus points over the outer sphere
  have sphereEnd : ∀ j, ∀ p ∈ (O j).image, p ∉ interior (I j).image →
      ∃ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j, x ∈ range Q.annulusPoint ∧
        Q.phys x = p := by
    intro j p pO pI
    have memA : p ∈ Q.annulusPiece := Or.inl (mem_iUnion.mpr ⟨j,pO,pI⟩)
    exact ⟨Q.annulusPoint ⟨p,memA⟩,Or.inl ⟨Or.inl (mem_range_self _),pO⟩,mem_range_self _,rfl⟩
  have offInner : ∀ j, ∀ p ∈ frontier (O j).image, p ∉ (I j).image := fun j p hp hI =>
    hp.2 (inner j hI)
  have frontEq : ∀ j, frontier (hole j).image =
      g '' {x | x ∈ range Q.annulusPoint ∧ Q.phys x ∈ frontier (O j).image} := by
    intro j
    rw [holeFront j,Efront j,Kfront j]
    ext y
    constructor
    · rintro ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨x,hx,ann,eq⟩ := sphereEnd j p ((O j).isClosed_image.frontier_subset hp)
        (fun h => offInner j p hp (interior_subset h))
      refine ⟨x,⟨ann,by rw [eq]; exact hp⟩,?_⟩
      rw [endValue j x hx,eq]
    · rintro ⟨x,⟨⟨y',rfl⟩,hp⟩,rfl⟩
      have hx : Q.annulusPoint y' ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j :=
        Or.inl ⟨Or.inl (mem_range_self _),(O j).isClosed_image.frontier_subset hp⟩
      rw [endValue j _ hx]
      exact ⟨_,⟨_,⟨_,hp,rfl⟩,rfl⟩,rfl⟩
  -- an end misses the interior of each hole
  have endCase : ∀ j j', ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j',
      g x ∉ interior (hole j).image := by
    intro j j' x hx mem
    by_cases e : j' = j
    · subst e
      exact same j' x hx mem
    · have out := holeOut j _ (interior_subset mem)
      have pos := side j' _ (mem_closedBall_zero_iff.mp (endBall j' x hx).1)
      rw [← endValue j' x hx,neg j j' (Ne.symm e),inner_neg_left] at pos
      linarith [out.2]
  refine ⟨g₀,g₁,δ,g,hole,P,plate,pushGe,onA,rng,
    fun j => by rw [holeImage j,Eimage j,Kint j],sg,inj,regular,?_,?_,?_,frontEq,?_⟩
  · rw [rng]
    exact subset_union_of_subset_left subset_union_right _
  · apply disjoint_left.mpr
    intro y h0 h1
    have p0 := (holeOut false y h0).2
    have p1 := (holeOut true y h1).2
    rw [flip,inner_neg_left] at p1
    linarith
  · intro j
    apply disjoint_left.mpr
    rintro y ⟨x,rfl⟩ mem
    have inRange : g x ∈ range g := mem_range_self x
    rw [rng] at inRange
    rcases inRange with (⟨x',hx',eq⟩|inBall)|⟨x',hx',eq⟩
    · have xe : x' = x := inj ((onA false x' hx').trans eq)
      exact endCase j false x (xe ▸ hx') mem
    · have out := holeOut j _ (interior_subset mem)
      rw [mem_closedBall_zero_iff] at inBall
      linarith [out.1]
    · have xe : x' = x := inj ((onA true x' hx').trans eq)
      exact endCase j true x (xe ▸ hx') mem
  · intro j y hy
    by_cases int : y ∈ interior (hole j).image
    · exact interior_mono subset_union_right int
    · have onF : y ∈ frontier (hole j).image := ⟨subset_closure hy,int⟩
      rw [holeFront j,Efront j,Kfront j] at onF
      obtain ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩ := onF
      let ψ : Ambient (m+1) → Ambient (m+1) := evert (qv j) g₀ g₁ (δ j) ∘ Ψ'.symm
      have value : ∀ p', ψ p' = hf j (sphereInv (f j p')) := fun _ => rfl
      obtain ⟨cd,ri⟩ := (P j).evert_regular (frontBig j p hp)
      have cψ : ContDiffAt ℝ ∞ ψ p :=
        ContDiffAt.comp (g := evert (qv j) g₀ g₁ (δ j)) (f := Ψ'.symm) p cd
          Ψ'.symm.contDiff.contDiffAt
      have iψ : Injective (fderiv ℝ ψ p) :=
        injective_fderiv_comp (cd.differentiableAt (by simp))
          ((Ψ'.symm.contDiff.differentiable (by simp)) p) ri
          (diffeomorph_fderiv_injective Ψ'.symm p)
      have surj : Surjective (fderiv ℝ ψ p) :=
        (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ p).toLinearMap)).mp iψ
      have strict : HasStrictFDerivAt ψ (fderiv ℝ ψ p) p := cψ.hasStrictFDerivAt (by simp)
      have nhds := strict.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
      have open' : ((I j).image)ᶜ ∈ 𝓝 p :=
        (I j).isClosed_image.isOpen_compl.mem_nhds (offInner j p hp)
      have img : ψ '' ((I j).image)ᶜ ∈ 𝓝 (ψ p) := by
        rw [← nhds]
        exact image_mem_map open'
      change ψ p ∈ interior (range g ∪ (hole j).image)
      rw [mem_interior_iff_mem_nhds]
      refine mem_of_superset img ?_
      rintro _ ⟨p',hp',rfl⟩
      by_cases pO : p' ∈ (O j).image
      · obtain ⟨x,hx,-,eq⟩ := sphereEnd j p' pO (fun h => hp' (interior_subset h))
        left
        refine ⟨x,?_⟩
        rw [endValue j x hx,eq,value]
      · right
        rw [holeImage j,value]
        refine mem_image_of_mem _ ?_
        rw [Eimage j]
        left
        refine mem_image_of_mem _ ?_
        rw [mem_compl_iff,Kint j]
        rintro ⟨p'',hp'',eq⟩
        exact pO (fInj j eq ▸ interior_subset hp'')

/-- **The injection of the native material with the fillings of its two
outer boundary spheres.** -/
theorem NativeContactChart.exists_round_fillings
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (inner : ∀ j, (I j).image ⊆ interior (O j).image)
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    ∃ (g : Q.Bridge → Ambient (m+1)) (hole : Bool → SmoothDiskEmbedding (m+1)),
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      closedBall (0 : Ambient (m+1)) 1 ⊆ range g ∧
      Disjoint (hole false).image (hole true).image ∧
      (∀ j, Disjoint (range g) (interior (hole j).image)) ∧
      (∀ j, frontier (hole j).image =
        g '' {x | x ∈ range Q.annulusPoint ∧ Q.phys x ∈ frontier (O j).image}) ∧
      (∀ j, (hole j).image ⊆ interior (range g ∪ (hole j).image)) := by
  let := A.chartedSpace
  obtain ⟨_,_,_,g,hole,_,_,_,_,_,_,rest⟩ := B.exists_round_fillings_data F i ν hs tube H O I Q
    ha ha₁ hc hρ small image nested apart buf inner A
  exact ⟨g,hole,rest⟩

end Fillings

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cap_ray_mem_outer,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_round_fillings_data,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_round_fillings] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_round_fillings
