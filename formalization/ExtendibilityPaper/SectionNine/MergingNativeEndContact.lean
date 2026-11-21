import ExtendibilityPaper.SectionNine.MergingNativeEndContactInterior
import ExtendibilityPaper.SectionNine.MergingNativeEndContactEvert

/-!
# End charts on the tight ends and the injection of the native material

For a `NativeContactChart` with ball chart `b = ballChart Q Ψ'`:

* `NativeContactChart.exists_plate`: a plate under each cap,
  `‖x‖ ≤ 1`, `(1 - δ)² < ‖x‖²`, height over the pole larger than `a`, is
  mapped by `Ψ'` into the slab of the cut. Over the slab the native
  material has only the tube sheet.
* `NativeContactChart.exists_end_charts`: maps `e j = evert ∘ b`, with the
  eversion of `MergingNativeEndContactEvert` at the pole of cap `j`, such
  that
  - `e j` is injective on the tight end `j`;
  - `e j = b` on a neighborhood of every contact point;
  - every point of the end off the middle is sent outside the closed unit
    ball;
  - the images of the two ends are disjoint;
  - in every native atlas `e j` is smooth with injective differential at
    every point of the end.
* `NativeContactChart.exists_evert_charts`, `exists_evert_injection`: the
  same charts and the glued immersion with their eversion data, the plate
  statement, and the range of the immersion: the closed unit ball with the
  two everted ends.
* `NativeContactChart.exists_injection`: by `glue_ball_middle`, in every
  native atlas the material has a smooth injective immersion into the
  ambient space.
* `exists_native_injection`: the same for the native material of the
  merging bridge, from the hypotheses of `exists_native_contact_chart`.

An end point off the middle whose ball chart value is in the unit ball is
an annulus occurrence physically inside the rounded middle. The plate
statement shows that the push of the eversion moves all of them out of the
ball before the inversion.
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

/-- A smooth map with injective differential after a regular chart map. -/
theorem regular_comp_of_fderiv {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m+1)) M] {bm : M → Ambient (m+1)}
    {f : Ambient (m+1) → Ambient (m+1)} {x : M}
    (sb : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ bm x)
    (rb : Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) bm x))
    (cf : ContDiffAt ℝ ∞ f (bm x)) (rf : Injective (fderiv ℝ f (bm x))) :
    ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ (f ∘ bm) x ∧
      Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) (f ∘ bm) x) := by
  refine ⟨cf.contMDiffAt.comp x sb,?_⟩
  have df : DifferentiableAt ℝ f (bm x) := cf.differentiableAt (by simp)
  have key : mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) (f ∘ bm) x =
      (mfderiv 𝓘(ℝ,Ambient (m+1)) 𝓘(ℝ,Ambient (m+1)) f (bm x)).comp
        (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) bm x) :=
    mfderiv_comp x df.mdifferentiableAt (sb.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at key
  intro u w h
  apply rb
  apply rf
  have h' : mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) (f ∘ bm) x u =
      mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) (f ∘ bm) x w := h
  rw [key] at h'
  exact h'

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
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
include H B

/-- **A plate under each cap is mapped into the slab of its cut.** -/
theorem NativeContactChart.exists_plate (j : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x : Ambient (m+1), ‖x‖ ≤ 1 → (1 - δ)^2 < ‖x‖^2 →
      a < ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,x⟫_ℝ →
      Ψ' x ∈ cutSlabRegion F i ν hs tube j b (b/32) := by
  have lo : (-1:ℝ) < a := by linarith
  have ρpos := BridgeSpine.TubeFaces.capRadius_pos lo ha₁
  have capImage := BridgeSpine.TubeFaces.stdCap_image (BridgeSpine.TubeFaces.facePole pole₀ j)
    lo ha₁
  have cont : Continuous (fun p : ℝ × Ambient m => Ψ' (BridgeSpine.TubeFaces.polarCollar
      (BridgeSpine.TubeFaces.facePole pole₀ j) (BridgeSpine.TubeFaces.capRadius a) ρpos p)) :=
    Ψ'.continuous.comp (BridgeSpine.TubeFaces.contDiff_polarCollar _ ρpos).continuous
  have openW := (isOpen_cutSlabRegion_of_le F i ν hs tube H j (le_refl (b/32))).preimage cont
  have sub : ({0} : Set ℝ) ×ˢ closedBall (0 : Ambient m) 1 ⊆
      (fun p : ℝ × Ambient m => Ψ' (BridgeSpine.TubeFaces.polarCollar
        (BridgeSpine.TubeFaces.facePole pole₀ j) (BridgeSpine.TubeFaces.capRadius a) ρpos p)) ⁻¹'
        cutSlabRegion F i ν hs tube j b (b/32) := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    obtain rfl : t = 0 := ht
    change Ψ' (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j)
      (BridgeSpine.TubeFaces.capRadius a) ρpos (0,y)) ∈ cutSlabRegion F i ν hs tube j b (b/32)
    rw [polarCollar_zero,diffeo_boundary B.agree]
    apply B.cap_slab j
    refine mem_image_of_mem _ ?_
    rw [← capImage]
    exact mem_image_of_mem _ hy
  obtain ⟨u,v,ou,-,hu,hv,huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (isCompact_closedBall (0 : Ambient m) 1) openW sub
  obtain ⟨δ₀,hδ₀,hball⟩ := Metric.isOpen_iff.mp ou 0 (hu rfl)
  refine ⟨min (δ₀/2) (1/2),lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro x small big height
  have δle : min (δ₀/2) (1/2) ≤ δ₀/2 := min_le_left _ _
  have δhalf : min (δ₀/2) (1/2) ≤ 1/2 := min_le_right _ _
  have δpos : 0 < min (δ₀/2) (1/2) := lt_min (by linarith) (by norm_num)
  have cs := abs_real_inner_le_norm (BridgeSpine.TubeFaces.facePole pole₀ j).val x
  rw [mem_sphere_zero_iff_norm.mp (BridgeSpine.TubeFaces.facePole pole₀ j).property,one_mul] at cs
  have innerLe := (le_abs_self _).trans cs
  have xpos : 0 < ‖x‖ := by linarith
  have near : 1 - min (δ₀/2) (1/2) < ‖x‖ := by
    by_contra le
    have := pow_le_pow_left₀ (norm_nonneg x) (le_of_not_gt le) 2
    linarith
  let n : RoundBall.Boundary (m+1) := ⟨‖x‖⁻¹ • x,by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ xpos.ne']⟩
  have hn : a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ := by
    change a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,‖x‖⁻¹ • x⟫_ℝ
    rw [real_inner_smul_right]
    have one : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ xpos).mpr small
    have ipos : (0:ℝ) ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,x⟫_ℝ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr one) ipos]
  have mem : n ∈ BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a ''
      closedBall 0 1 := by
    rw [capImage]
    exact hn
  obtain ⟨y,hy,eq⟩ := mem
  have value : BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j)
      (BridgeSpine.TubeFaces.capRadius a) ρpos (‖x‖ - 1,y) = x := by
    rw [BridgeSpine.TubeFaces.polarCollar_apply]
    have eq' : (chartAt (Ambient m) (BridgeSpine.TubeFaces.facePole pole₀ j)).symm
        (BridgeSpine.TubeFaces.capRadius a • y) = n := eq
    change (1 + (‖x‖ - 1)) • ((chartAt (Ambient m) (BridgeSpine.TubeFaces.facePole pole₀ j)).symm
      (BridgeSpine.TubeFaces.capRadius a • y)).val = x
    rw [eq']
    change (1 + (‖x‖ - 1)) • (‖x‖⁻¹ • x) = x
    rw [smul_smul,show (1 + (‖x‖ - 1)) * ‖x‖⁻¹ = 1 by
      rw [add_sub_cancel,mul_inv_cancel₀ xpos.ne'],one_smul]
  have inU : ‖x‖ - 1 ∈ u := by
    apply hball
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  have slabMem : Ψ' (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j)
      (BridgeSpine.TubeFaces.capRadius a) ρpos (‖x‖ - 1,y)) ∈
      cutSlabRegion F i ν hs tube j b (b/32) :=
    huv (show (‖x‖ - 1,y) ∈ u ×ˢ v from ⟨inU,hv hy⟩)
  rw [value] at slabMem
  exact slabMem

section Charts
variable (hc : c ≤ 1/128) (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
include hc small image nested apart ha

/-- **End charts on the two tight ends, by eversion, with their data.** The
chart of end `j` is the eversion at the pole of cap `j` after the ball
chart. The plate under the cap is mapped into the slab of the cut, and the
push of the eversion sends every point of the end out of the open ball. -/
theorem NativeContactChart.exists_evert_charts :
    ∃ (g₀ g₁ : ℝ) (δ : Bool → ℝ) (e : Bool → Q.Bridge → Ambient (m+1)),
      (∀ j, EvertParams (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)) ∧
      (∀ j, ∀ x : Ambient (m+1), ‖x‖ ≤ 1 → (1 - δ j)^2 < ‖x‖^2 →
        g₀ < ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,x⟫_ℝ →
        Ψ' x ∈ cutSlabRegion F i ν hs tube j b (b/32)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        1 ≤ ‖pushOut (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
          (ballChart Q Ψ' x)‖) ∧
      (∀ j x, e j x = evert (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
        (ballChart Q Ψ' x)) ∧
      (∀ j, InjOn (e j) (nativeTightEnd F i ν hs tube O I Q Dm'.image j)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩ nativeMiddle Q Dm'.image,
        ∀ᶠ y in 𝓝 x, e j y = ballChart Q Ψ' y) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        x ∉ nativeMiddle Q Dm'.image → 1 < ‖e j x‖) ∧
      Disjoint (e false '' nativeTightEnd F i ν hs tube O I Q Dm'.image false)
        (e true '' nativeTightEnd F i ν hs tube O I Q Dm'.image true) ∧
      ∀ A : ImmersedHalfSpaceAtlas.AtlasData Q.phys,
        letI := A.chartedSpace
        ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
          ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ (e j) x ∧
          Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) (e j) x) := by
  have hb := H.hb
  have lo : (-1:ℝ) < a := by linarith
  have ρpos := BridgeSpine.TubeFaces.capRadius_pos lo ha₁
  obtain ⟨hcont,hgt,margin⟩ := B.exists_height_margin F i ν hs tube H O I Q lo ha₁ hc
  -- the heights
  let mm : ℝ := min hcont 1
  have mgt : a < mm := lt_min hgt ha₁
  let g₀ : ℝ := a + (mm - a)/3
  let g₁ : ℝ := a + 2*(mm - a)/3
  have hg0 : a < g₀ := by change a < a + (mm - a)/3; linarith
  have hg01 : g₀ < g₁ := by change a + (mm - a)/3 < a + 2*(mm - a)/3; linarith
  have hg1 : g₁ < mm := by change a + 2*(mm - a)/3 < mm; linarith
  have hg1one : g₁ < 1 := hg1.trans_le (min_le_right _ _)
  have hg1c : g₁ < hcont := hg1.trans_le (min_le_left _ _)
  choose δ δpos δlt plate using fun j => B.exists_plate F i ν hs tube H O I Q ha ha₁ j
  let qv : Bool → Ambient (m+1) := fun j => (BridgeSpine.TubeFaces.facePole pole₀ j).val
  have unit : ∀ j, ‖qv j‖ = 1 := fun j =>
    mem_sphere_zero_iff_norm.mp (BridgeSpine.TubeFaces.facePole pole₀ j).property
  have P : ∀ j, EvertParams (qv j) g₀ g₁ (δ j) := fun j =>
    ⟨unit j,by linarith,hg01,hg1one,δpos j,δlt j⟩
  let e : Bool → Q.Bridge → Ambient (m+1) := fun j x =>
    evert (qv j) g₀ g₁ (δ j) (ballChart Q Ψ' x)
  have contb : Continuous (ballChart Q Ψ') := Ψ'.symm.continuous.comp Q.continuous_phys
  -- the identity region
  let Wid : Bool → Set (Ambient (m+1)) := fun j =>
    {z | (1 + (1 - δ j)^2)/2 < ‖z‖^2 ∧ g₁ < ⟪qv j,z⟫_ℝ ∧ g₁ * ‖z‖^2 < ⟪qv j,z⟫_ℝ}
  have openWid : ∀ j, IsOpen (Wid j) := by
    intro j
    have o1 : IsOpen {z : Ambient (m+1) | (1 + (1 - δ j)^2)/2 < ‖z‖^2} :=
      isOpen_lt continuous_const (continuous_norm.pow 2)
    have o2 : IsOpen {z : Ambient (m+1) | g₁ < ⟪qv j,z⟫_ℝ} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have o3 : IsOpen {z : Ambient (m+1) | g₁ * ‖z‖^2 < ⟪qv j,z⟫_ℝ} :=
      isOpen_lt (continuous_const.mul (continuous_norm.pow 2))
        (continuous_const.inner continuous_id)
    exact o1.inter (o2.inter o3)
  have idOn : ∀ j, ∀ z ∈ Wid j, evert (qv j) g₀ g₁ (δ j) z = z := fun j z hz =>
    (P j).evert_eq_self hz.1.le hz.2.1.le hz.2.2.le
  have pushId : ∀ j, ∀ z ∈ Wid j, pushOut (qv j) g₀ g₁ (δ j) z = z := by
    intro j z hz
    unfold pushOut
    rw [radialScale_of_one ((P j).weight_of_ge hz.1.le)]
    exact poleScale_of_one ((P j).pushFactor_of_ge hz.2.1.le)
  have contactNorm : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩
      nativeMiddle Q Dm'.image, ‖ballChart Q Ψ' x‖ = 1 := by
    intro j x hx
    obtain ⟨y,-,eq⟩ := B.cut_interior F i ν hs tube H O I Q lo ha₁ hc j hx
    rw [eq,BridgeSpine.DiskTube.norm_polarCollar _ ρpos (by norm_num : (-1:ℝ) < ((0:ℝ),y).1)]
    norm_num
  have contactId : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩
      nativeMiddle Q Dm'.image, ballChart Q Ψ' x ∈ Wid j := by
    intro j x hx
    have norm := contactNorm j x hx
    have height := margin j x hx
    have dp := δpos j
    have dl := δlt j
    refine ⟨?_,?_,?_⟩
    · rw [norm]
      nlinarith [mul_pos dp (by linarith : (0:ℝ) < 2 - δ j)]
    · exact hg1c.trans_le height
    · rw [norm,one_pow,mul_one]
      exact hg1c.trans_le height
  -- end points off the middle are pushed out of the ball
  have outside : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      x ∉ nativeMiddle Q Dm'.image → 1 < ‖pushOut (qv j) g₀ g₁ (δ j) (ballChart Q Ψ' x)‖ := by
    intro j x _ off
    by_contra le
    obtain ⟨n1,n2,n3⟩ := (P j).pushOut_le_one (le_of_not_gt le)
    have slab := plate j (ballChart Q Ψ' x) n1 n2 (hg0.trans n3)
    have value : Ψ' (ballChart Q Ψ' x) = Q.phys x := Ψ'.apply_symm_apply _
    rw [value] at slab
    obtain ⟨⟨q',n⟩,⟨hq,hn⟩,eq⟩ := slab
    obtain ⟨⟨u,rfl⟩,-⟩ := fiber_over_low_cap F i ν hs tube O I H hρ small image nested apart Q
      (cutOpenCap_subset i j hq) (by linarith [hn.1]) (by linarith [hn.2]) eq.symm
    apply off
    refine ⟨u,?_,rfl⟩
    change u.val ∈ Dm'.image
    rw [← BridgeMarkedDiskAmbient.image_closedBall B.agree]
    exact ⟨ballChart Q Ψ' (Q.tubePoint u),mem_closedBall_zero_iff.mpr n1,value⟩
  have pushGe : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      1 ≤ ‖pushOut (qv j) g₀ g₁ (δ j) (ballChart Q Ψ' x)‖ := by
    intro j x hx
    by_cases mid : x ∈ nativeMiddle Q Dm'.image
    · rw [pushId j _ (contactId j x ⟨hx,mid⟩),contactNorm j x ⟨hx,mid⟩]
    · exact (outside j x hx mid).le
  have positive : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      0 < ⟪qv j,e j x⟫_ℝ := by
    intro j x hx
    by_cases mid : x ∈ nativeMiddle Q Dm'.image
    · change 0 < ⟪qv j,evert (qv j) g₀ g₁ (δ j) (ballChart Q Ψ' x)⟫_ℝ
      rw [idOn j _ (contactId j x ⟨hx,mid⟩)]
      have := (contactId j x ⟨hx,mid⟩).2.1
      linarith
    · exact ((P j).evert_outside (outside j x hx mid)).2
  have near : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩
      nativeMiddle Q Dm'.image, ∀ᶠ y in 𝓝 x, e j y = ballChart Q Ψ' y := by
    intro j x hx
    filter_upwards [contb.continuousAt.preimage_mem_nhds
      ((openWid j).mem_nhds (contactId j x hx))] with y hy
    exact idOn j _ hy
  refine ⟨g₀,g₁,δ,e,P,fun j x n1 n2 n3 => plate j x n1 n2 (hg0.trans n3),pushGe,
    fun _ _ => rfl,?_,near,?_,?_,?_⟩
  · intro j x hx x' hx' eq
    exact B.injOn_end j hx hx' ((P j).evert_injOn (pushGe j x hx) (pushGe j x' hx') eq)
  · intro j x hx off
    exact ((P j).evert_outside (outside j x hx off)).1
  · apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨x',hx',eq⟩
    have p0 := positive false x hx
    have p1 := positive true x' hx'
    rw [eq] at p1
    have flip : qv true = -qv false := rfl
    rw [flip,inner_neg_left] at p1
    linarith
  · intro A
    let := A.chartedSpace
    intro j x hx
    by_cases mid : x ∈ nativeMiddle Q Dm'.image
    · have ev := near j x ⟨hx,mid⟩
      have ev' : e j =ᶠ[𝓝 x] ballChart Q Ψ' := ev
      refine ⟨((contMDiff_ballChart A) x).congr_of_eventuallyEq ev',?_⟩
      rw [ev'.mfderiv_eq]
      exact ballChart_regular A x
    · obtain ⟨cd,inj⟩ := (P j).evert_regular (outside j x hx mid)
      exact regular_comp_of_fderiv (bm := ballChart Q Ψ') (f := evert (qv j) g₀ g₁ (δ j))
        ((contMDiff_ballChart A) x) (ballChart_regular A x) cd inj

/-- **End charts on the two tight ends.** -/
theorem NativeContactChart.exists_end_charts :
    ∃ e : Bool → Q.Bridge → Ambient (m+1),
      (∀ j, InjOn (e j) (nativeTightEnd F i ν hs tube O I Q Dm'.image j)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩ nativeMiddle Q Dm'.image,
        ∀ᶠ y in 𝓝 x, e j y = ballChart Q Ψ' y) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        x ∉ nativeMiddle Q Dm'.image → 1 < ‖e j x‖) ∧
      Disjoint (e false '' nativeTightEnd F i ν hs tube O I Q Dm'.image false)
        (e true '' nativeTightEnd F i ν hs tube O I Q Dm'.image true) ∧
      ∀ A : ImmersedHalfSpaceAtlas.AtlasData Q.phys,
        letI := A.chartedSpace
        ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
          ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ (e j) x ∧
          Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) (e j) x) := by
  obtain ⟨_,_,_,e,_,_,_,_,rest⟩ := B.exists_evert_charts F i ν hs tube H O I Q ha ha₁ hc hρ
    small image nested apart
  exact ⟨e,rest⟩

/-- **The native material has a smooth injective immersion into the
ambient space, with its range.** On the tight end `j` the immersion is the
eversion at the pole of cap `j` after the ball chart, and its range is the
closed unit ball with the two everted ends. -/
theorem NativeContactChart.exists_evert_injection
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    ∃ (g₀ g₁ : ℝ) (δ : Bool → ℝ) (g : Q.Bridge → Ambient (m+1)),
      (∀ j, EvertParams (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)) ∧
      (∀ j, ∀ x : Ambient (m+1), ‖x‖ ≤ 1 → (1 - δ j)^2 < ‖x‖^2 →
        g₀ < ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,x⟫_ℝ →
        Ψ' x ∈ cutSlabRegion F i ν hs tube j b (b/32)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        1 ≤ ‖pushOut (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
          (ballChart Q Ψ' x)‖) ∧
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        g x = evert (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
          (ballChart Q Ψ' x)) ∧
      range g =
        (fun x => evert (BridgeSpine.TubeFaces.facePole pole₀ false).val g₀ g₁ (δ false)
          (ballChart Q Ψ' x)) '' nativeTightEnd F i ν hs tube O I Q Dm'.image false ∪
        closedBall (0 : Ambient (m+1)) 1 ∪
        (fun x => evert (BridgeSpine.TubeFaces.facePole pole₀ true).val g₀ g₁ (δ true)
          (ballChart Q Ψ' x)) '' nativeTightEnd F i ν hs tube O I Q Dm'.image true := by
  let := A.chartedSpace
  have lo : (-1:ℝ) < a := by linarith
  have ρpos := BridgeSpine.TubeFaces.capRadius_pos lo ha₁
  obtain ⟨g₀,g₁,δ,e,P,plate,pushGe,he,ia,near,endOff,sepA,reg⟩ :=
    B.exists_evert_charts F i ν hs tube H O I Q ha ha₁ hc hρ small image nested apart
  -- the chart radius is less than two
  have ρlt : BridgeSpine.TubeFaces.capRadius a < 2 := by
    unfold BridgeSpine.TubeFaces.capRadius
    have ratio : (1 - a)/(1 + a) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have : √((1 - a)/(1 + a)) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      simpa using ratio
    linarith
  let R : ℝ := 2/BridgeSpine.TubeFaces.capRadius a
  have Rgt : 1 < R := by
    change 1 < 2/BridgeSpine.TubeFaces.capRadius a
    rw [one_lt_div ρpos]
    exact ρlt
  let Nb : Bool → Set (ℝ × Ambient m) := fun _ => Ioo (-(1/2:ℝ)) (1/2) ×ˢ Metric.ball (0 : Ambient m) R
  have heightPos : ∀ j, ∀ p ∈ Nb j,
      0 < ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,
        BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j)
          (BridgeSpine.TubeFaces.capRadius a) ρpos p⟫_ℝ := by
    rintro j ⟨t,y⟩ ⟨ht,hy⟩
    rw [BridgeSpine.TubeFaces.polarCollar_apply,real_inner_smul_right,
      BridgeSpine.TubeFaces.chart_height]
    have tpos : 0 < 1 + t := by linarith [ht.1]
    have ny : ‖BridgeSpine.TubeFaces.capRadius a • y‖ < 2 := by
      rw [norm_smul,Real.norm_of_nonneg ρpos.le]
      rw [mem_ball_zero_iff] at hy
      have := mul_lt_mul_of_pos_left hy ρpos
      change _ < BridgeSpine.TubeFaces.capRadius a * (2/BridgeSpine.TubeFaces.capRadius a) at this
      rw [mul_div_cancel₀ _ ρpos.ne'] at this
      exact this
    have sq : ‖BridgeSpine.TubeFaces.capRadius a • y‖^2 < 4 := by
      nlinarith [norm_nonneg (BridgeSpine.TubeFaces.capRadius a • y)]
    have frac : 0 < (4 - ‖BridgeSpine.TubeFaces.capRadius a • y‖^2) /
        (‖BridgeSpine.TubeFaces.capRadius a • y‖^2 + 4) := div_pos (by linarith) (by positivity)
    exact mul_pos tpos frac
  have sepN : Disjoint
      (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ false)
        (BridgeSpine.TubeFaces.capRadius a) ρpos '' Nb false)
      (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ true)
        (BridgeSpine.TubeFaces.capRadius a) ρpos '' Nb true) := by
    apply disjoint_left.mpr
    rintro z ⟨p,hp,rfl⟩ ⟨p',hp',eq⟩
    have h0 := heightPos false p hp
    have h1 := heightPos true p' hp'
    rw [eq] at h1
    have flip : (BridgeSpine.TubeFaces.facePole pole₀ true).val =
        -(BridgeSpine.TubeFaces.facePole pole₀ false).val := rfl
    rw [flip,inner_neg_left] at h1
    linarith
  have transition : ∀ j,
      ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩ nativeMiddle Q Dm'.image,
      ∀ᶠ y in 𝓝 x, e j y =
        BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j)
          (BridgeSpine.TubeFaces.capRadius a) ρpos
          ((fun (_ : Bool) (p : ℝ × Ambient m) => p) j
            ((BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j)
              (BridgeSpine.TubeFaces.capRadius a) ρpos).symm (ballChart Q Ψ' y))) := by
    intro j x hx
    obtain ⟨y₀,-,eq⟩ := B.cut_interior F i ν hs tube H O I Q lo ha₁ hc j hx
    have inTarget : ballChart Q Ψ' x ∈ (BridgeSpine.TubeFaces.polarCollar
        (BridgeSpine.TubeFaces.facePole pole₀ j) (BridgeSpine.TubeFaces.capRadius a) ρpos).target := by
      rw [eq]
      exact OpenPartialHomeomorph.map_source _ ⟨show (-1:ℝ) < 0 by norm_num,mem_univ _⟩
    have contb : Continuous (ballChart Q Ψ') := Ψ'.symm.continuous.comp Q.continuous_phys
    filter_upwards [near j x hx,contb.continuousAt.preimage_mem_nhds
      ((OpenPartialHomeomorph.open_target _).mem_nhds inTarget)] with y hy hy'
    rw [hy]
    exact (OpenPartialHomeomorph.right_inv _ hy').symm
  have result := B.glue F i ν hs tube O I Q A ia (N := Nb)
    (fun _ => isOpen_Ioo.prod isOpen_ball)
    (fun _ p hp => ⟨by
      rw [show p.1 = 0 from hp.1]
      constructor <;> norm_num,closedBall_subset_ball Rgt hp.2⟩)
    (fun _ p hp => by linarith [hp.1.1]) sepN
    (U := fun _ => univ) (fun _ => isOpen_univ) (fun _ _ _ => mem_univ _)
    (C := fun _ p => p) (fun _ => contDiff_id.contDiffOn) (fun _ _ _ => rfl)
    (fun _ x _ => by
      rw [fderiv_fun_id]
      simp)
    transition endOff sepA
  obtain ⟨g,sg,inj,regular,onA,rng⟩ := result (fun j x hx => (reg A j x hx).1)
    (fun j x hx => (reg A j x hx).2)
  have he' : ∀ j, e j = fun x => evert (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
      (ballChart Q Ψ' x) := fun j => funext (he j)
  rw [he' false,he' true] at rng
  exact ⟨g₀,g₁,δ,g,P,plate,pushGe,sg,inj,regular,
    fun j x hx => (onA j x hx).trans (he j x),rng⟩

/-- **The native material has a smooth injective immersion into the
ambient space.** -/
theorem NativeContactChart.exists_injection (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    ∃ g : Q.Bridge → Ambient (m+1), ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧
      Injective g ∧ ∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x) := by
  let := A.chartedSpace
  obtain ⟨_,_,_,g,_,_,_,sg,inj,regular,_⟩ := B.exists_evert_injection F i ν hs tube H O I Q
    ha ha₁ hc hρ small image nested apart A
  exact ⟨g,sg,inj,regular⟩

end Charts

omit B in
include H in
/-- **The native material of the merging bridge has a smooth injective
immersion into the ambient space**, in every native atlas. No presentation
of the bridge is assumed. -/
theorem exists_native_injection (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (shellBuf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    ∃ g : Q.Bridge → Ambient (m+1), ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧
      Injective g ∧ ∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x) := by
  have hb := H.hb
  have nestedI : ∀ j, (I j).image ⊆ (O j).image := fun j =>
    (self_subset_thickening hb _).trans (shellBuf j)
  let pole₀ : RoundBall.Boundary (m+1) :=
    ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  obtain ⟨_,_,_,Dm',Ψ',_,_,_,_,_,_,chart⟩ :=
    exists_native_contact_chart F i ν hs tube H O I Q hb8 hc hρ small buf shellBuf apart image
      front (a := 1/2) (by norm_num) (by norm_num) pole₀
  exact chart.exists_injection F i ν hs tube H O I Q (by norm_num) (by norm_num) hc hρ small
    image nestedI apart A

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.regular_comp_of_fderiv,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_plate,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_evert_charts,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_end_charts,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_evert_injection,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_injection,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_injection] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_injection
