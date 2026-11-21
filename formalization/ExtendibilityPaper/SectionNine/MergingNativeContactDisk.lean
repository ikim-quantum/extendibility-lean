import ExtendibilityPaper.SectionNine.MergingNativeContactSetup
import ExtendibilityPaper.SectionNine.MergingNativeContactLevel
import ExtendibilityPaper.SectionNine.MergingMarkedPhysicalFaceRound

/-!
# The enlarged contact disk on the boundary of the rounded middle

On the boundary of the rounded middle `Dm`, near cut `j`, the diagonal
coordinate is `u = t - V` with `t = U + b/16` the height from the cut and
`V` the wall function. The flat face is the part `c·b ≤ u`. The part
`-(c·b) ≤ u` contains the rounded rim, and below it the boundary runs along
the wall of the tube.

* `FaceSetup.contDiffOn_chartLevel`, `isCompact_chartBand`,
  `chartLevel_regular`: in the stereographic chart of the boundary sphere,
  `u` is smooth on the preimage of the band, the part `-b/96 ≤ u ≤ c·b` is
  compact, and `u` has no critical point there.
* `FaceSetup.exists_enlarged_face`: a smooth injective immersion `f` of the
  closed `m`-disk into the boundary sphere whose image is the union of the
  flat face and the part `-b/96 ≤ u` of the boundary in the band. Its image
  is in the slab of the cut and contains every boundary point of `Dm` in
  the slab with `-b/96 < u`.
* `exists_contact_caps`: the simultaneous two-cap placement applied to the
  two enlarged disks. There is a parametrization `Dm'` of the same rounded
  middle whose two opposite round caps of height `a` contain every boundary
  point of the middle in the slab of their cut with `-b/96 < u`, and are
  contained in those slabs.

The enlarged disk is obtained from the round chart ball of the flat face by
the continuation of `MergingNativeContactLevel` along the levels of `u`.
No disk, chart or placement is assumed.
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
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c : ℝ} (H : TubeData F i ν s b c)

/-- The diagonal coordinate `t - V` at cut `j`, read in the stereographic
chart of the boundary sphere of the middle disk. -/
def chartLevel (j : Bool) (β : ℝ) (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))
    (q : RoundBall.Boundary (m+1)) (y : Ambient m) : ℝ :=
  seamTop F outN outTube β (sphereChart Ψ q y) + β/16 -
    seamWall F outN outTube (F.boundaryMap '' rim i j) β (sphereChart Ψ q y)

namespace FaceSetup
variable {j : Bool} {Dm : SmoothDiskEmbedding (m+1)} {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
  {q : RoundBall.Boundary (m+1)} {a : ℝ} (S : FaceSetup F i ν hs tube j b c Dm Ψ q a)
local notation "U" => seamTop F outN outTube b
local notation "W" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "σ" => sphereChart Ψ q
local notation "lvl" => chartLevel F i ν hs tube j b Ψ q
set_option quotPrecheck false in
local notation "Ω" => (sphereChart Ψ q ⁻¹' contactBand F i ν hs tube j s b)
include H S

theorem isOpen_chartBand : IsOpen Ω :=
  (isOpen_contactBand F i ν hs tube H j).preimage contDiff_sphereChart.continuous

/-- The diagonal coordinate is smooth on the chart preimage of the band. -/
theorem contDiffOn_chartLevel : ContDiffOn ℝ ∞ lvl Ω := by
  have h : ContDiffOn ℝ ∞ (cutWallCoordinates F i ν hs tube j b ∘ σ) Ω :=
    (cut_coords_smooth F i ν hs tube H j).comp contDiff_sphereChart.contDiffOn
      (fun y hy => hy.2.1)
  exact (h.fst.add contDiffOn_const).sub h.snd

theorem band_slab {y : E} (hy : y ∈ Ω) : σ y ∈ cutSlabRegion F i ν hs tube j b (b/32) :=
  slab_mono F i ν hs tube j (by linarith [H.hb]) hy.1

/-- **The part `-b/96 ≤ u ≤ c·b` of the chart is compact.** -/
theorem isCompact_chartBand : IsCompact {y | y ∈ Ω ∧ -b/96 ≤ lvl y ∧ lvl y ≤ c*b} := by
  have hb := H.hb
  have bs := H.hbs
  have eps := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right S.small hb.le]
  let Kray : Set (Ambient (m+1)) :=
    Dm.image ∩ ray '' (cap i j ×ˢ Icc (7*b/16 - (b/96 + c*b)) (7*b/16))
  let uf : Ambient (m+1) → ℝ := fun x => U x + b/16 - W x
  have ct : Continuous ray := (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
    (continuous_snd.smul ((outN).map.contMDiff.continuous.comp continuous_fst))
  have closedCap : IsClosed (cap i j) := by
    cases j <;> first | exact isClosed_le (continuous_boundary_coordinate i) continuous_const
                      | exact isClosed_le continuous_const (continuous_boundary_coordinate i)
  have compactK : IsCompact Kray :=
    Dm.isCompact_image.inter_right ((closedCap.isCompact.prod isCompact_Icc).image ct).isClosed
  have kraySlab : Kray ⊆ cutSlabRegion F i ν hs tube j b (b/48) := by
    rintro x ⟨inD,⟨q',n⟩,⟨hq,hn⟩,eq⟩
    have hT := S.sub inD
    have noRim : q' ∈ rim i j → False := fun hr => by
      have out := not_mem_tube_of_rim F i ν hs tube H j hr (τ := n - 7*b/16)
        (abs_le.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩)
      rw [show 7*b/16 + (n - 7*b/16) = n by ring] at out
      have hT' : ray (q',n) ∈ roundedTubeBody F i ν hs tube b c := by
        rw [eq]
        exact hT
      exact out hT'
    have hoc : q' ∈ cutOpenCap i j := by
      cases j
      · exact lt_of_le_of_ne hq (fun e => noRim e)
      · exact lt_of_le_of_ne hq (fun e => noRim e.symm)
    exact ⟨(q',n),⟨hoc,⟨by linarith [hn.1],by linarith [hn.2]⟩⟩,eq⟩
  have contU : ContinuousOn uf (cutSlabRegion F i ν hs tube j b (b/32)) :=
    (continuous_fst.sub continuous_snd).comp_continuousOn
      (continuousOn_slab F i ν hs tube H j (le_refl (b/32)))
  have closedC : IsClosed (Kray ∩ uf ⁻¹' Icc (-b/96) (c*b)) :=
    (contU.mono (kraySlab.trans (slab_mono F i ν hs tube j (by linarith)))).preimage_isClosed_of_isClosed
      compactK.isClosed isClosed_Icc
  have eq : {y | y ∈ Ω ∧ -b/96 ≤ lvl y ∧ lvl y ≤ c*b} = σ ⁻¹' (Kray ∩ uf ⁻¹' Icc (-b/96) (c*b)) := by
    ext y
    constructor
    · rintro ⟨hΩ,lo,hi⟩
      change -b/96 ≤ U (σ y) + b/16 - W (σ y) at lo
      change U (σ y) + b/16 - W (σ y) ≤ c*b at hi
      have slab := S.band_slab F i ν hs tube H hΩ
      have zero := S.chart_zero F i ν hs tube H slab
      have wall := profile_band eps zero hi
      have top := (le_smoothMax_left eps (U (σ y) + b/16) (W (σ y))).trans zero.le
      obtain ⟨⟨q',n⟩,⟨hq,hn⟩,e⟩ := hΩ.1
      have hU : U (σ y) = n - b/2 := by
        rw [← e]
        exact slab_height F i ν hs tube H (by linarith : b/48 ≤ b/32) q' hn
      exact ⟨⟨S.chart_mem_image F i ν hs tube H y,(q',n),
        ⟨cutOpenCap_subset i j hq,⟨by linarith,by linarith⟩⟩,e⟩,lo,hi⟩
    · rintro ⟨⟨inD,rep⟩,lo,hi⟩
      change -b/96 ≤ U (σ y) + b/16 - W (σ y) at lo
      change U (σ y) + b/16 - W (σ y) ≤ c*b at hi
      have slab48 := kraySlab ⟨inD,rep⟩
      have slab := slab_mono F i ν hs tube j (by linarith : b/48 ≤ b/32) slab48
      have zero := S.chart_zero F i ν hs tube H slab
      have wall := profile_band eps zero hi
      have neg := (slab_tube_iff F i ν hs tube H j le_rfl slab).mp (S.sub inD)
      have sm := slab_submersion F i ν hs tube H j slab48 ⟨by linarith,by linarith⟩
      exact ⟨⟨slab48,sm.1,trivial,
        (show W (σ y) ∈ Ioo (-b/12) (b/32) from ⟨by linarith,by linarith⟩)⟩,lo,hi⟩
  rw [eq]
  refine (isCompact_closedBall (0:E) (BridgeSpine.TubeFaces.capRadius (-a))).of_isClosed_subset
    (closedC.preimage contDiff_sphereChart.continuous) ?_
  intro y hy
  exact S.chart_bounded F i ν hs tube H
    (slab_mono F i ν hs tube j (by linarith : b/48 ≤ b/32) (kraySlab hy.1))

/-- **The diagonal coordinate has no critical point on the chart band.** -/
theorem chartLevel_regular {y : E} (hy : y ∈ Ω) : fderiv ℝ lvl y ≠ 0 := by
  intro zeroD
  have hb := H.hb
  have eps := mul_pos H.hc0 hb
  have openΩ := S.isOpen_chartBand F i ν hs tube H
  have range := hy.2.2.2
  change W (σ y) ∈ Ioo (-b/12) (b/32) at range
  have surj := (slab_submersion F i ν hs tube H j hy.1 ⟨range.1.le,range.2.le⟩).2
  have dcw : DifferentiableAt ℝ (cutWallCoordinates F i ν hs tube j b) (σ y) :=
    ((cut_coords_smooth F i ν hs tube H j).contDiffAt
      (isOpen_thickening.mem_nhds hy.2.1)).differentiableAt (by simp)
  have dσ : DifferentiableAt ℝ σ y := (contDiff_sphereChart.differentiable (by simp)) y
  let L := fderiv ℝ (cutWallCoordinates F i ν hs tube j b) (σ y)
  let Sd := fderiv ℝ σ y
  have hp : HasFDerivAt (cutWallCoordinates F i ν hs tube j b ∘ σ) (L.comp Sd) y :=
    HasFDerivAt.comp (g := cutWallCoordinates F i ν hs tube j b) (f := σ) y dcw.hasFDerivAt
      dσ.hasFDerivAt
  have hp1 : HasFDerivAt (fun y => (cutWallCoordinates F i ν hs tube j b (σ y)).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.comp Sd)) y :=
    HasFDerivAt.comp (g := fun p : ℝ × ℝ => p.1) (f := cutWallCoordinates F i ν hs tube j b ∘ σ)
      y (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt hp
  have hp2 : HasFDerivAt (fun y => (cutWallCoordinates F i ν hs tube j b (σ y)).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.comp Sd)) y :=
    HasFDerivAt.comp (g := fun p : ℝ × ℝ => p.2) (f := cutWallCoordinates F i ν hs tube j b ∘ σ)
      y (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt hp
  have hg : HasFDerivAt lvl ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.comp Sd) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.comp Sd)) y := (hp1.add_const (b/16)).sub hp2
  have diffZero : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.comp Sd) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.comp Sd) = 0 := hg.fderiv.symm.trans zeroD
  have hg0 : HasFDerivAt lvl (0 : E →L[ℝ] ℝ) y := by
    rw [← zeroD]
    exact hg.differentiableAt.hasFDerivAt
  let outer : ℝ → ℝ := fun r => -((c*b) * softPlus (r/(c*b)))
  have douter : DifferentiableAt ℝ outer (lvl y) :=
    ((contDiff_const.mul (contDiff_softPlus.comp (contDiff_id.div_const (c*b)))).neg.differentiable
      (by simp)) _
  have hk : HasFDerivAt (outer ∘ lvl) ((fderiv ℝ outer (lvl y)).comp (0 : E →L[ℝ] ℝ)) y :=
    HasFDerivAt.comp (g := outer) (f := lvl) y douter.hasFDerivAt hg0
  have ev : (fun y' => (cutWallCoordinates F i ν hs tube j b (σ y')).2) =ᶠ[𝓝 y] outer ∘ lvl := by
    filter_upwards [openΩ.mem_nhds hy] with y' hy'
    have zero := S.chart_zero F i ν hs tube H (S.band_slab F i ν hs tube H hy')
    rw [smoothMax] at zero
    change W (σ y') = -((c*b) * softPlus ((U (σ y') + b/16 - W (σ y'))/(c*b)))
    linarith
  have h2 := hk.congr_of_eventuallyEq ev
  have sndZero : (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.comp Sd) = 0 :=
    (hp2.unique h2).trans (ContinuousLinearMap.comp_zero _)
  have fstZero : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.comp Sd) = 0 := by
    rw [sndZero,sub_zero] at diffZero
    exact diffZero
  have zeroLS : L.comp Sd = 0 := by
    ext w
    · have := congrArg (fun A : E →L[ℝ] ℝ => A w) fstZero
      simpa using this
    · have := congrArg (fun A : E →L[ℝ] ℝ => A w) sndZero
      simpa using this
  have dim : Module.finrank ℝ (Ambient m) + 1 = Module.finrank ℝ (Ambient (m+1)) := by
    simp [Ambient]
  exact not_injective_into_kernel dim L Sd surj (sphereChart_regular y) zeroLS

/-- **The enlarged contact disk.** A smooth injective immersion of the
closed disk into the boundary sphere of `Dm` whose image is in the slab of
cut `j` and contains every boundary point of `Dm` in that slab with
`-b/96 < t - V`. -/
theorem exists_enlarged_face :
    ∃ f : RoundBall.Source m → Sph, ContMDiff (𝓡∂ m) (𝓡 m) ∞ f ∧ Injective f ∧
      (∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) ∧
      Dm.boundaryMap '' range f ⊆ cutSlabRegion F i ν hs tube j b (b/32) ∧
      frontier Dm.image ∩ (cutSlabRegion F i ν hs tube j b (b/32) ∩
        {x | -b/96 < U x + b/16 - W x}) ⊆ Dm.boundaryMap '' range f := by
  have hb := H.hb
  have eps := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right S.small hb.le]
  have apos := S.pos
  have alt := S.lt
  let ρa := BridgeSpine.TubeFaces.capRadius a
  have ρpos : 0 < ρa := BridgeSpine.TubeFaces.capRadius_pos (by linarith) alt
  have openΩ := S.isOpen_chartBand F i ν hs tube H
  have onFace : ∀ y ∈ closedBall (0:E) ρa,
      σ y ∈ cutSlabRegion F i ν hs tube j b (b/32) ∧ c*b ≤ lvl y := by
    intro y hy
    have face := (S.chart_face_iff F i ν hs tube H y).mp hy
    obtain ⟨slab,flat,wall⟩ := face_mem_slab F i ν hs tube H j (by positivity : (0:ℝ) < b/32)
      face (S.sub (S.chart_mem_image F i ν hs tube H y))
    refine ⟨slab,?_⟩
    change c*b ≤ U (σ y) + b/16 - W (σ y)
    linarith
  obtain ⟨D,img,-⟩ := exists_diffeomorph_ball_of_regular_band openΩ
    (S.contDiffOn_chartLevel F i ν hs tube H) ρpos (by linarith : -b/96 ≤ c*b)
    (fun y hy => S.sphere_mem_band F i ν hs tube H hy)
    (fun y hy _ => (onFace y hy).2)
    (fun y hy level => S.chart_flat F i ν hs tube H (S.band_slab F i ν hs tube H hy) level)
    (S.isCompact_chartBand F i ν hs tube H)
    (fun y hy _ _ => S.chartLevel_regular F i ν hs tube H hy)
  let Big : Set E := closedBall 0 ρa ∪ {y | y ∈ Ω ∧ -b/96 ≤ lvl y}
  let κ : E → E := fun w => D.symm (ρa • w)
  let ι : E → Ambient (m+1) := fun w => σ (κ w)
  have sκ : ContDiff ℝ ∞ κ := D.symm.contMDiff.contDiff.comp (contDiff_id.const_smul ρa)
  have sι : ContDiff ℝ ∞ ι := contDiff_sphereChart.comp sκ
  have injκ : Injective κ := fun w w' h =>
    smul_right_injective E ρpos.ne' (D.symm.injective h)
  have injι : Injective ι := fun w w' h => injκ (sphereChart_injective h)
  have regι : ∀ w, Injective (fderiv ℝ ι w) := by
    intro w
    have dκ : DifferentiableAt ℝ κ w := (sκ.differentiable (by simp)) w
    have regκ : Injective (fderiv ℝ κ w) := by
      apply injective_fderiv_of_leftInverse (g := fun y => ρa⁻¹ • D y) dκ
        (((D.contMDiff.contDiff.differentiable (by simp)) _).const_smul ρa⁻¹)
      refine Filter.Eventually.of_forall fun z => ?_
      change ρa⁻¹ • D (D.symm (ρa • z)) = z
      rw [D.apply_symm_apply,inv_smul_smul₀ ρpos.ne']
    have hcomp : HasFDerivAt ι ((fderiv ℝ σ (κ w)).comp (fderiv ℝ κ w)) w :=
      HasFDerivAt.comp (g := σ) (f := κ) w
        ((contDiff_sphereChart.differentiable (by simp)) (κ w)).hasFDerivAt dκ.hasFDerivAt
    rw [hcomp.fderiv,ContinuousLinearMap.coe_comp]
    exact (sphereChart_regular (κ w)).comp regκ
  have scale : (fun w : E => ρa • w) '' closedBall (0:E) 1 = closedBall (0:E) ρa := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_smul,Real.norm_of_nonneg ρpos.le]
      nlinarith
    · intro hy
      refine ⟨ρa⁻¹ • y,?_,smul_inv_smul₀ ρpos.ne' y⟩
      rw [mem_closedBall_zero_iff] at hy ⊢
      rw [norm_smul,norm_inv,Real.norm_of_nonneg ρpos.le,inv_mul_le_iff₀ ρpos,mul_one]
      exact hy
  have back : D.symm '' closedBall (0:E) ρa = Big := by
    rw [← img,D.symm_image_image]
  have imgι : ι '' closedBall (0:E) 1 = σ '' Big := by
    have step : ι '' closedBall (0:E) 1 =
        σ '' (D.symm '' ((fun w : E => ρa • w) '' closedBall (0:E) 1)) := by
      rw [image_image,image_image]
    rw [step,scale,back]
  have onD : ι '' closedBall (0:E) 1 ⊆ Set.range Dm.boundaryMap := by
    rintro _ ⟨w,-,rfl⟩
    change σ (κ w) ∈ _
    rw [sphereChart_eq S.agree]
    exact mem_range_self _
  obtain ⟨f,sf,injf,regf,-,rangef⟩ := MarkedFace.marked_face_of_immersion Dm
    (LinearIsometryEquiv.refl ℝ (Ambient m)) sι injι.injOn (fun w _ => regι w) onD
  refine ⟨f,sf,injf,regf,?_,?_⟩
  · rw [rangef,imgι]
    rintro _ ⟨y,(hy|hy),rfl⟩
    · exact (onFace y hy).1
    · exact S.band_slab F i ν hs tube H hy.1
  · rw [rangef,imgι]
    rintro x ⟨fr,slab,level⟩
    change -b/96 < U x + b/16 - W x at level
    have inD : x ∈ Dm.image := Dm.isCompact_image.isClosed.frontier_subset fr
    rw [← Dm.boundaryMap_range_eq_frontier] at fr
    obtain ⟨n,rfl⟩ := fr
    have chart : ∃ y : E, σ y = Dm.boundaryMap n := by
      by_cases h : -a ≤ ⟪q.val,n.val⟫_ℝ
      · obtain ⟨y,-,eq⟩ := sphereChart_surj_of_inner (Ψ := Ψ) S.agree (by linarith)
          (by linarith) h
        exact ⟨y,eq⟩
      · have inOther : Dm.boundaryMap n ∈ cutFace F i ν hs tube (!j) b c := by
          rw [← S.other]
          exact mem_image_of_mem _ (le_of_not_ge h)
        have slabOther := (face_mem_slab F i ν hs tube H (!j) (by positivity : (0:ℝ) < b/32)
          inOther (S.sub inD)).1
        have eq := slab_cap_unique F i ν hs tube H le_rfl le_rfl slab slabOther
        cases j <;> simp at eq
    obtain ⟨y,eq⟩ := chart
    rw [← eq] at slab level inD ⊢
    refine mem_image_of_mem _ ?_
    by_cases flat : c*b ≤ U (σ y) + b/16 - W (σ y)
    · exact Or.inl (S.chart_flat F i ν hs tube H slab flat)
    · have zero := S.chart_zero F i ν hs tube H slab
      have wall := profile_band eps zero (le_of_not_ge flat)
      have top := (le_smoothMax_left eps (U (σ y) + b/16) (W (σ y))).trans zero.le
      have neg := (slab_tube_iff F i ν hs tube H j le_rfl slab).mp (S.sub inD)
      have slab48 : σ y ∈ cutSlabRegion F i ν hs tube j b (b/48) := by
        obtain ⟨⟨q',n'⟩,⟨hq,hn⟩,e⟩ := slab
        have hU : U (σ y) = n' - b/2 := by
          rw [← e]
          exact slab_height F i ν hs tube H le_rfl q' hn
        exact ⟨(q',n'),⟨hq,⟨by linarith,by linarith⟩⟩,e⟩
      have sm := slab_submersion F i ν hs tube H j slab48 ⟨by linarith,by linarith⟩
      exact Or.inr ⟨⟨slab48,sm.1,trivial,
        (show W (σ y) ∈ Ioo (-b/12) (b/32) from ⟨by linarith,by linarith⟩)⟩,le_of_lt level⟩

end FaceSetup

/-! ### Both ends -/

include H in
/-- **The two-cap placement of the enlarged contact disks.** For a rounded
middle whose flat faces are the two opposite caps of height `a` about
`pole₀`, with the middle seam profile in the cut collars, there is a
parametrization of the same disk whose two opposite caps of height `a` are
in the slabs of their cuts and contain every boundary point of the middle
in those slabs with `-b/96 < t - V`. -/
theorem exists_contact_caps (hc : c ≤ 1/128) {Dm : SmoothDiskEmbedding (m+1)}
    (sub : Dm.image ⊆ roundedTubeBody F i ν hs tube b c)
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph)
    (first : Dm.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} =
      cutFace F i ν hs tube false b c)
    (second : Dm.boundaryMap '' {n : Sph | ⟪pole₀.val,n.val⟫_ℝ ≤ -a} =
      cutFace F i ν hs tube true b c)
    (profile : ∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
      CutCollar F i ν hs tube j b c (b/32) R Φ →
      ∃ Sh : Set (Ambient (m+1)), SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image Sh) :
    ∃ Dm' : SmoothDiskEmbedding (m+1), Dm'.image = Dm.image ∧
      ∀ j, Dm'.boundaryMap ''
          {n : Sph | a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ} ⊆
          cutSlabRegion F i ν hs tube j b (b/32) ∧
        frontier Dm.image ∩ (cutSlabRegion F i ν hs tube j b (b/32) ∩
          {x | -b/96 < seamTop F outN outTube b x + b/16 -
            seamWall F outN outTube (F.boundaryMap '' rim i j) b x}) ⊆
          Dm'.boundaryMap ''
            {n : Sph | a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ} := by
  obtain ⟨Ψ,agree⟩ := BridgeMarkedDiskAmbient.exists_ambient_extension Dm
  have flip : {n : Sph | ⟪pole₀.val,n.val⟫_ℝ ≤ -a} = {n : Sph | a ≤ ⟪(-pole₀).val,n.val⟫_ℝ} := by
    ext n
    change ⟪pole₀.val,n.val⟫_ℝ ≤ -a ↔ a ≤ ⟪-pole₀.val,n.val⟫_ℝ
    rw [inner_neg_left]
    constructor <;> intro h <;> linarith
  have flip' : {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} = {n : Sph | ⟪(-pole₀).val,n.val⟫_ℝ ≤ -a} := by
    ext n
    change a ≤ ⟪pole₀.val,n.val⟫_ℝ ↔ ⟪-pole₀.val,n.val⟫_ℝ ≤ -a
    rw [inner_neg_left]
    constructor <;> intro h <;> linarith
  have prof : ∀ j, ∃ (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1))
      (Sh : Set (Ambient (m+1))), CutCollar F i ν hs tube j b c (b/32) R Φ ∧
      SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image Sh := by
    intro j
    obtain ⟨R,-,Φ,-,C⟩ := exists_fixed_cut_collar F i ν hs tube H j
    obtain ⟨Sh,P⟩ := profile j R Φ C
    exact ⟨R,Φ,Sh,C,P⟩
  have S0 : FaceSetup F i ν hs tube false b c Dm Ψ pole₀ a :=
    ⟨agree,ha,ha₁,first,second,sub,hc,prof false⟩
  have S1 : FaceSetup F i ν hs tube true b c Dm Ψ (-pole₀) a :=
    ⟨agree,ha,ha₁,by rw [← flip]; exact second,by rw [← flip']; exact first,sub,hc,prof true⟩
  obtain ⟨f0,s0,i0,r0,in0,big0⟩ := S0.exists_enlarged_face F i ν hs tube H
  obtain ⟨f1,s1,i1,r1,in1,big1⟩ := S1.exists_enlarged_face F i ν hs tube H
  let f : Bool → RoundBall.Source m → Sph := fun j => bif j then f1 else f0
  have apart : Disjoint (range (f false)) (range (f true)) := by
    apply disjoint_left.mpr
    rintro n ⟨x,rfl⟩ ⟨x',eq⟩
    have m0 : Dm.boundaryMap (f0 x) ∈ cutSlabRegion F i ν hs tube false b (b/32) :=
      in0 ⟨f0 x,mem_range_self x,rfl⟩
    have m1 : Dm.boundaryMap (f0 x) ∈ cutSlabRegion F i ν hs tube true b (b/32) :=
      in1 ⟨f1 x',mem_range_self x',congrArg Dm.boundaryMap eq⟩
    have := slab_cap_unique F i ν hs tube H le_rfl le_rfl m0 m1
    simp at this
  obtain ⟨Dm',same,cap0,cap1⟩ := MarkedFace.round_faces_of_marked_faces Dm f
    (fun j => by cases j <;> assumption) (fun j => by cases j <;> assumption)
    (fun j => by cases j <;> assumption) apart ha ha₁ pole₀
  refine ⟨Dm',same,fun j => ?_⟩
  cases j
  · change Dm'.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} ⊆ _ ∧
      _ ⊆ Dm'.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ}
    rw [cap0]
    exact ⟨in0,big0⟩
  · change Dm'.boundaryMap '' {n : Sph | a ≤ ⟪(-pole₀).val,n.val⟫_ℝ} ⊆ _ ∧
      _ ⊆ Dm'.boundaryMap '' {n : Sph | a ≤ ⟪(-pole₀).val,n.val⟫_ℝ}
    rw [← flip,cap1]
    exact ⟨in1,big1⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.contDiffOn_chartLevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.isCompact_chartBand,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.chartLevel_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.exists_enlarged_face,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_contact_caps] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_contact_caps
