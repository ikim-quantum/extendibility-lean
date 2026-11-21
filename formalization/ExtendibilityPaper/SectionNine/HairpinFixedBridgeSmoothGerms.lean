import ExtendibilityPaper.SectionNine.HairpinFixedBridgeMaterial
import ExtendibilityPaper.SectionNine.BridgeCapOriginalAttachmentCollar

/-! Cap and handle germ charts of the fixed normalized bridge shape.

The two annuli of the fixed shape are presented by nested smooth disks, and
the handle by one linear cylinder coordinate followed by the handle chart.
At each attaching face the collar chart is the handle chart itself in the
cylinder coordinate. It is a smooth chart on a neighborhood of the full
closed attaching disk, the disk lies on the inner sphere of the annulus,
and positive collar depth leaves the filled hole. Hence the standard
attachment of two annuli and a handle exists for the actual fixed shape,
in round normal form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder ExtendibilityPaper.Geometry
open MovingAnnuli SectionEight Set Metric Topology Filter BridgeSpine BridgeSpine.CapHandle
variable {d : ℕ}

theorem graphHeight_eq {s : ℝ} (h : s≤1) : graphHeight s=6-√(49-s) := by
  have e : graphHeight s=6-√(49-(1-Real.smoothTransition (s-1))*s) := rfl
  rw [e,Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring_nf

theorem portPlane_zero (v : PortPlane d) : (v : Hairpin.Ambient d) 0=0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simpa [axis,EuclideanSpace.inner_single_left] using h

/-- Distance to the center of the annulus in round coordinates, on the
whole collar chart. -/
theorem attachment_dist_sq (v : PortPlane d) (t : ℝ) (hv : ‖v‖≤1) :
    dist ((templateChart d).symm (attachmentChart d (v,t))) (shellCenter d)^2 =
      49+t*(t-2*√(49-‖v‖^2)) := by
  rw [attachmentChart_apply,(templateChart d).symm_apply_apply]
  let a := graphHeight (‖v‖^2)+t
  let z := (v:Hairpin.Ambient d)+a • axis d
  have hz : z 0=a := by simp [z,axis,portPlane_zero]
  have ht : transverse d z=v := by
    rw [transverse,hz]; simp [z,axis,plane]
  have hq : ‖v‖^2≤1 := by nlinarith [(sq_le_sq₀ (norm_nonneg v) (by norm_num : (0:ℝ)≤1)).mpr hv]
  have he := graphHeight_eq hq
  rw [dist_eq_norm]
  change ‖z-plane d 6 0‖^2=_
  rw [norm_sub_axis_sq,hz,ht]
  change (graphHeight (‖v‖^2)+t-6)^2+‖v‖^2=49+t*(t-2*√(49-‖v‖^2))
  rw [he]
  have hs := Real.sq_sqrt (by linarith : (0:ℝ)≤49-‖v‖^2)
  linear_combination hs

theorem placedMap_one_injective (K q : ℝ) (i : Bool) :
    Function.Injective (placedMap d 1 K q i) := by
  intro a b h
  simpa [placedMap] using h

/-- Replace the function of a chart by one which agrees on the source. -/
def chartWithFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (f : X → Y) (h : EqOn e f e.source) :
    OpenPartialHomeomorph X Y where
  toFun := f
  invFun := e.symm
  source := e.source
  target := e.target
  map_source' x hx := h hx ▸ e.map_source hx
  map_target' := e.map_target'
  left_inv' x hx := by rw [←h hx]; exact e.left_inv hx
  right_inv' y hy := by rw [←h (e.map_target hy)]; exact e.right_inv hy
  open_source := e.open_source
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn.congr (fun x hx => (h hx).symm)
  continuousOn_invFun := e.continuousOn_symm

namespace BridgeShape
variable (S : BridgeShape d)

/-- Round coordinates of the annulus at one end. -/
def endChart (i : Bool) : Hairpin.Ambient d ≃ₘ[ℝ] Hairpin.Ambient d :=
  (templateChart d).trans (ambientSimilarity (plane d (-1*(S.K+1)) (ordinate S.q i)) 1 one_pos
    (LinearIsometryEquiv.refl ℝ _))

theorem endChart_apply (i : Bool) (z : Hairpin.Ambient d) :
    S.endChart i z=placedMap d 1 S.K S.q i (templateChart d z) := rfl

/-- The filled hole and the outer disk of each physical annulus. -/
def holeDisk (i : Bool) : SmoothDiskEmbedding (d+1+1) :=
  (SmoothDiskEmbedding.round (shellCenter d) 7 (by norm_num)).postcompose (S.endChart i)

def outerDisk (i : Bool) : SmoothDiskEmbedding (d+1+1) :=
  (SmoothDiskEmbedding.round (shellCenter d) 8 (by norm_num)).postcompose (S.endChart i)

theorem holeDisk_image (i : Bool) : (S.holeDisk i).image=S.endChart i '' closedBall (shellCenter d) 7 := by
  rw [holeDisk,SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image]

theorem outerDisk_image (i : Bool) : (S.outerDisk i).image=S.endChart i '' closedBall (shellCenter d) 8 := by
  rw [outerDisk,SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image]

theorem holeDisk_interior (i : Bool) :
    interior (S.holeDisk i).image=S.endChart i '' ball (shellCenter d) 7 := by
  rw [holeDisk_image]
  change interior ((S.endChart i).toHomeomorph '' _)=(S.endChart i).toHomeomorph '' _
  rw [←(S.endChart i).toHomeomorph.image_interior,interior_closedBall _ (by norm_num : (7:ℝ)≠0)]

theorem outerDisk_interior (i : Bool) :
    interior (S.outerDisk i).image=S.endChart i '' ball (shellCenter d) 8 := by
  rw [outerDisk_image]
  change interior ((S.endChart i).toHomeomorph '' _)=(S.endChart i).toHomeomorph '' _
  rw [←(S.endChart i).toHomeomorph.image_interior,interior_closedBall _ (by norm_num : (8:ℝ)≠0)]

theorem holeDisk_frontier (i : Bool) :
    frontier (S.holeDisk i).image=S.endChart i '' sphere (shellCenter d) 7 := by
  rw [holeDisk_image]
  change frontier ((S.endChart i).toHomeomorph '' _)=(S.endChart i).toHomeomorph '' _
  rw [←(S.endChart i).toHomeomorph.image_frontier,frontier_closedBall _ (by norm_num : (7:ℝ)≠0)]

theorem disks_nested (i : Bool) : (S.holeDisk i).image ⊆ interior (S.outerDisk i).image := by
  rw [holeDisk_image,outerDisk_interior]
  exact image_mono (closedBall_subset_ball (by norm_num))

/-- The physical shell between the two disks is the placed narrow annulus. -/
theorem shell_eq (i : Bool) : (S.outerDisk i).image \ interior (S.holeDisk i).image =
    placedMap d 1 S.K S.q i '' range (innerRing d).map := by
  rw [outerDisk_image,holeDisk_interior]
  have hsd := image_sdiff (f:=(S.endChart i : Hairpin.Ambient d → Hairpin.Ambient d))
    (S.endChart i).injective (closedBall (shellCenter d) 8) (ball (shellCenter d) 7)
  rw [←hsd]
  have hr : range (innerRing d).map=templateChart d '' RoundAnnulus.shell (d+2) (shellCenter d) 8 1 := by
    rw [←RoundAnnulus.physicalMap_range (d+2) (shellCenter d) 8 1 (by norm_num) (by norm_num),←range_comp]
    rfl
  rw [hr,image_image]
  apply congrArg (fun A => (fun z => placedMap d 1 S.K S.q i (templateChart d z)) '' A)
  ext z
  constructor
  · rintro ⟨h₁,h₂⟩
    have h7 : 7≤dist z (shellCenter d) := not_lt.mp (fun h => h₂ (mem_ball.mpr h))
    exact ⟨by linarith,mem_closedBall.mp h₁⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨mem_closedBall.mpr h₂,fun h => by linarith [mem_ball.mp h]⟩

/-- Half length of the handle in its own parameter. -/
def halfLength : ℝ := portParameter S.K S.q 0 false

theorem halfLength_pos : 0<S.halfLength := by
  have hq := S.q_pos
  have hK := S.bound
  rw [halfLength,portParameter_false]
  apply Real.sqrt_pos.mpr
  have := div_pos (by linarith : (0:ℝ)<3/4+S.K+10-0) hq
  linarith

theorem halfLength_sq : S.halfLength^2=2+(3/4+S.K+10)/S.q := by
  have hq := S.q_pos
  have hK := S.bound
  rw [halfLength,portParameter_false,sub_zero,Real.sq_sqrt]
  have := div_pos (by linarith : (0:ℝ)<3/4+S.K+10) hq
  linarith

/-- The transverse plane of the handle parameter domain, as an isometric
copy of the model transverse space. -/
def planeIso (d : ℕ) : Geometry.Ambient (d+1) ≃ₗᵢ[ℝ] PortPlane d :=
  (normalHyperplaneCoordinates (axis d) (by simp [axis])).symm

def transverseCopy : Geometry.Ambient (d+1) →L[ℝ] Hairpin.Ambient d :=
  (normalHyperplane (axis d)).subtypeL ∘L (planeIso d).toContinuousLinearEquiv.toContinuousLinearMap

theorem transverseCopy_zero (x : Geometry.Ambient (d+1)) : (transverseCopy (d:=d) x) 0=0 :=
  portPlane_zero _

theorem transverseCopy_norm (x : Geometry.Ambient (d+1)) : ‖transverseCopy (d:=d) x‖=‖x‖ := by
  change ‖planeIso d x‖=‖x‖
  exact (planeIso d).norm_map x

/-- The linear cylinder coordinate of the handle. The first coordinate
runs from the face at the `false` end to the face at the `true` end. -/
def tubeCoord : (ℝ × Geometry.Ambient (d+1)) →L[ℝ] Hairpin.Ambient d :=
  (ContinuousLinearMap.fst ℝ ℝ (Geometry.Ambient (d+1))).smulRight (plane d (-S.halfLength) 0) +
    (S.w/2) • (transverseCopy (d:=d) ∘L ContinuousLinearMap.snd ℝ ℝ (Geometry.Ambient (d+1)))

theorem tubeCoord_apply (p : ℝ × Geometry.Ambient (d+1)) :
    S.tubeCoord p=plane d (-S.halfLength*p.1) 0+(S.w/2) • transverseCopy (d:=d) p.2 := by
  simp only [tubeCoord,ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd',plane]
  congr 1
  module

theorem tubeCoord_zero (p : ℝ × Geometry.Ambient (d+1)) : (S.tubeCoord p) 0= -S.halfLength*p.1 := by
  rw [tubeCoord_apply]
  simp [transverseCopy_zero]

theorem tubeCoord_transverse (p : ℝ × Geometry.Ambient (d+1)) :
    transverse d (S.tubeCoord p)=(S.w/2) • transverseCopy (d:=d) p.2 := by
  rw [transverse,tubeCoord_zero,tubeCoord_apply]
  abel

theorem tubeCoord_injective : Function.Injective S.tubeCoord := by
  apply (injective_iff_map_eq_zero S.tubeCoord).mpr
  intro p hp
  have h₀ := congrArg (fun z : Hairpin.Ambient d => z 0) hp
  simp only [tubeCoord_zero] at h₀
  have h₁ : p.1=0 := by
    have := S.halfLength_pos
    have hz : (0 : Hairpin.Ambient d) 0=(0:ℝ) := rfl
    rw [hz] at h₀
    nlinarith
  have ht := congrArg (transverse d) hp
  rw [tubeCoord_transverse] at ht
  have hn := congrArg norm ht
  have ht0 : transverse d (0 : Hairpin.Ambient d)=0 := by simp [transverse,plane]
  rw [ht0,norm_smul,transverseCopy_norm,norm_zero,Real.norm_eq_abs,abs_of_pos (by linarith [S.width_pos])] at hn
  have h₂ : p.2=0 := by
    rcases mul_eq_zero.mp hn with h|h
    · linarith [S.width_pos]
    · exact norm_eq_zero.mp h
  exact Prod.ext h₁ h₂

/-- The closed model cylinder lies in the handle of half the width,
between the two attaching faces. -/
theorem tubeCoord_mem {p : ℝ × Geometry.Ambient (d+1)} (hu : |p.1|≤1) (hx : ‖p.2‖≤1) :
    S.tubeCoord p∈handleDomain d S.K S.q (S.w/2) := by
  have hT := S.halfLength_pos
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  refine ⟨?_,?_⟩
  · rw [tubeCoord_zero,portParameter_true,portParameter_false]
    change _∈Icc (-S.halfLength) S.halfLength
    rw [halfLength,portParameter_false] at *
    constructor <;> nlinarith
  · rw [tubeCoord_transverse,norm_smul,transverseCopy_norm,Real.norm_eq_abs,
      abs_of_pos (by linarith [S.width_pos])]
    nlinarith [S.width_pos]

theorem handleDomain_subset_bridgeDomain :
    handleDomain d S.K S.q (S.w/2) ⊆ bridgeDomain d S.K S.q S.w S.e := fun _ hx =>
  let h := handleDomain_subset_interior S.bound S.q_pos S.depth_pos (by linarith [S.width_pos]) hx
  ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.le⟩

/-- The handle in its cylinder coordinate. -/
def tubeMap (p : ℝ × Geometry.Ambient (d+1)) : Hairpin.Ambient d :=
  handleChart d (3/4) S.q (S.tubeCoord p)

theorem tubeMap_smooth : ContDiff ℝ ∞ S.tubeMap :=
  (handleChart_smooth (d:=d) (3/4) S.q).comp S.tubeCoord.contDiff

theorem tubeMap_injOn : InjOn S.tubeMap (Icc (-1:ℝ) 1 ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1) := by
  rintro p ⟨hp,hpx⟩ r ⟨hr,hrx⟩ eq
  apply S.tubeCoord_injective
  exact S.injOn (S.handleDomain_subset_bridgeDomain (S.tubeCoord_mem (abs_le.mpr hp) (mem_closedBall_zero_iff.mp hpx)))
    (S.handleDomain_subset_bridgeDomain (S.tubeCoord_mem (abs_le.mpr hr) (mem_closedBall_zero_iff.mp hrx))) eq

set_option synthInstance.maxHeartbeats 200000 in
theorem tubeMap_regular {p : ℝ × Geometry.Ambient (d+1)} (hp : S.tubeCoord p∈bridgeDomain d S.K S.q S.w S.e) :
    Function.Injective (fderiv ℝ S.tubeMap p) := by
  have hd : HasFDerivAt S.tubeMap ((fderiv ℝ (handleChart d (3/4) S.q) (S.tubeCoord p)).comp S.tubeCoord) p :=
    ((handleChart_smooth (d:=d) (3/4) S.q).differentiable (by simp) _).hasFDerivAt.comp p
      S.tubeCoord.hasFDerivAt
  rw [hd.fderiv]
  exact (S.regular _ hp).comp S.tubeCoord_injective

private theorem handle_chart_exists : ∃ e : OpenPartialHomeomorph (Hairpin.Ambient d) (Hairpin.Ambient d),
    bridgeDomain d S.K S.q S.w S.e ⊆ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e (handleChart d (3/4) S.q) e.source := by
  apply smooth_chart_around_compact (bridgeDomain_compact d S.K S.q S.w S.e)
    (handleChart_smooth (d:=d) (3/4) S.q) S.injOn
  intro x hx
  let D := fderiv ℝ (handleChart d (3/4) S.q) x
  have inj : Function.Injective D := S.regular x hx
  let L := (LinearEquiv.ofBijective D.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp inj⟩).toContinuousLinearEquiv
  exact ⟨L,rfl⟩

/-- The handle chart as one smooth invertible chart on a neighborhood of
the whole deep wide handle. Its function is the handle chart everywhere. -/
def handleOPH : OpenPartialHomeomorph (Hairpin.Ambient d) (Hairpin.Ambient d) :=
  chartWithFun S.handle_chart_exists.choose (handleChart d (3/4) S.q) S.handle_chart_exists.choose_spec.2.2.2

@[simp] theorem handleOPH_apply (x : Hairpin.Ambient d) : S.handleOPH x=handleChart d (3/4) S.q x := rfl

theorem handleOPH_source : bridgeDomain d S.K S.q S.w S.e ⊆ S.handleOPH.source :=
  S.handle_chart_exists.choose_spec.1

theorem handleOPH_smooth : ContDiffOn ℝ ∞ S.handleOPH S.handleOPH.source :=
  (handleChart_smooth (d:=d) (3/4) S.q).contDiffOn

theorem handleOPH_smooth_symm : ContDiffOn ℝ ∞ S.handleOPH.symm S.handleOPH.target :=
  S.handle_chart_exists.choose_spec.2.2.1

/-- The affine change from collar coordinates at one end to the cylinder. -/
def collarShift (i : Bool) : (ℝ × Geometry.Ambient (d+1)) ≃ₜ (ℝ × Geometry.Ambient (d+1)) where
  toFun p := (portSign i*(1+p.1),p.2)
  invFun p := (portSign i*p.1-1,p.2)
  left_inv p := by
    have h : portSign i*portSign i=1 := by cases i <;> norm_num [portSign]
    apply Prod.ext
    · change portSign i*(portSign i*(1+p.1))-1=p.1
      rw [←mul_assoc,h]; ring
    · rfl
  right_inv p := by
    have h : portSign i*portSign i=1 := by cases i <;> norm_num [portSign]
    apply Prod.ext
    · change portSign i*(1+(portSign i*p.1-1))=p.1
      rw [show portSign i*(1+(portSign i*p.1-1))=portSign i*portSign i*p.1 by ring,h,one_mul]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A continuous linear inverse of the cylinder coordinate. -/
def tubeEquiv : (ℝ × Geometry.Ambient (d+1)) ≃L[ℝ] Hairpin.Ambient d :=
  (LinearEquiv.ofBijective S.tubeCoord.toLinearMap ⟨S.tubeCoord_injective,by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp S.tubeCoord_injective
    simp [Module.finrank_prod]; ring⟩).toContinuousLinearEquiv

theorem tubeEquiv_apply (p : ℝ × Geometry.Ambient (d+1)) : S.tubeEquiv p=S.tubeCoord p := rfl

/-- The collar chart at one attaching face: the handle chart itself, in
collar depth and the transverse disk coordinate. Positive depth enters the
annulus. Its function is given by the same formula everywhere. -/
def collarGerm (i : Bool) : OpenPartialHomeomorph (ℝ × Geometry.Ambient (d+1)) (Geometry.Ambient (d+1+1)) :=
  ((collarShift (d:=d) i).trans S.tubeEquiv.toHomeomorph).toOpenPartialHomeomorph.trans S.handleOPH

theorem collarGerm_apply (i : Bool) (p : ℝ × Geometry.Ambient (d+1)) :
    S.collarGerm i p=S.tubeMap (portSign i*(1+p.1),p.2) := rfl

theorem collarGerm_source (i : Bool) (p : ℝ × Geometry.Ambient (d+1)) :
    p∈(S.collarGerm i).source ↔ S.tubeCoord (portSign i*(1+p.1),p.2)∈S.handleOPH.source := by
  change (p∈univ ∧ _) ↔ _
  simp only [mem_univ,true_and]
  rfl

theorem collarGerm_cover (i : Bool) :
    {0} ×ˢ closedBall (0:Geometry.Ambient (d+1)) 1 ⊆ (S.collarGerm i).source := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have ht₀ : t=0 := ht
  subst ht₀
  rw [collarGerm_source]
  apply S.handleOPH_source
  apply S.handleDomain_subset_bridgeDomain
  apply S.tubeCoord_mem
  · change |portSign i*(1+0)|≤1
    cases i <;> norm_num [portSign]
  · exact mem_closedBall_zero_iff.mp hx

theorem collarGerm_smooth (i : Bool) : ContDiffOn ℝ ∞ (S.collarGerm i) (S.collarGerm i).source := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Geometry.Ambient (d+1) => S.tubeMap (portSign i*(1+p.1),p.2)) :=
    S.tubeMap_smooth.comp (by fun_prop)
  exact h.contDiffOn

theorem collarGerm_smooth_symm (i : Bool) :
    ContDiffOn ℝ ∞ (S.collarGerm i).symm (S.collarGerm i).target := by
  have hin : ContDiff ℝ ∞ (fun y : Hairpin.Ambient d =>
      (collarShift (d:=d) i).symm (S.tubeEquiv.symm y)) := by
    have h₁ : ContDiff ℝ ∞ (fun y : Hairpin.Ambient d => S.tubeEquiv.symm y) := S.tubeEquiv.symm.contDiff
    change ContDiff ℝ ∞ (fun y : Hairpin.Ambient d =>
      (portSign i*(S.tubeEquiv.symm y).1-1,(S.tubeEquiv.symm y).2))
    exact ((contDiff_const.mul (contDiff_fst.comp h₁)).sub contDiff_const).prodMk (contDiff_snd.comp h₁)
  have ht : (S.collarGerm i).target ⊆ S.handleOPH.target := fun y hy => hy.1
  exact (hin.comp_contDiffOn (S.handleOPH_smooth_symm.mono ht))

private theorem collar_parameter (i : Bool) {t : ℝ} (ht : -1<t) :
    -S.halfLength*(portSign i*(1+t)) =
      portParameter S.K S.q (-(2*S.q+(3/4+S.K+10))*(2*t+t^2)) i := by
  have hq := S.q_pos
  have hK := S.bound
  have hT := S.halfLength_pos
  have hsq := S.halfLength_sq
  have key : √(2+(3/4+S.K+10-(-(2*S.q+(3/4+S.K+10))*(2*t+t^2)))/S.q)=S.halfLength*(1+t) := by
    have e : 2+(3/4+S.K+10-(-(2*S.q+(3/4+S.K+10))*(2*t+t^2)))/S.q=(S.halfLength*(1+t))^2 := by
      rw [mul_pow,hsq]
      field_simp
      ring
    rw [e,Real.sqrt_sq]
    exact mul_nonneg hT.le (by linarith)
  cases i
  · rw [portParameter_false,key,show portSign false=(-1:ℝ) from by simp [portSign]]; ring
  · rw [portParameter_true,key,show portSign true=(1:ℝ) from by simp [portSign]]; ring

/-- Every point of the collar chart over the closed disk lies on a slice
of the physical product collar of that annulus. -/
theorem collarGerm_slice (i : Bool) {t : ℝ} (ht : -1<t)
    (hdepth : |(-(2*S.q+(3/4+S.K+10))*(2*t+t^2))|≤S.e) {x : Geometry.Ambient (d+1)} (hx : ‖x‖≤1) :
    ∃ v : PortPlane d, ‖v‖≤S.w ∧ S.collarGerm i (t,x) =
      placedMap d 1 S.K S.q i (attachmentChart d (v,-(2*S.q+(3/4+S.K+10))*(2*t+t^2))) := by
  have hm : S.collarGerm i (t,x)∈
      (fun y : Hairpin.Ambient d => handleChart d (3/4) S.q (plane d (portParameter S.K S.q
        (-(2*S.q+(3/4+S.K+10))*(2*t+t^2)) i) 0+y)) '' {y | y 0=0 ∧ ‖y‖≤S.w} := by
    refine ⟨(S.w/2) • transverseCopy (d:=d) x,⟨by simp [transverseCopy_zero],?_⟩,?_⟩
    · rw [norm_smul,transverseCopy_norm,Real.norm_eq_abs,abs_of_pos (by linarith [S.width_pos])]
      nlinarith [S.width_pos]
    · change handleChart d (3/4) S.q _=handleChart d (3/4) S.q (S.tubeCoord (portSign i*(1+t),x))
      rw [tubeCoord_apply,←S.collar_parameter i ht]
  rw [S.collar i _ hdepth] at hm
  obtain ⟨v,hv,eq⟩ := hm
  exact ⟨v,mem_closedBall_zero_iff.mp hv,eq.symm⟩

/-- The closed attaching disk lies on the inner sphere of the annulus. -/
theorem collarGerm_face (hw : S.w≤1) (i : Bool) (x : Geometry.Ambient (d+1))
    (hx : x∈closedBall (0:Geometry.Ambient (d+1)) 1) :
    S.collarGerm i (0,x)∈frontier (S.holeDisk i).image := by
  obtain ⟨v,hv,eq⟩ := S.collarGerm_slice i (t:=0) (by norm_num) (by simp [S.depth_pos.le])
    (mem_closedBall_zero_iff.mp hx)
  rw [eq,holeDisk_frontier]
  have hd := attachment_dist_sq v (-(2*S.q+(3/4+S.K+10))*(2*0+0^2)) (hv.trans hw)
  refine ⟨(templateChart d).symm (attachmentChart d (v,-(2*S.q+(3/4+S.K+10))*(2*0+0^2))),?_,?_⟩
  · rw [mem_sphere]
    have h0 : (0:ℝ)≤dist ((templateChart d).symm (attachmentChart d
      (v,-(2*S.q+(3/4+S.K+10))*(2*0+0^2)))) (shellCenter d) := dist_nonneg
    nlinarith
  · rw [endChart_apply,(templateChart d).apply_symm_apply]

/-- Positive collar depth leaves the filled hole. -/
theorem collarGerm_side (hw : S.w≤1) (i : Bool) (x : Geometry.Ambient (d+1))
    (hx : x∈closedBall (0:Geometry.Ambient (d+1)) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), S.collarGerm i (t,x)∉interior (S.holeDisk i).image := by
  have hq := S.q_pos
  have hK := S.bound
  let A := 2*S.q+(3/4+S.K+10)
  have hA : 0<A := by dsimp [A]; linarith
  have hδ : 0 < min 1 (S.e/(3*A)) := lt_min one_pos (div_pos S.depth_pos (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht1 : t<1 := ht.2.trans_le (min_le_left _ _)
  have ht2 : 3*A*t<S.e := by
    have := (lt_div_iff₀ (by positivity : 0<3*A)).mp (ht.2.trans_le (min_le_right _ _))
    linarith
  have hneg : -A*(2*t+t^2)<0 := by nlinarith [ht.1,mul_pos hA ht.1]
  have hdepth : |(-A*(2*t+t^2))|≤S.e := by
    rw [abs_of_neg hneg]
    nlinarith [ht.1,mul_pos hA ht.1,mul_pos (mul_pos hA ht.1) ht.1]
  obtain ⟨v,hv,eq⟩ := S.collarGerm_slice i (t:=t) (by linarith [ht.1]) hdepth (mem_closedBall_zero_iff.mp hx)
  rw [eq]
  intro hin
  have hmem := interior_subset hin
  rw [holeDisk_image] at hmem
  obtain ⟨z,hz,hzeq⟩ := hmem
  rw [endChart_apply] at hzeq
  have hz' : templateChart d z=attachmentChart d (v,-A*(2*t+t^2)) :=
    placedMap_one_injective _ _ _ hzeq
  have hzs : z=(templateChart d).symm (attachmentChart d (v,-A*(2*t+t^2))) := by
    rw [←hz',(templateChart d).symm_apply_apply]
  have hd := attachment_dist_sq v (-A*(2*t+t^2)) (hv.trans hw)
  rw [←hzs] at hd
  have hle : dist z (shellCenter d)≤7 := mem_closedBall.mp hz
  have hroot : 0≤√(49-‖v‖^2) := Real.sqrt_nonneg _
  nlinarith [mul_pos_of_neg_of_neg hneg (show -A*(2*t+t^2)-2*√(49-‖v‖^2)<0 by linarith),
    mul_self_le_mul_self dist_nonneg hle]

/-- **The standard attachment of the actual fixed shape.** The two annuli
of the fixed model and the handle chart of the same model satisfy every
hypothesis of the cap and handle attachment, in round normal form. -/
theorem exists_standardAttachment (hw : S.w≤1) :
    ∃ A : StandardAttachment S.outerDisk S.holeDisk S.collarGerm, A.Round :=
  standard_attachment_exists_round S.outerDisk S.holeDisk S.disks_nested S.collarGerm S.collarGerm_cover
    S.collarGerm_smooth S.collarGerm_smooth_symm (S.collarGerm_face hw) (S.collarGerm_side hw)

end BridgeShape
end ExtendibilityPaper.SectionNine.HairpinJoin
