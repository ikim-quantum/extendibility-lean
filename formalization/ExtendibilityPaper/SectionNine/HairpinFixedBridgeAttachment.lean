import ExtendibilityPaper.SectionNine.HairpinFixedHandle

/-! One normalized handle chart, extended through *both* annular attachment
faces. The single smooth map `handleChart d (3/4) q` is an injective
immersion on a domain that enters each annulus to a positive depth. On the
whole collar of either face, and on the full attaching disk, it agrees with
the product chart of that annulus. The shape is fixed before any physical
scale or arm length is chosen. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped RealInnerProductSpace Topology ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Geometry MovingAnnuli Set Metric Real
variable {d : ℕ}

/-- The handle domain continued to depth `e` inside each annulus. -/
def bridgeDomain (d : ℕ) (K q w e : ℝ) : Set (Hairpin.Ambient d) :=
  {x | x 0∈Icc (portParameter K q (-e) true) (portParameter K q (-e) false) ∧ ‖transverse d x‖≤w}

theorem slab_compact (d : ℕ) (a b w : ℝ) :
    IsCompact {x : Hairpin.Ambient d | x 0∈Icc a b ∧ ‖transverse d x‖≤w} := by
  have h₀ : Continuous (fun x : Hairpin.Ambient d => x 0) := by fun_prop
  have ht : Continuous (fun x : Hairpin.Ambient d => ‖transverse d x‖) := by
    unfold transverse plane; fun_prop
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_Icc.preimage h₀).inter (isClosed_le ht continuous_const)
  · apply (Metric.isBounded_closedBall (x:=(0:Hairpin.Ambient d)) (r:=|a|+|b|+|w|)).subset
    rintro x ⟨hx,hw⟩
    rw [mem_closedBall_zero_iff]
    have hsplit := norm_axial_split d x
    have hax : |x 0|≤|a|+|b| := by
      rw [abs_le]
      constructor
      · linarith [hx.1,neg_abs_le a,abs_nonneg b]
      · linarith [hx.2,le_abs_self b,abs_nonneg a]
    have hw' : ‖transverse d x‖≤|w| := hw.trans (le_abs_self w)
    have hsq : ‖x‖^2≤(|a|+|b|+|w|)^2 := by
      rw [hsplit]
      nlinarith [sq_abs (x 0),abs_nonneg (x 0),norm_nonneg (transverse d x),abs_nonneg a,abs_nonneg b,
        abs_nonneg w,mul_self_le_mul_self (abs_nonneg (x 0)) hax,
        mul_self_le_mul_self (norm_nonneg (transverse d x)) hw']
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

theorem bridgeDomain_compact (d : ℕ) (K q w e : ℝ) : IsCompact (bridgeDomain d K q w e) :=
  slab_compact d _ _ w

theorem portParameter_true (K r h : ℝ) : portParameter K r h true= -√(2+(3/4+K+10-h)/r) := by
  simp [portParameter]

theorem portParameter_false (K r h : ℝ) : portParameter K r h false=√(2+(3/4+K+10-h)/r) := by
  simp [portParameter]

/-- Every port parameter of height at least `-e` lies in the deep domain. -/
theorem portParameter_mem {K q e h : ℝ} (hq : 0<q) (hh : -e≤h) (i : Bool) :
    portParameter K q h i∈Icc (portParameter K q (-e) true) (portParameter K q (-e) false) := by
  have hm : √(2+(3/4+K+10-h)/q)≤√(2+(3/4+K+10-(-e))/q) := by
    apply Real.sqrt_le_sqrt
    have := div_le_div_of_nonneg_right (show (3/4:ℝ)+K+10-h≤3/4+K+10-(-e) by linarith) hq.le
    linarith
  rw [portParameter_true,portParameter_false]
  cases i
  · rw [portParameter_false]
    exact ⟨by linarith [Real.sqrt_nonneg (2+(3/4+K+10-h)/q),Real.sqrt_nonneg (2+(3/4+K+10-(-e))/q)],hm⟩
  · rw [portParameter_true]
    exact ⟨by linarith,by linarith [Real.sqrt_nonneg (2+(3/4+K+10-h)/q),Real.sqrt_nonneg (2+(3/4+K+10-(-e))/q)]⟩

/-- The original handle, of any smaller width, lies strictly inside. -/
theorem handleDomain_subset_interior {K q w w' e : ℝ} (hK : 1≤K) (hq : 0<q) (he : 0<e) (hw : w'<w)
    {x : Hairpin.Ambient d} (hx : x∈handleDomain d K q w') :
    x 0∈Ioo (portParameter K q (-e) true) (portParameter K q (-e) false) ∧ ‖transverse d x‖<w := by
  have hp : 0<2+(3/4+K+10-0)/q := by
    have := div_pos (show 0<(3/4:ℝ)+K+10-0 by linarith) hq
    linarith
  have hm : √(2+(3/4+K+10-0)/q)<√(2+(3/4+K+10-(-e))/q) := by
    apply Real.sqrt_lt_sqrt hp.le
    have := div_lt_div_of_pos_right (show (3/4:ℝ)+K+10-0<3/4+K+10-(-e) by linarith) hq
    linarith
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hx
  rw [portParameter_true] at h₁
  rw [portParameter_false] at h₂
  rw [portParameter_true,portParameter_false]
  exact ⟨⟨by linarith,by linarith⟩,h₃.trans_lt hw⟩

/-- A fixed normalized shape of the two annuli and the handle. All of its
data precede the physical scale and the lengths of the arms. -/
structure BridgeShape (d : ℕ) where
  K : ℝ
  q : ℝ
  w : ℝ
  e : ℝ
  bound : 1≤K
  separated : K+2<q
  width_pos : 0<w
  depth_pos : 0<e
  depth_le : e≤1/2
  templateBound : ∀ x, ‖(template d).map x‖≤K
  injOn : InjOn (handleChart d (3/4) q) (bridgeDomain d K q w e)
  regular : ∀ x∈bridgeDomain d K q w e, Function.Injective (fderiv ℝ (handleChart d (3/4) q) x)
  near : ∀ x∈bridgeDomain d K q w e,
    dist (handleChart d (3/4) q x) (Hairpin.core d (3/4) q (x 0)) < 1/128
  /-- Both collars, at every height and on the full disk, in product form. -/
  collar : ∀ (i : Bool) (h : ℝ), |h|≤e →
    (fun x : Hairpin.Ambient d => handleChart d (3/4) q (plane d (portParameter K q h i) 0+x)) ''
        {x | x 0=0 ∧ ‖x‖≤w} =
      (fun v : PortPlane d => placedMap d 1 K q i (attachmentChart d (v,h))) '' closedBall 0 w
  /-- The narrow annulus is exactly the nonpositive side of each face. -/
  face : ∀ (v : PortPlane d) (h : ℝ), ‖v‖≤w → |h|≤e →
    (attachmentChart d (v,h)∈range (innerRing d).map ↔ h≤0)
  /-- On the collars the broad annulus and the arm are one material. -/
  material : ∀ (v : PortPlane d) (h : ℝ), ‖v‖≤w → |h|≤e →
    ∃ x : RoundAnnulus.Source (d+2), ∃ y : RoundBall.Source (d+2),
      ringOccurrence d x=coreOccurrence d y ∧ (markedRing d).map x=attachmentChart d (v,h) ∧
        ∀ L (hL : 0≤L), (Shoulder.core d hL).map y=attachmentChart d (v,h)

namespace BridgeShape
variable (S : BridgeShape d)

theorem q_pos : 0<S.q := by linarith [S.bound,S.separated]

/-- The handle chart reaches every point of both product collars. -/
theorem collar_point (i : Bool) (v : PortPlane d) (hv : ‖v‖≤S.w) {h : ℝ} (hh : |h|≤S.e) :
    ∃ x∈bridgeDomain d S.K S.q S.w S.e, x 0=portParameter S.K S.q h i ∧
      handleChart d (3/4) S.q x=placedMap d 1 S.K S.q i (attachmentChart d (v,h)) := by
  have hm : placedMap d 1 S.K S.q i (attachmentChart d (v,h))∈
      (fun v : PortPlane d => placedMap d 1 S.K S.q i (attachmentChart d (v,h))) '' closedBall 0 S.w :=
    ⟨v,mem_closedBall_zero_iff.mpr hv,rfl⟩
  rw [←S.collar i h hh] at hm
  obtain ⟨x,⟨hx,hw⟩,eq⟩ := hm
  let z := plane d (portParameter S.K S.q h i) 0+x
  have hz : z 0=portParameter S.K S.q h i := by simp [z,hx]
  have ht : transverse d z=x := by rw [transverse,hz]; simp [z]
  exact ⟨z,⟨hz ▸ portParameter_mem S.q_pos (abs_le.mp hh).1 i,ht ▸ hw⟩,hz,eq⟩

/-- Conversely each slice of the deep handle is a full attachment disk. -/
theorem slice_collar (i : Bool) {h : ℝ} (hh : |h|≤S.e) {x : Hairpin.Ambient d}
    (hx : x∈bridgeDomain d S.K S.q S.w S.e) (ht : x 0=portParameter S.K S.q h i) :
    ∃ v : PortPlane d, ‖v‖≤S.w ∧
      handleChart d (3/4) S.q x=placedMap d 1 S.K S.q i (attachmentChart d (v,h)) := by
  have hz : (transverse d x) 0=0 := by simp [transverse]
  have hm : handleChart d (3/4) S.q x∈
      (fun x : Hairpin.Ambient d => handleChart d (3/4) S.q (plane d (portParameter S.K S.q h i) 0+x)) ''
        {x | x 0=0 ∧ ‖x‖≤S.w} := by
    refine ⟨transverse d x,⟨hz,hx.2⟩,?_⟩
    change handleChart d (3/4) S.q (plane d (portParameter S.K S.q h i) 0+(x-plane d (x 0) 0))=_
    rw [ht]; congr 1; abel
  rw [S.collar i h hh] at hm
  obtain ⟨v,hv,eq⟩ := hm
  exact ⟨v,mem_closedBall_zero_iff.mp hv,eq.symm⟩

/-- The two ends of the single handle chart are exactly the product
collars of the annular charts: full disks at every height on both sides
of each attaching face. -/
theorem collar_image (i : Bool) :
    handleChart d (3/4) S.q '' {x | x∈bridgeDomain d S.K S.q S.w S.e ∧
        ∃ h : ℝ, |h|≤S.e ∧ x 0=portParameter S.K S.q h i} =
      (fun z : PortPlane d × ℝ => placedMap d 1 S.K S.q i (attachmentChart d z)) ''
        (closedBall 0 S.w ×ˢ Icc (-S.e) S.e) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,h,hh,ht⟩,rfl⟩
    obtain ⟨v,hv,eq⟩ := S.slice_collar i hh hx ht
    exact ⟨(v,h),⟨mem_closedBall_zero_iff.mpr hv,abs_le.mp hh⟩,eq.symm⟩
  · rintro ⟨⟨v,h⟩,⟨hv,hh⟩,rfl⟩
    obtain ⟨x,hx,ht,eq⟩ := S.collar_point i v (mem_closedBall_zero_iff.mp hv) (abs_le.mpr hh)
    exact ⟨x,⟨hx,h,abs_le.mpr hh,ht⟩,eq⟩

/-- The annular collar chart is a smooth embedding of the whole product. -/
theorem collarChart_smooth (i : Bool) :
    ContDiff ℝ ∞ (fun z : PortPlane d × ℝ => placedMap d 1 S.K S.q i (attachmentChart d z)) := by
  have h : ContDiff ℝ ∞ (fun z : PortPlane d × ℝ => attachmentChart d z) :=
    (attachmentChart d).contMDiff.contDiff
  change ContDiff ℝ ∞ (fun z : PortPlane d × ℝ =>
    plane d (-1*(S.K+1)) (ordinate S.q i)+(1:ℝ) • attachmentChart d z)
  exact contDiff_const.add (h.const_smul (1:ℝ))

theorem collarChart_injective (i : Bool) :
    Function.Injective (fun z : PortPlane d × ℝ => placedMap d 1 S.K S.q i (attachmentChart d z)) := by
  intro a b h
  apply (attachmentChart d).injective
  simpa [placedMap] using h

end BridgeShape

universe u
/-- A single shape works at every sufficiently large physical width. The
depth and width of the collars are positive before the width is chosen. -/
theorem exists_bridgeShape (d : ℕ) {wmax : ℝ} (hmax : 0<wmax) :
    ∃ S : BridgeShape d, S.w≤wmax ∧ ∀ Wmin : ℝ, ∃ M : PhysicalModel.{u} d,
      Wmin≤M.W ∧ M.K=S.K ∧ M.rad=(4*M.W)*S.q := by
  obtain ⟨K,q,hK,hq,physical⟩ := exists_physical_model_fixed_shape.{u} d
  have hq₀ : 0<q := by linarith
  obtain ⟨ε,hε,hε₁,hband,hside⟩ := exists_attachment_band d
  let e := min ε (1/2)
  have he : 0<e := lt_min hε (by norm_num)
  have heε : e≤ε := min_le_left _ _
  obtain ⟨w,hw,hi,hclose⟩ := exists_embedded_handle (d:=d) (3/4) hq₀
    (portParameter K q (-e) true) (portParameter K q (-e) false) (η:=1/128) (by norm_num)
  let w' := min w (min wmax ε)
  have hw' : 0<w' := lt_min hw (lt_min hmax hε)
  have hw'ε : w'≤ε := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : bridgeDomain d K q w' e⊆{x : Hairpin.Ambient d | x 0∈Icc (portParameter K q (-e) true)
      (portParameter K q (-e) false) ∧ ‖transverse d x‖≤w} :=
    fun _ hx => ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  obtain ⟨M₀,_,hM₀,_⟩ := physical 0
  refine ⟨⟨K,q,w',e,hK,hq,hw',he,min_le_right _ _,fun x => hM₀ ▸ M₀.templateBound x,hi.mono hsub,
    fun x hx => (hclose x (hsub hx)).1,fun x hx => (hclose x (hsub hx)).2,
    fun i h hh => hband hK hq₀ (hh.trans heε) hw'ε i,
    fun v h hv hh => (hside v h (hv.trans hw'ε) (hh.trans heε)).1,
    fun v h hv hh => (hside v h (hv.trans hw'ε) (hh.trans heε)).2⟩,
    (min_le_right _ _).trans (min_le_left _ _),physical⟩

end ExtendibilityPaper.SectionNine.HairpinJoin
