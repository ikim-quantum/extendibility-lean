import ExtendibilityPaper.SectionNine.BridgeThreeDiskReferencePieces

/-! The reference attachment of three balls is the round ball.

The inverses of the three unfoldings place three closed unit balls in the
closed unit ball: `packMid`, `packEnd0` and `packEnd1`. They are
continuous and injective, and their images cover the ball. Two images meet
exactly along an attaching disk:

* the middle ball and the far end ball are glued along their back
  hemispheres by the identity;
* the near end ball and the middle ball are glued by the transition
  `fold ∘ sigma`, which maps the back hemisphere of the end onto the cap
  `8/17 ≤ ⟪p, w⟫` of the middle ball and is regular on it;
* the two end balls are disjoint.

So the closed unit ball is the attachment of three balls along two disks
of the middle ball and one disk of each end. The attaching disks of the
middle ball are disjoint. Each placement is the inverse of a map which is
smooth near its piece and regular off the rims, where it is a complex
square in the planes through the axis. All of it commutes with the linear
isometries fixing the axis. -/
noncomputable section
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : V}

omit [InnerProductSpace ℝ V] in
/-- The inverse of a continuous bijection from a compact set is continuous. -/
theorem continuousOn_invFunOn {f : V → V} {K B : Set V} (hK : IsCompact K)
    (hf : ContinuousOn f K) (bij : BijOn f K B) : ContinuousOn (invFunOn f K) B := by
  have inv := bij.invOn_invFunOn
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (K ∩ C),((hK.inter_right hC).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed,?_⟩
  ext w
  constructor
  · rintro ⟨hw,hB⟩
    exact ⟨⟨invFunOn f K w,⟨(bij.symm inv.symm).mapsTo hB,hw⟩,inv.2 hB⟩,hB⟩
  · rintro ⟨⟨v,⟨hv,hC'⟩,rfl⟩,hB⟩
    refine ⟨?_,hB⟩
    change invFunOn f K (f v)∈C
    rw [inv.1 hv]
    exact hC'

/-- The transition between the near end ball and the middle ball. -/
def transition (p : V) (w : V) : V := fold p (sigma p w)

/-- The transition is regular on the part of the unit sphere which the
inversion sends to the open hemisphere of `p`. This contains the back
hemisphere and a neighborhood of its rim in the sphere. -/
theorem transition_regularAt (hp : ‖p‖=1) {w : V} (n : ‖w‖=1) (u : ⟪p,w⟫_ℝ<4/5) :
    RegularAt (transition p) w := by
  have sq := inner_sq_le hp w
  rw [n,one_pow] at sq
  have u1 : -1 ≤ ⟪p,w⟫_ℝ := by nlinarith
  have pos : 0 < ⟪p,sigma p w⟫_ℝ := by
    rw [inner_sigma_sphere hp n]
    exact div_pos (by linarith) (by linarith)
  have mem : sigma p w∈halfBall p := ⟨(norm_sigma_eq_one hp n).le,pos.le⟩
  exact RegularAt.comp (g:=fold p) (f:=sigma p)
    (fold_regularAt hp mem (fun h => pos.ne' h.2)) (sigma_regularAt hp n.le)

theorem contDiffAt_transition (hp : ‖p‖=1) {w : V} (n : ‖w‖=1) (u : ⟪p,w⟫_ℝ<4/5) :
    ContDiffAt ℝ ∞ (transition p) w := by
  have sq := inner_sq_le hp w
  rw [n,one_pow] at sq
  have u1 : -1 ≤ ⟪p,w⟫_ℝ := by nlinarith
  have pos : 0 < ⟪p,sigma p w⟫_ℝ := by
    rw [inner_sigma_sphere hp n]
    exact div_pos (by linarith) (by linarith)
  have mem : sigma p w∈halfBall p := ⟨(norm_sigma_eq_one hp n).le,pos.le⟩
  exact ContDiffAt.comp w (contDiffAt_fold_of_mem hp mem) (contDiffAt_sigma hp n.le)

/-- The transition maps that part of the unit sphere into the unit sphere. -/
theorem norm_transition (hp : ‖p‖=1) {w : V} (n : ‖w‖=1) (u : ⟪p,w⟫_ℝ ≤ 4/5) :
    ‖transition p w‖=1 := by
  have sq := inner_sq_le hp w
  rw [n,one_pow] at sq
  have u1 : -1 ≤ ⟪p,w⟫_ℝ := by nlinarith
  have pos : 0 ≤ ⟪p,sigma p w⟫_ℝ := by
    rw [inner_sigma_sphere hp n]
    exact div_nonneg (by linarith) (by linarith)
  have ns := norm_sigma_eq_one hp n
  exact (norm_fold_eq_one_iff hp ⟨ns.le,pos⟩).mpr (Or.inr ns)

/-- The transition is injective there. -/
theorem transition_injOn (hp : ‖p‖=1) :
    InjOn (transition p) {w | ‖w‖=1 ∧ ⟪p,w⟫_ℝ ≤ 4/5} := by
  intro w hw w' hw' e
  have side {x : V} (hx : x∈{w : V | ‖w‖=1 ∧ ⟪p,w⟫_ℝ ≤ 4/5}) : sigma p x∈halfBall p := by
    have sq := inner_sq_le hp x
    rw [hx.1,one_pow] at sq
    have u1 : -1 ≤ ⟪p,x⟫_ℝ := by nlinarith
    refine ⟨(norm_sigma_eq_one hp hx.1).le,?_⟩
    rw [inner_sigma_sphere hp hx.1]
    exact div_nonneg (by linarith [hx.2]) (by linarith [hx.2])
  have := fold_injOn hp (side hw) (side hw') e
  rw [←sigma_sigma hp hw.1.le,this,sigma_sigma hp hw'.1.le]

theorem transition_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (w : V) :
    transition p (R w)=R (transition p w) := by
  rw [transition,sigma_isometry R hR,fold_isometry R hR,transition]

/-- The profile of a point of a radial segment. In the unfolded balls the
collar coordinate of the matching theorems is the radius, so the profile of
`r • n` gives the coordinates in which the placements are complex square
roots. -/
theorem profile_smul {r : ℝ} (hr : 0 ≤ r) (v : V) :
    profile p (r • v)=(r : ℂ)*profile p v := by
  have pe : perp p (r • v)=r • perp p v := by
    simp only [perp,real_inner_smul_right]
    module
  apply Complex.ext
  · simp [profile,real_inner_smul_right]
  · simp [profile,pe,norm_smul,abs_of_nonneg hr]

/-! The placements. -/

/-- The placement of the unfolded middle ball. -/
def packMid (p : V) : V → V := invFunOn (unfoldMid p) (mid p)

/-- The placement of the unfolded near end ball. -/
def packEnd0 (p : V) : V → V := invFunOn (unfoldEnd0 p) (end0 p)

/-- The placement of the unfolded far end ball. -/
def packEnd1 (p : V) : V → V := invFunOn (unfoldEnd1 p) (end1 p)

theorem packMid_invOn (hp : ‖p‖=1) : InvOn (packMid p) (unfoldMid p) (mid p) (closedBall 0 1) :=
  (unfoldMid_bijOn hp).invOn_invFunOn

theorem packEnd0_invOn (hp : ‖p‖=1) :
    InvOn (packEnd0 p) (unfoldEnd0 p) (end0 p) (closedBall 0 1) :=
  (unfoldEnd0_bijOn hp).invOn_invFunOn

theorem packEnd1_invOn (hp : ‖p‖=1) :
    InvOn (packEnd1 p) (unfoldEnd1 p) (end1 p) (closedBall 0 1) :=
  (unfoldEnd1_bijOn hp).invOn_invFunOn

/-- The middle ball is placed bijectively onto the middle piece. -/
theorem packMid_bijOn (hp : ‖p‖=1) : BijOn (packMid p) (closedBall 0 1) (mid p) :=
  (unfoldMid_bijOn hp).symm (packMid_invOn hp).symm

theorem packEnd0_bijOn (hp : ‖p‖=1) : BijOn (packEnd0 p) (closedBall 0 1) (end0 p) :=
  (unfoldEnd0_bijOn hp).symm (packEnd0_invOn hp).symm

theorem packEnd1_bijOn (hp : ‖p‖=1) : BijOn (packEnd1 p) (closedBall 0 1) (end1 p) :=
  (unfoldEnd1_bijOn hp).symm (packEnd1_invOn hp).symm

/-- The three placed balls cover the unit ball. -/
theorem pack_cover (hp : ‖p‖=1) :
    packEnd0 p '' closedBall 0 1 ∪ packMid p '' closedBall 0 1 ∪ packEnd1 p '' closedBall 0 1=
      closedBall (0:V) 1 := by
  rw [(packEnd0_bijOn hp).image_eq,(packMid_bijOn hp).image_eq,(packEnd1_bijOn hp).image_eq,
    pieces_cover]

theorem backHemisphere_subset : backHemisphere p ⊆ closedBall 0 1 := fun _ hw =>
  mem_closedBall_zero_iff.mpr hw.1.le

/-- The middle ball and the far end ball are glued along their back
hemispheres by the identity, and meet nowhere else. -/
theorem packMid_eq_packEnd1_iff (hp : ‖p‖=1) {w w' : V} (hw : w∈closedBall (0:V) 1)
    (hw' : w'∈closedBall (0:V) 1) :
    packMid p w=packEnd1 p w' ↔ w∈backHemisphere p ∧ w'=w := by
  constructor
  · intro e
    have m := (packMid_bijOn hp).mapsTo hw
    have m' := (packEnd1_bijOn hp).mapsTo hw'
    have face : packMid p w∈face1 p := by
      rw [←mid_inter_end1]
      exact ⟨m,e ▸ m'⟩
    have v₁ : unfoldMid p (packMid p w)=w := (packMid_invOn hp).2 hw
    have v₂ : unfoldEnd1 p (packMid p w)=w' := by rw [e]; exact (packEnd1_invOn hp).2 hw'
    refine ⟨?_,?_⟩
    · rw [←unfoldMid_image_face1 hp]
      exact ⟨_,face,v₁⟩
    · rw [←v₂,←unfoldMid_eq_unfoldEnd1 face,v₁]
  · rintro ⟨hb,rfl⟩
    rw [←unfoldMid_image_face1 hp] at hb
    obtain ⟨v,face,rfl⟩ := hb
    have m : v∈mid p := (mid_inter_end1 (p:=p) ▸ face : v∈mid p ∩ end1 p).1
    have m' : v∈end1 p := (mid_inter_end1 (p:=p) ▸ face : v∈mid p ∩ end1 p).2
    rw [(packMid_invOn hp).1 m,unfoldMid_eq_unfoldEnd1 face,(packEnd1_invOn hp).1 m']

/-- The near end ball and the middle ball are glued along the back
hemisphere of the end by the transition, and meet nowhere else. -/
theorem packMid_eq_packEnd0_iff (hp : ‖p‖=1) {w w' : V} (hw : w∈closedBall (0:V) 1)
    (hw' : w'∈closedBall (0:V) 1) :
    packMid p w=packEnd0 p w' ↔ w'∈backHemisphere p ∧ w=transition p w' := by
  constructor
  · intro e
    have m := (packMid_bijOn hp).mapsTo hw
    have m' := (packEnd0_bijOn hp).mapsTo hw'
    have face : packMid p w∈face0 p := by
      rw [←mid_inter_end0 hp]
      exact ⟨m,e ▸ m'⟩
    have v₁ : unfoldMid p (packMid p w)=w := (packMid_invOn hp).2 hw
    have v₂ : unfoldEnd0 p (packMid p w)=w' := by rw [e]; exact (packEnd0_invOn hp).2 hw'
    refine ⟨?_,?_⟩
    · rw [←unfoldEnd0_image_face0 hp]
      exact ⟨_,face,v₂⟩
    · rw [←v₁,unfoldMid_eq_unfoldEnd0 face,v₂,transition]
  · rintro ⟨hb,rfl⟩
    rw [←unfoldEnd0_image_face0 hp] at hb
    obtain ⟨v,face,rfl⟩ := hb
    have both : v∈mid p ∩ end0 p := by rw [mid_inter_end0 hp]; exact face
    rw [transition,←unfoldMid_eq_unfoldEnd0 face,(packMid_invOn hp).1 both.1,
      (packEnd0_invOn hp).1 both.2]

/-- The two end balls are placed disjointly. -/
theorem packEnd0_ne_packEnd1 (hp : ‖p‖=1) {w w' : V} (hw : w∈closedBall (0:V) 1)
    (hw' : w'∈closedBall (0:V) 1) : packEnd0 p w ≠ packEnd1 p w' := by
  intro e
  exact disjoint_left.mp (end0_disjoint_end1 hp) ((packEnd0_bijOn hp).mapsTo hw)
    (e ▸ (packEnd1_bijOn hp).mapsTo hw')

/-- The two attaching disks of the middle ball. -/
theorem attaching_disks_disjoint (hp : ‖p‖=1) :
    Disjoint (transition p '' backHemisphere p) (backHemisphere p) :=
  (transition_disjoint hp).symm

/-! Continuity of the placements. -/

theorem continuousOn_sigma_fold (hp : ‖p‖=1) : ContinuousOn (sigma p ∘ fold p) (halfBall p) :=
  fun _ hv => (contDiffAt_sigma_fold hp hv).continuousAt.continuousWithinAt

theorem isClosed_halfBall : IsClosed (halfBall p) := by
  have ci : Continuous fun v : V => ⟪p,v⟫_ℝ := continuous_const.inner continuous_id
  have e : halfBall p={v | ‖v‖ ≤ 1} ∩ {v | 0 ≤ ⟪p,v⟫_ℝ} := rfl
  rw [e]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const ci)

theorem isClosed_end0 : IsClosed (end0 p) := by
  have ci : Continuous fun v : V => ⟪p,v⟫_ℝ := continuous_const.inner continuous_id
  have e : end0 p={v | ‖v‖ ≤ 1} ∩ {v | ⟪p,v⟫_ℝ ≤ 0} := rfl
  rw [e]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le ci continuous_const)

section Compact
variable [FiniteDimensional ℝ V]

theorem isCompact_halfBall : IsCompact (halfBall p) :=
  (isCompact_closedBall (0:V) 1).of_isClosed_subset isClosed_halfBall
    fun _ hv => mem_closedBall_zero_iff.mpr hv.1

theorem isCompact_end0 : IsCompact (end0 p) :=
  (isCompact_closedBall (0:V) 1).of_isClosed_subset isClosed_end0
    fun _ hv => mem_closedBall_zero_iff.mpr hv.1

theorem isCompact_mid (hp : ‖p‖=1) : IsCompact (mid p) := by
  have inner : ContinuousOn (fun v => ⟪p,(sigma p ∘ fold p) v⟫_ℝ) (halfBall p) :=
    continuousOn_const.inner (continuousOn_sigma_fold hp)
  have closed := inner.preimage_isClosed_of_isClosed isClosed_halfBall isClosed_Ici (t:=Ici 0)
  exact isCompact_halfBall.of_isClosed_subset closed inter_subset_left

theorem isCompact_end1 (hp : ‖p‖=1) : IsCompact (end1 p) := by
  have inner : ContinuousOn (fun v => ⟪p,(sigma p ∘ fold p) v⟫_ℝ) (halfBall p) :=
    continuousOn_const.inner (continuousOn_sigma_fold hp)
  have closed := inner.preimage_isClosed_of_isClosed isClosed_halfBall isClosed_Iic (t:=Iic 0)
  exact isCompact_halfBall.of_isClosed_subset closed inter_subset_left

/-- The placement of the middle ball is continuous. -/
theorem continuousOn_packMid (hp : ‖p‖=1) : ContinuousOn (packMid p) (closedBall 0 1) :=
  continuousOn_invFunOn (isCompact_mid hp)
    (fun _ hv => (contDiffAt_unfoldMid hp hv).continuousAt.continuousWithinAt)
    (unfoldMid_bijOn hp)

/-- The placement of the near end ball is continuous. -/
theorem continuousOn_packEnd0 (hp : ‖p‖=1) : ContinuousOn (packEnd0 p) (closedBall 0 1) :=
  continuousOn_invFunOn isCompact_end0
    (fun _ hv => (contDiffAt_unfoldEnd0 hp hv).continuousAt.continuousWithinAt)
    (unfoldEnd0_bijOn hp)

/-- The placement of the far end ball is continuous. -/
theorem continuousOn_packEnd1 (hp : ‖p‖=1) : ContinuousOn (packEnd1 p) (closedBall 0 1) :=
  continuousOn_invFunOn (isCompact_end1 hp)
    (fun _ hv => (contDiffAt_unfoldEnd1 hp hv).continuousAt.continuousWithinAt)
    (unfoldEnd1_bijOn hp)

end Compact

/-! Symmetry of the placements. -/

theorem mem_end0_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) {v : V} : R v∈end0 p ↔ v∈end0 p := by
  have iu : ⟪p,R v⟫_ℝ=⟪p,v⟫_ℝ := by
    conv_lhs => rw [←hR]
    exact R.inner_map_map p v
  simp only [end0,mem_ofPred_eq,iu,R.norm_map]

theorem mem_halfBall_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) {v : V} :
    R v∈halfBall p ↔ v∈halfBall p := by
  have iu : ⟪p,R v⟫_ℝ=⟪p,v⟫_ℝ := by
    conv_lhs => rw [←hR]
    exact R.inner_map_map p v
  simp only [halfBall,mem_ofPred_eq,iu,R.norm_map]

theorem inner_sigma_fold_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (v : V) :
    ⟪p,sigma p (fold p (R v))⟫_ℝ=⟪p,sigma p (fold p v)⟫_ℝ := by
  rw [fold_isometry R hR,sigma_isometry R hR]
  have := R.inner_map_map p (sigma p (fold p v))
  rw [hR] at this
  exact this

theorem mem_mid_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) {v : V} : R v∈mid p ↔ v∈mid p := by
  simp only [mid,mem_ofPred_eq,mem_halfBall_isometry R hR,inner_sigma_fold_isometry R hR]

theorem mem_end1_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) {v : V} : R v∈end1 p ↔ v∈end1 p := by
  simp only [end1,mem_ofPred_eq,mem_halfBall_isometry R hR,inner_sigma_fold_isometry R hR]

/-- The placement of the middle ball commutes with the linear isometries
fixing the axis: a rotation of the face parameters of the unfolded ball is
the same rotation of the round ball. -/
theorem packMid_isometry (hp : ‖p‖=1) (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) {w : V}
    (hw : w∈closedBall (0:V) 1) : packMid p (R w)=R (packMid p w) := by
  have hRw : R w∈closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,R.norm_map]
    exact mem_closedBall_zero_iff.mp hw
  have m := (packMid_bijOn hp).mapsTo hw
  apply (unfoldMid_bijOn hp).injOn ((packMid_bijOn hp).mapsTo hRw)
    ((mem_mid_isometry R hR).mpr m)
  rw [(packMid_invOn hp).2 hRw,unfoldMid_isometry R hR,(packMid_invOn hp).2 hw]

theorem packEnd0_isometry (hp : ‖p‖=1) (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) {w : V}
    (hw : w∈closedBall (0:V) 1) : packEnd0 p (R w)=R (packEnd0 p w) := by
  have hRw : R w∈closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,R.norm_map]
    exact mem_closedBall_zero_iff.mp hw
  have m := (packEnd0_bijOn hp).mapsTo hw
  apply (unfoldEnd0_bijOn hp).injOn ((packEnd0_bijOn hp).mapsTo hRw)
    ((mem_end0_isometry R hR).mpr m)
  rw [(packEnd0_invOn hp).2 hRw,unfoldEnd0_isometry R hR,(packEnd0_invOn hp).2 hw]

theorem packEnd1_isometry (hp : ‖p‖=1) (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) {w : V}
    (hw : w∈closedBall (0:V) 1) : packEnd1 p (R w)=R (packEnd1 p w) := by
  have hRw : R w∈closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,R.norm_map]
    exact mem_closedBall_zero_iff.mp hw
  have m := (packEnd1_bijOn hp).mapsTo hw
  apply (unfoldEnd1_bijOn hp).injOn ((packEnd1_bijOn hp).mapsTo hRw)
    ((mem_end1_isometry R hR).mpr m)
  rw [(packEnd1_invOn hp).2 hRw,unfoldEnd1_isometry R hR,(packEnd1_invOn hp).2 hw]

end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext,``Classical.choice,``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.fold_bijOn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.fold_regularAt,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.cayley_square,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.pieces_cover,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.unfoldMid_bijOn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.unfoldEnd0_bijOn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.unfoldEnd1_bijOn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.unfoldMid_regularAt,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.unfoldEnd0_regularAt,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.unfoldEnd1_regularAt,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.contDiffAt_unfoldMid,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.transition_image,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.transition_regularAt,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.transition_injOn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.pack_cover,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packMid_eq_packEnd1_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packMid_eq_packEnd0_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packEnd0_ne_packEnd1,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.attaching_disks_disjoint,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.continuousOn_packMid,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.continuousOn_packEnd0,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.continuousOn_packEnd1,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packMid_isometry,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packEnd0_isometry,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packEnd1_isometry,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.profile_smul] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
