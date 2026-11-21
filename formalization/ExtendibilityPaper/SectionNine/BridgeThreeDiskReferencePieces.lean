import ExtendibilityPaper.SectionNine.BridgeThreeDiskReferenceRegular

/-! The round ball as three balls attached along two disks.

The closed unit ball is cut by two hypersurfaces which meet the unit sphere
orthogonally: the flat disk `⟪p, v⟫ = 0`, and the preimage under the fold
of a spherical cap orthogonal to the sphere. The pieces are the half ball
`end0` away from `p`, the middle piece `mid` and the far piece `end1`. Each
piece has corners of angle `π / 2` along its rims.

Each piece is mapped bijectively onto the closed unit ball by a
composition of folds, of the reflection in the flat disk and of the
inversion `sigma` exchanging the two sides of the cap:

  `unfoldEnd0 = fold ∘ mirror`,
  `unfoldMid  = fold ∘ sigma ∘ fold`,
  `unfoldEnd1 = fold ∘ mirror ∘ sigma ∘ fold`.

These maps are smooth near their pieces and have injective differentials
off the rims, where they open the corners by complex squares. The two
cutting disks become the closed hemisphere away from `p` in the unfolded
end balls. In the unfolded middle ball they become that hemisphere and
the cap `8/17 ≤ ⟪p, w⟫`. All maps commute with the linear isometries
fixing `p`. -/
noncomputable section
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : V}

/-! The inversion. -/

/-- The inversion in the sphere of center `2 p` orthogonal to the unit
sphere. -/
def sigma (p : V) : V → V := invo 3 ((2:ℝ) • p)

theorem norm_sub_two_sq (hp : ‖p‖=1) (v : V) :
    ‖v-(2:ℝ) • p‖^2=‖v‖^2-4*⟪p,v⟫_ℝ+4 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hp,real_inner_comm p v]
  norm_num
  ring

theorem one_le_sub_two (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) : 1 ≤ ‖v‖^2-4*⟪p,v⟫_ℝ+4 := by
  have sq := inner_sq_le hp v
  have n1 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have u1 : ⟪p,v⟫_ℝ ≤ 1 := by nlinarith
  nlinarith

theorem ne_two (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) : v ≠ (2:ℝ) • p := by
  intro h
  have := one_le_sub_two hp hv
  rw [←norm_sub_two_sq hp,h,sub_self,norm_zero] at this
  norm_num at this

theorem inner_sigma (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) :
    ⟪p,sigma p v⟫_ℝ=(2*‖v‖^2-5*⟪p,v⟫_ℝ+2)/(‖v‖^2-4*⟪p,v⟫_ℝ+4) := by
  have pos := one_le_sub_two hp hv
  rw [sigma,invo,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hp,norm_sub_two_sq hp]
  field_simp
  ring

theorem norm_sigma_sq (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) :
    ‖sigma p v‖^2=1-3*(1-‖v‖^2)/(‖v‖^2-4*⟪p,v⟫_ℝ+4) := by
  have pos := one_le_sub_two hp hv
  have e : sigma p v=(2:ℝ) • p+(3/‖v-(2:ℝ) • p‖^2) • (v-(2:ℝ) • p) := rfl
  rw [e,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_pow,mul_pow,hp,
    norm_sub_two_sq hp,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  field_simp
  ring

theorem norm_sigma_le (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) : ‖sigma p v‖ ≤ 1 := by
  have pos := one_le_sub_two hp hv
  have sq := norm_sigma_sq hp hv
  have : 0 ≤ 3*(1-‖v‖^2)/(‖v‖^2-4*⟪p,v⟫_ℝ+4) :=
    div_nonneg (by nlinarith [norm_nonneg v]) (by linarith)
  have : ‖sigma p v‖^2 ≤ 1^2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp this

theorem norm_sigma_eq_one (hp : ‖p‖=1) {v : V} (hv : ‖v‖=1) : ‖sigma p v‖=1 := by
  have sq := norm_sigma_sq hp hv.le
  rw [hv] at sq
  have : ‖sigma p v‖^2=1^2 := by rw [sq]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp this

theorem sigma_sigma (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) : sigma p (sigma p v)=v :=
  invo_invo (by norm_num) (ne_two hp hv)

theorem contDiffAt_sigma (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) : ContDiffAt ℝ ∞ (sigma p) v :=
  contDiffAt_invo 3 (ne_two hp hv)

theorem sigma_regularAt (hp : ‖p‖=1) {v : V} (hv : ‖v‖ ≤ 1) : RegularAt (sigma p) v :=
  invo_regularAt (by norm_num) (ne_two hp hv)

theorem sigma_bijOn (hp : ‖p‖=1) : BijOn (sigma p) (closedBall 0 1) (closedBall 0 1) := by
  have maps : MapsTo (sigma p) (closedBall 0 1) (closedBall 0 1) := fun v hv =>
    mem_closedBall_zero_iff.mpr (norm_sigma_le hp (mem_closedBall_zero_iff.mp hv))
  have inv : LeftInvOn (sigma p) (sigma p) (closedBall 0 1) := fun v hv =>
    sigma_sigma hp (mem_closedBall_zero_iff.mp hv)
  exact InvOn.bijOn ⟨inv,inv⟩ maps maps

theorem sigma_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (v : V) : sigma p (R v)=R (sigma p v) := by
  have e : R v-(2:ℝ) • p=R (v-(2:ℝ) • p) := by rw [map_sub,map_smul,hR]
  simp only [sigma,invo,e,R.norm_map,map_add,map_smul,hR]

theorem mirror_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (v : V) : mirror p (R v)=R (mirror p v) := by
  have iu : ⟪p,R v⟫_ℝ=⟪p,v⟫_ℝ := by
    conv_lhs => rw [←hR]
    exact R.inner_map_map p v
  simp only [mirror,iu,map_sub,map_smul,hR]

/-- The side of a point of the unit sphere after the inversion. -/
theorem inner_sigma_sphere (hp : ‖p‖=1) {w : V} (hw : ‖w‖=1) :
    ⟪p,sigma p w⟫_ℝ=(4-5*⟪p,w⟫_ℝ)/(5-4*⟪p,w⟫_ℝ) := by
  rw [inner_sigma hp hw.le,hw]
  congr 1 <;> ring

/-! The pieces. -/

/-- The half ball away from `p`. -/
def end0 (p : V) : Set V := {v | ‖v‖ ≤ 1 ∧ ⟪p,v⟫_ℝ ≤ 0}

/-- The middle piece. -/
def mid (p : V) : Set V := {v | v∈halfBall p ∧ 0 ≤ ⟪p,sigma p (fold p v)⟫_ℝ}

/-- The far piece. -/
def end1 (p : V) : Set V := {v | v∈halfBall p ∧ ⟪p,sigma p (fold p v)⟫_ℝ ≤ 0}

/-- The flat cutting disk, between `end0` and `mid`. -/
def face0 (p : V) : Set V := {v | ‖v‖ ≤ 1 ∧ ⟪p,v⟫_ℝ=0}

/-- The second cutting disk, between `mid` and `end1`. -/
def face1 (p : V) : Set V := {v | v∈halfBall p ∧ ⟪p,sigma p (fold p v)⟫_ℝ=0}

/-- The rim of the second cutting disk. -/
def rim1 (p : V) : Set V := {v | v∈halfBall p ∧ sigma p (fold p v)∈rim p}

/-- The closed hemisphere of the unit sphere away from `p`. -/
def backHemisphere (p : V) : Set V := {w | ‖w‖=1 ∧ ⟪p,w⟫_ℝ ≤ 0}

/-- The unfolding of the half ball away from `p`. -/
def unfoldEnd0 (p : V) (v : V) : V := fold p (mirror p v)

/-- The unfolding of the middle piece. -/
def unfoldMid (p : V) (v : V) : V := fold p (sigma p (fold p v))

/-- The unfolding of the far piece. -/
def unfoldEnd1 (p : V) (v : V) : V := fold p (mirror p (sigma p (fold p v)))

theorem mem_ball_of_halfBall {v : V} (hv : v∈halfBall p) : ‖v‖ ≤ 1 := hv.1

theorem norm_sigma_fold_le (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    ‖sigma p (fold p v)‖ ≤ 1 := norm_sigma_le hp (norm_fold_le hp hv)

/-- The three pieces cover the ball. -/
theorem pieces_cover : end0 p ∪ mid p ∪ end1 p=closedBall 0 1 := by
  ext v
  simp only [end0,mid,end1,halfBall,mem_union,mem_ofPred_eq,mem_closedBall_zero_iff]
  constructor
  · rintro ((h | h) | h)
    · exact h.1
    · exact h.1.1
    · exact h.1.1
  · intro h
    rcases le_total ⟪p,v⟫_ℝ 0 with u | u
    · exact Or.inl (Or.inl ⟨h,u⟩)
    · rcases le_total 0 ⟪p,sigma p (fold p v)⟫_ℝ with s | s
      · exact Or.inl (Or.inr ⟨⟨h,u⟩,s⟩)
      · exact Or.inr ⟨⟨h,u⟩,s⟩

theorem mid_inter_end1 : mid p ∩ end1 p=face1 p := by
  ext v
  simp only [mid,end1,face1,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h,a⟩,_,b⟩
    exact ⟨h,le_antisymm b a⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨h,e.ge⟩,h,e.le⟩

/-- On the flat disk the inverted fold is strictly on the side of `p`. -/
theorem inner_sigma_fold_face0 (hp : ‖p‖=1) {v : V} (hv : v∈face0 p) :
    4/5 ≤ ⟪p,sigma p (fold p v)⟫_ℝ := by
  have half : v∈halfBall p := ⟨hv.1,hv.2.ge⟩
  have n1 := (norm_fold_eq_one_iff hp half).mpr (Or.inl hv.2)
  have neg := inner_fold_nonpos hp half hv.2
  rw [inner_sigma_sphere hp n1,le_div_iff₀ (by linarith)]
  linarith

theorem face0_subset_mid (hp : ‖p‖=1) : face0 p ⊆ mid p := fun v hv =>
  ⟨⟨hv.1,hv.2.ge⟩,by linarith [inner_sigma_fold_face0 hp hv]⟩

theorem mid_inter_end0 (hp : ‖p‖=1) : mid p ∩ end0 p=face0 p := by
  apply Subset.antisymm
  · rintro v ⟨⟨h,_⟩,_,u⟩
    exact ⟨h.1,le_antisymm u h.2⟩
  · intro v hv
    exact ⟨face0_subset_mid hp hv,hv.1,hv.2.le⟩

theorem end0_disjoint_end1 (hp : ‖p‖=1) : Disjoint (end0 p) (end1 p) := by
  rw [disjoint_left]
  rintro v ⟨n,u⟩ ⟨h,s⟩
  have := inner_sigma_fold_face0 hp (v:=v) ⟨n,le_antisymm u h.2⟩
  linarith

/-! Bijectivity of the unfoldings. -/

theorem mirror_bijOn (hp : ‖p‖=1) : BijOn (mirror p) (end0 p) (halfBall p) := by
  have maps : MapsTo (mirror p) (end0 p) (halfBall p) := fun v hv =>
    ⟨by rw [norm_mirror hp]; exact hv.1,by rw [inner_mirror hp]; linarith [hv.2]⟩
  have maps' : MapsTo (mirror p) (halfBall p) (end0 p) := fun v hv =>
    ⟨by rw [norm_mirror hp]; exact hv.1,by rw [inner_mirror hp]; linarith [hv.2]⟩
  exact InvOn.bijOn ⟨fun v _ => mirror_mirror hp v,fun v _ => mirror_mirror hp v⟩ maps maps'

theorem sigma_fold_bijOn_mid (hp : ‖p‖=1) : BijOn (sigma p ∘ fold p) (mid p) (halfBall p) := by
  refine ⟨fun v hv => ⟨norm_sigma_fold_le hp hv.1,hv.2⟩,?_,?_⟩
  · exact ((sigma_bijOn hp).injOn.comp (fold_injOn hp) (fold_bijOn hp).mapsTo).mono
      fun v hv => hv.1
  · intro y hy
    obtain ⟨v,hv,e⟩ := fold_surjOn hp (mem_closedBall_zero_iff.mpr (norm_sigma_le hp hy.1))
    have back : sigma p (fold p v)=y := by rw [e,sigma_sigma hp hy.1]
    exact ⟨v,⟨hv,by rw [back]; exact hy.2⟩,back⟩

theorem sigma_fold_bijOn_end1 (hp : ‖p‖=1) : BijOn (sigma p ∘ fold p) (end1 p) (end0 p) := by
  refine ⟨fun v hv => ⟨norm_sigma_fold_le hp hv.1,hv.2⟩,?_,?_⟩
  · exact ((sigma_bijOn hp).injOn.comp (fold_injOn hp) (fold_bijOn hp).mapsTo).mono
      fun v hv => hv.1
  · intro y hy
    obtain ⟨v,hv,e⟩ := fold_surjOn hp (mem_closedBall_zero_iff.mpr (norm_sigma_le hp hy.1))
    have back : sigma p (fold p v)=y := by rw [e,sigma_sigma hp hy.1]
    exact ⟨v,⟨hv,by rw [back]; exact hy.2⟩,back⟩

/-- The half ball away from `p` unfolds onto the unit ball. -/
theorem unfoldEnd0_bijOn (hp : ‖p‖=1) : BijOn (unfoldEnd0 p) (end0 p) (closedBall 0 1) :=
  (fold_bijOn hp).comp (mirror_bijOn hp)

/-- The middle piece unfolds onto the unit ball. -/
theorem unfoldMid_bijOn (hp : ‖p‖=1) : BijOn (unfoldMid p) (mid p) (closedBall 0 1) :=
  (fold_bijOn hp).comp (sigma_fold_bijOn_mid hp)

/-- The far piece unfolds onto the unit ball. -/
theorem unfoldEnd1_bijOn (hp : ‖p‖=1) : BijOn (unfoldEnd1 p) (end1 p) (closedBall 0 1) :=
  (fold_bijOn hp).comp ((mirror_bijOn hp).comp (sigma_fold_bijOn_end1 hp))

/-! Smoothness and regularity. -/

theorem contDiffAt_unfoldEnd0 (hp : ‖p‖=1) {v : V} (hv : v∈end0 p) :
    ContDiffAt ℝ ∞ (unfoldEnd0 p) v :=
  ContDiffAt.comp v (contDiffAt_fold_of_mem hp ((mirror_bijOn hp).mapsTo hv))
    contDiff_mirror.contDiffAt

theorem contDiffAt_sigma_fold (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) :
    ContDiffAt ℝ ∞ (sigma p ∘ fold p) v :=
  ContDiffAt.comp v (contDiffAt_sigma hp (norm_fold_le hp hv)) (contDiffAt_fold_of_mem hp hv)

theorem contDiffAt_unfoldMid (hp : ‖p‖=1) {v : V} (hv : v∈mid p) :
    ContDiffAt ℝ ∞ (unfoldMid p) v :=
  ContDiffAt.comp v (contDiffAt_fold_of_mem hp ((sigma_fold_bijOn_mid hp).mapsTo hv))
    (contDiffAt_sigma_fold hp hv.1)

theorem contDiffAt_unfoldEnd1 (hp : ‖p‖=1) {v : V} (hv : v∈end1 p) :
    ContDiffAt ℝ ∞ (unfoldEnd1 p) v :=
  ContDiffAt.comp v
    (contDiffAt_fold_of_mem hp ((mirror_bijOn hp).mapsTo ((sigma_fold_bijOn_end1 hp).mapsTo hv)))
    (ContDiffAt.comp v contDiff_mirror.contDiffAt (contDiffAt_sigma_fold hp hv.1))

theorem mirror_mem_rim_iff (hp : ‖p‖=1) {v : V} : mirror p v∈rim p ↔ v∈rim p := by
  simp only [rim,mem_ofPred_eq,norm_mirror hp,inner_mirror hp,neg_eq_zero]

theorem sigma_fold_regularAt (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) (hr : v∉rim p) :
    RegularAt (sigma p ∘ fold p) v :=
  RegularAt.comp (sigma_regularAt hp (norm_fold_le hp hv)) (fold_regularAt hp hv hr)

/-- The unfolding of the half ball away from `p` is regular off its rim. -/
theorem unfoldEnd0_regularAt (hp : ‖p‖=1) {v : V} (hv : v∈end0 p) (hr : v∉rim p) :
    RegularAt (unfoldEnd0 p) v :=
  RegularAt.comp (g:=fold p) (f:=mirror p)
    (fold_regularAt hp ((mirror_bijOn hp).mapsTo hv) (fun h => hr ((mirror_mem_rim_iff hp).mp h)))
    (mirror_regularAt hp v)

/-- The unfolding of the middle piece is regular off its two rims. -/
theorem unfoldMid_regularAt (hp : ‖p‖=1) {v : V} (hv : v∈mid p) (hr₀ : v∉rim p)
    (hr₁ : v∉rim1 p) : RegularAt (unfoldMid p) v :=
  RegularAt.comp (g:=fold p) (f:=sigma p ∘ fold p)
    (fold_regularAt hp ((sigma_fold_bijOn_mid hp).mapsTo hv) (fun h => hr₁ ⟨hv.1,h⟩))
    (sigma_fold_regularAt hp hv.1 hr₀)

theorem rim_disjoint_end1 (hp : ‖p‖=1) {v : V} (hv : v∈end1 p) : v∉rim p := by
  intro hr
  have := inner_sigma_fold_face0 hp (v:=v) ⟨hr.1.le,hr.2⟩
  linarith [hv.2]

/-- The unfolding of the far piece is regular off its rim. -/
theorem unfoldEnd1_regularAt (hp : ‖p‖=1) {v : V} (hv : v∈end1 p) (hr : v∉rim1 p) :
    RegularAt (unfoldEnd1 p) v := by
  have h₁ := sigma_fold_regularAt hp hv.1 (rim_disjoint_end1 hp hv)
  have h₂ : RegularAt (mirror p ∘ sigma p ∘ fold p) v :=
    RegularAt.comp (g:=mirror p) (f:=sigma p ∘ fold p) (mirror_regularAt hp _) h₁
  exact RegularAt.comp (g:=fold p) (f:=mirror p ∘ sigma p ∘ fold p)
    (fold_regularAt hp ((mirror_bijOn hp).mapsTo ((sigma_fold_bijOn_end1 hp).mapsTo hv))
      (fun h => hr ⟨hv.1,(mirror_mem_rim_iff hp).mp h⟩)) h₂

/-! The gluing. -/

/-- Along the second cutting disk the unfoldings of the two sides agree. -/
theorem unfoldMid_eq_unfoldEnd1 {v : V} (hv : v∈face1 p) : unfoldMid p v=unfoldEnd1 p v := by
  rw [unfoldMid,unfoldEnd1,mirror_of_inner_eq_zero hv.2]

/-- Along the flat disk the unfolding of the middle piece is the unfolding
of the end followed by the transition `fold ∘ sigma`. -/
theorem unfoldMid_eq_unfoldEnd0 {v : V} (hv : v∈face0 p) :
    unfoldMid p v=fold p (sigma p (unfoldEnd0 p v)) := by
  rw [unfoldMid,unfoldEnd0,mirror_of_inner_eq_zero hv.2]

/-- The flat disk unfolds onto the back hemisphere of its end ball. -/
theorem unfoldEnd0_image_face0 (hp : ‖p‖=1) : unfoldEnd0 p '' face0 p=backHemisphere p := by
  change _={w | ‖w‖=1 ∧ ⟪p,w⟫_ℝ ≤ 0}
  rw [←fold_image_face hp]
  refine image_congr fun v hv => ?_
  rw [unfoldEnd0,mirror_of_inner_eq_zero hv.2]

theorem sigma_fold_image_face1 (hp : ‖p‖=1) : (sigma p ∘ fold p) '' face1 p=face0 p := by
  apply Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨norm_sigma_fold_le hp hv.1,hv.2⟩
  · intro y hy
    obtain ⟨v,hv,e⟩ := (sigma_fold_bijOn_mid hp).surjOn (⟨hy.1,hy.2.ge⟩ : y∈halfBall p)
    refine ⟨v,⟨hv.1,?_⟩,e⟩
    change ⟪p,(sigma p ∘ fold p) v⟫_ℝ=0
    rw [e]
    exact hy.2

/-- The second cutting disk unfolds onto the back hemisphere of the middle
ball. -/
theorem unfoldMid_image_face1 (hp : ‖p‖=1) : unfoldMid p '' face1 p=backHemisphere p := by
  have : unfoldMid p '' face1 p=fold p '' ((sigma p ∘ fold p) '' face1 p) := by
    rw [image_image]
    rfl
  rw [this,sigma_fold_image_face1 hp]
  exact fold_image_face hp

/-- The second cutting disk unfolds onto the back hemisphere of its end
ball. -/
theorem unfoldEnd1_image_face1 (hp : ‖p‖=1) : unfoldEnd1 p '' face1 p=backHemisphere p := by
  rw [←unfoldMid_image_face1 hp]
  exact image_congr fun v hv => (unfoldMid_eq_unfoldEnd1 hv).symm

/-- The flat disk unfolds in the middle ball onto the transition image of
the back hemisphere. -/
theorem unfoldMid_image_face0 (hp : ‖p‖=1) :
    unfoldMid p '' face0 p=(fold p ∘ sigma p) '' backHemisphere p := by
  rw [←unfoldEnd0_image_face0 hp,image_image]
  exact image_congr fun v hv => unfoldMid_eq_unfoldEnd0 hv

/-- The transition image of the back hemisphere is the cap `8/17 ≤ ⟪p, w⟫`,
which is disjoint from the back hemisphere. -/
theorem transition_image (hp : ‖p‖=1) :
    (fold p ∘ sigma p) '' backHemisphere p={w | ‖w‖=1 ∧ 8/17 ≤ ⟪p,w⟫_ℝ} := by
  have height {y : V} (n : ‖y‖=1) (u : 0 ≤ ⟪p,y⟫_ℝ) :
      ⟪p,fold p y⟫_ℝ=⟪p,y⟫_ℝ^2/(2-⟪p,y⟫_ℝ^2) := by
    have hy : y∈halfBall p := ⟨n.le,u⟩
    have pos : 0 < foldDen p y := lt_of_lt_of_le one_pos (one_le_foldDen hp hy)
    have sq := inner_sq_le hp y
    rw [n,one_pow] at sq
    have D : foldDen p y=4*(2-⟪p,y⟫_ℝ^2) := by
      unfold foldDen den
      rw [n]
      ring
    rw [inner_fold hp pos.ne',D,n]
    have : (2:ℝ)-⟪p,y⟫_ℝ^2 ≠ 0 := by linarith
    field_simp
    ring
  apply Subset.antisymm
  · rintro _ ⟨w,⟨n,u⟩,rfl⟩
    have ns := norm_sigma_eq_one hp n
    have us : 4/5 ≤ ⟪p,sigma p w⟫_ℝ := by
      rw [inner_sigma_sphere hp n,le_div_iff₀ (by linarith)]
      linarith
    have sq := inner_sq_le hp (sigma p w)
    rw [ns,one_pow] at sq
    have hy : sigma p w∈halfBall p := ⟨ns.le,by linarith⟩
    refine ⟨(norm_fold_eq_one_iff hp hy).mpr (Or.inr ns),?_⟩
    change 8/17 ≤ ⟪p,fold p (sigma p w)⟫_ℝ
    rw [height ns (by linarith),le_div_iff₀ (by linarith)]
    nlinarith
  · rintro w ⟨n,u⟩
    have mem : w∈{w : V | ‖w‖=1 ∧ 0 ≤ ⟪p,w⟫_ℝ} := ⟨n,by linarith⟩
    rw [←fold_image_sphere hp] at mem
    obtain ⟨y,⟨ny,uy⟩,rfl⟩ := mem
    have sq := inner_sq_le hp y
    rw [ny,one_pow] at sq
    rw [height ny uy,le_div_iff₀ (by linarith)] at u
    have uy' : 4/5 ≤ ⟪p,y⟫_ℝ := by nlinarith
    have u1 : ⟪p,y⟫_ℝ ≤ 1 := by nlinarith
    have ns := norm_sigma_eq_one hp ny
    refine ⟨sigma p y,⟨ns,?_⟩,?_⟩
    · rw [inner_sigma_sphere hp ny,div_le_iff₀ (by linarith)]
      linarith
    · change fold p (sigma p (sigma p y))=fold p y
      rw [sigma_sigma hp ny.le]

theorem transition_disjoint (hp : ‖p‖=1) :
    Disjoint (backHemisphere p) ((fold p ∘ sigma p) '' backHemisphere p) := by
  rw [transition_image hp,disjoint_left]
  rintro w ⟨_,neg⟩ ⟨_,pos⟩
  linarith

/-! Symmetry. -/

theorem unfoldEnd0_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (v : V) :
    unfoldEnd0 p (R v)=R (unfoldEnd0 p v) := by
  rw [unfoldEnd0,mirror_isometry R hR,fold_isometry R hR,unfoldEnd0]

theorem unfoldMid_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (v : V) :
    unfoldMid p (R v)=R (unfoldMid p v) := by
  rw [unfoldMid,fold_isometry R hR,sigma_isometry R hR,fold_isometry R hR,unfoldMid]

theorem unfoldEnd1_isometry (R : V ≃ₗᵢ[ℝ] V) (hR : R p=p) (v : V) :
    unfoldEnd1 p (R v)=R (unfoldEnd1 p v) := by
  rw [unfoldEnd1,fold_isometry R hR,sigma_isometry R hR,mirror_isometry R hR,fold_isometry R hR,
    unfoldEnd1]

end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
