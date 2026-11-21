import ExtendibilityPaper.SectionNine.BridgeThreeDiskReferenceFold

/-! Regularity of the fold off the rim.

For `v ≠ 0` the fold is the composition of `v ↦ v + mirror v / ‖v‖ ^ 2`, of
an inversion, and of a reflection followed by a translation. The first map
has injective differential except on the rim, where the plane through the
axis is annihilated. The inversion is an involution. At the origin the
differential of the fold is four times the identity. -/
noncomputable section
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The map has an injective differential at the point. -/
def RegularAt (f : V → V) (v : V) : Prop :=
  ∃ f' : V →L[ℝ] V, HasFDerivAt f f' v ∧ Injective f'

theorem RegularAt.comp {g f : V → V} {v : V} (hg : RegularAt g (f v)) (hf : RegularAt f v) :
    RegularAt (g ∘ f) v := by
  obtain ⟨g',hg',ig⟩ := hg
  obtain ⟨f',hf',jf⟩ := hf
  exact ⟨g'.comp f',hg'.comp v hf',ig.comp jf⟩

theorem RegularAt.congr {f g : V → V} {v : V} (hf : RegularAt f v) (e : g =ᶠ[𝓝 v] f) :
    RegularAt g v := by
  obtain ⟨f',hf',i⟩ := hf
  exact ⟨f',hf'.congr_of_eventuallyEq e,i⟩

theorem RegularAt.injective_fderiv {f : V → V} {v : V} (h : RegularAt f v) :
    Injective (fderiv ℝ f v) := by
  obtain ⟨f',hf',i⟩ := h
  rw [hf'.fderiv]
  exact i

theorem RegularAt.differentiableAt {f : V → V} {v : V} (h : RegularAt f v) :
    DifferentiableAt ℝ f v := by
  obtain ⟨f',hf',_⟩ := h
  exact hf'.differentiableAt

/-- A differentiable map with a differentiable local left inverse is
regular. -/
theorem regularAt_of_leftInverse {f g : V → V} {v : V} (hf : DifferentiableAt ℝ f v)
    (hg : DifferentiableAt ℝ g (f v)) (e : ∀ᶠ x in 𝓝 v, g (f x)=x) : RegularAt f v := by
  refine ⟨fderiv ℝ f v,hf.hasFDerivAt,?_⟩
  have comp := hg.hasFDerivAt.comp v hf.hasFDerivAt
  have idd : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ V) v :=
    (hasFDerivAt_id v).congr_of_eventuallyEq e
  have eq := comp.unique idd
  have val (a : V) : fderiv ℝ g (f v) (fderiv ℝ f v a)=a := by
    have := DFunLike.congr_fun eq a
    simpa using this
  intro a b h
  rw [←val a,h,val b]

variable {p : V}

/-! The reflection. -/

/-- The reflection as a continuous linear map. -/
def mirrorL (p : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V-(2:ℝ) • (innerSL ℝ p).smulRight p

theorem mirrorL_apply (p v : V) : mirrorL p v=mirror p v := by
  simp [mirrorL,mirror,smul_smul]

theorem inner_mirror (hp : ‖p‖=1) (v : V) : ⟪p,mirror p v⟫_ℝ=-⟪p,v⟫_ℝ := by
  simp only [mirror,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hp]
  ring

theorem mirror_mirror (hp : ‖p‖=1) (v : V) : mirror p (mirror p v)=v := by
  rw [mirror,inner_mirror hp,mirror]
  module

theorem mirror_self (hp : ‖p‖=1) : mirror p p=-p := by
  rw [mirror,real_inner_self_eq_norm_sq,hp]
  module

theorem norm_mirror (hp : ‖p‖=1) (v : V) : ‖mirror p v‖=‖v‖ := by
  have : ‖mirror p v‖^2=‖v‖^2 := by
    rw [mirror,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,hp,Real.norm_eq_abs,
      sq_abs,real_inner_comm p v]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem mirror_add_smul (p x y : V) (a : ℝ) : mirror p (x+a • y)=mirror p x+a • mirror p y := by
  simp only [←mirrorL_apply,map_add,map_smul]

theorem mirror_of_inner_eq_zero {v : V} (h : ⟪p,v⟫_ℝ=0) : mirror p v=v := by
  simp [mirror,h]

theorem mirrorL_injective (hp : ‖p‖=1) : Injective (mirrorL p) := by
  intro a b h
  rw [←mirror_mirror hp a,←mirror_mirror hp b,←mirrorL_apply p a,←mirrorL_apply p b,h]

theorem mirror_regularAt (hp : ‖p‖=1) (v : V) : RegularAt (mirror p) v := by
  refine ⟨mirrorL p,?_,mirrorL_injective hp⟩
  have : mirror p=mirrorL p := funext fun x => (mirrorL_apply p x).symm
  rw [this]
  exact (mirrorL p).hasFDerivAt

theorem contDiff_mirror : ContDiff ℝ ∞ (mirror p) := by
  have : mirror p=mirrorL p := funext fun x => (mirrorL_apply p x).symm
  rw [this]
  exact (mirrorL p).contDiff

/-! Inversions. -/

/-- The inversion of power `c` centered at `a`. -/
def invo (c : ℝ) (a x : V) : V := a+(c/‖x-a‖^2) • (x-a)

theorem invo_sub (c : ℝ) (a x : V) : invo c a x-a=(c/‖x-a‖^2) • (x-a) := by
  simp [invo]

theorem norm_invo_sub_sq (c : ℝ) {a x : V} (hx : x ≠ a) : ‖invo c a x-a‖^2=c^2/‖x-a‖^2 := by
  have d : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [invo_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp

theorem invo_ne {c : ℝ} (hc : c ≠ 0) {a x : V} (hx : x ≠ a) : invo c a x ≠ a := by
  intro h
  have d : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have sq := norm_invo_sub_sq c hx
  rw [h,sub_self,norm_zero] at sq
  have : c^2/‖x-a‖^2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 d)
  exact this (by rw [←sq]; norm_num)

/-- An inversion is an involution. -/
theorem invo_invo {c : ℝ} (hc : c ≠ 0) {a x : V} (hx : x ≠ a) : invo c a (invo c a x)=x := by
  have d : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have e : invo c a (invo c a x)=a+(c/‖invo c a x-a‖^2) • (invo c a x-a) := rfl
  rw [e,norm_invo_sub_sq c hx,invo_sub,smul_smul]
  have : c/(c^2/‖x-a‖^2)*(c/‖x-a‖^2)=1 := by field_simp
  rw [this,one_smul]
  abel

theorem contDiffAt_invo (c : ℝ) {a x : V} (hx : x ≠ a) : ContDiffAt ℝ ∞ (invo c a) x := by
  have d : ‖x-a‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  have s : ContDiffAt ℝ ∞ (fun y : V => y-a) x := contDiffAt_id.sub contDiffAt_const
  exact contDiffAt_const.add ((contDiffAt_const.div (s.norm_sq ℝ) d).smul s)

theorem invo_regularAt {c : ℝ} (hc : c ≠ 0) {a x : V} (hx : x ≠ a) : RegularAt (invo c a) x :=
  regularAt_of_leftInverse ((contDiffAt_invo c hx).differentiableAt (by simp))
    ((contDiffAt_invo c (invo_ne hc hx)).differentiableAt (by simp))
    ((isOpen_ne.eventually_mem hx).mono fun _ hy => invo_invo hc hy)

/-! The first factor. -/

/-- The map `v ↦ v + mirror v / ‖v‖ ^ 2`, which is `q ↦ q - 1 / q` on
profiles. -/
def joukowski (p v : V) : V := v+(‖v‖^2)⁻¹ • mirror p v

theorem joukowski_regularAt (hp : ‖p‖=1) {v : V} (hv : v ≠ 0)
    (off : ‖v‖ ≠ 1 ∨ ⟪p,v⟫_ℝ ≠ 0) : RegularAt (joukowski p) v := by
  have n0 : ‖v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hi : HasFDerivAt (fun y : V => (‖y‖^2)⁻¹) (-((‖v‖^2)^2)⁻¹ • (2 • (innerSL ℝ) v)) v :=
    (hasDerivAt_inv n0).comp_hasFDerivAt v (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hd := ((hasFDerivAt_id v).add (hi.smul ((mirrorL p).hasFDerivAt (x:=v)))).congr_of_eventuallyEq
    (f₁:=joukowski p) (Eventually.of_forall fun y => by simp [joukowski,mirrorL_apply])
  refine ⟨_,hd,?_⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_id',id_eq,innerSL_apply_apply,mirrorL_apply] at hw
  have coef : (-((‖v‖^2)^2)⁻¹ • 2 • ⟪v,w⟫_ℝ)=-(2*⟪v,w⟫_ℝ/(‖v‖^2)^2) := by
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [coef] at hw
  -- The reflected equation.
  have E1 : mirror p w+((‖v‖^2)⁻¹ • w+(-(2*⟪v,w⟫_ℝ/(‖v‖^2)^2)) • v)=0 := by
    have := congrArg (mirror p) hw
    simp only [←mirrorL_apply,map_add,map_smul,map_zero] at this
    simpa only [mirrorL_apply,mirror_mirror hp] using this
  have nm : ‖(‖v‖^2)⁻¹ • w+(-(2*⟪v,w⟫_ℝ/(‖v‖^2)^2)) • v‖^2=‖w‖^2 := by
    rw [←norm_mirror hp w,eq_neg_of_add_eq_zero_left E1,norm_neg]
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,mul_pow,
    mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_comm v w] at nm
  have scale : ‖w‖^2*((‖v‖^2)^2-1)=0 := by
    have cleared := nm
    field_simp at cleared
    have : ‖v‖^2*(‖w‖^2*((‖v‖^2)^2-1))=0 := by linear_combination (-1:ℝ)*cleared
    exact (mul_eq_zero.mp this).resolve_left n0
  by_cases unit : ‖v‖=1
  · have u0 : ⟪p,v⟫_ℝ ≠ 0 := off.resolve_left (not_not.mpr unit)
    rw [unit] at hw
    have ip := congrArg (fun x : V => ⟪p,x⟫_ℝ) hw
    simp only [inner_add_right,real_inner_smul_right,inner_mirror hp,inner_zero_right] at ip
    have c0 : ⟪v,w⟫_ℝ=0 := by
      have : ⟪v,w⟫_ℝ*⟪p,v⟫_ℝ=0 := by
        simp only [one_pow,inv_one,div_one,one_mul] at ip
        linear_combination (1/2:ℝ)*ip
      exact (mul_eq_zero.mp this).resolve_right u0
    rw [c0] at hw
    have line : w=⟪p,w⟫_ℝ • p := by
      rw [mirror] at hw
      have h2 : (2:ℝ) • w=(2:ℝ) • (⟪p,w⟫_ℝ • p) := by
        have : w+((1:ℝ)^2)⁻¹ • (w-(2*⟪p,w⟫_ℝ) • p)=(2:ℝ) • w-(2:ℝ) • (⟪p,w⟫_ℝ • p) := by
          norm_num
          module
        have z : w+((1:ℝ)^2)⁻¹ • (w-(2*⟪p,w⟫_ℝ) • p)=0 := by
          simpa using hw
        rw [this] at z
        exact sub_eq_zero.mp z
      exact smul_right_injective V (two_ne_zero) h2
    have e0 : ⟪p,w⟫_ℝ=0 := by
      have : ⟪v,w⟫_ℝ=⟪p,w⟫_ℝ*⟪p,v⟫_ℝ := by
        conv_lhs => rw [line]
        rw [real_inner_smul_right,real_inner_comm p v]
      rw [c0] at this
      exact (mul_eq_zero.mp this.symm).resolve_right u0
    rw [line,e0,zero_smul]
  · have n1 : (‖v‖^2)^2-1 ≠ 0 := by
      intro h
      have h4 : (‖v‖^2)^2=1 := by linarith
      have h2 : ‖v‖^2=1 := by nlinarith [sq_nonneg ‖v‖,sq_nonneg (‖v‖^2-1)]
      have : ‖v‖^2=1^2 := by rw [h2]; norm_num
      exact unit ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp this)
    have w0 : ‖w‖^2=0 := (mul_eq_zero.mp scale).resolve_right n1
    exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp w0)

/-! The fold as a composition. -/

theorem mirror_joukowski_sub (hp : ‖p‖=1) {v : V} (hv : v ≠ 0) :
    mirror p (joukowski p v-(2:ℝ) • p)=(‖v‖^2)⁻¹ • foldNum p v := by
  have n0 : ‖v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have lin : mirror p (joukowski p v-(2:ℝ) • p)=mirror p v+(‖v‖^2)⁻¹ • v+(2:ℝ) • p := by
    rw [joukowski,sub_eq_add_neg,←neg_smul,mirror_add_smul,mirror_add_smul,mirror_mirror hp,
      mirror_self hp]
    module
  rw [lin,mirror,foldNum]
  match_scalars <;> field_simp <;> ring

theorem norm_joukowski_sub_sq (hp : ‖p‖=1) {v : V} (hv : v ≠ 0) :
    ‖joukowski p v-(2:ℝ) • p‖^2=foldDen p v/‖v‖^2 := by
  have n0 : ‖v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [←norm_mirror hp,mirror_joukowski_sub hp hv,norm_smul,mul_pow,norm_foldNum_sq hp,
    Real.norm_eq_abs,sq_abs]
  field_simp

/-- Away from the origin the fold is a composition of the first factor, an
inversion, a reflection and a translation. -/
theorem fold_eq_comp (hp : ‖p‖=1) {v : V} (hv : v ≠ 0) (hD : foldDen p v ≠ 0) :
    fold p v=mirror p (invo 4 ((2:ℝ) • p) (joukowski p v))+p := by
  have n0 : ‖v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have m2 : mirror p ((2:ℝ) • p)=-((2:ℝ) • p) := by
    rw [mirror,real_inner_smul_right,real_inner_self_eq_norm_sq,hp]
    module
  have c : 4/(foldDen p v/‖v‖^2)*(‖v‖^2)⁻¹=4/foldDen p v := by field_simp
  rw [invo,mirror_add_smul,mirror_joukowski_sub hp hv,norm_joukowski_sub_sq hp hv,smul_smul,m2,c,
    fold]
  module

theorem fold_regularAt_of_ne_zero (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) (h0 : v ≠ 0)
    (hr : v∉rim p) : RegularAt (fold p) v := by
  have hD : foldDen p v ≠ 0 := (lt_of_lt_of_le one_pos (one_le_foldDen hp hv)).ne'
  have n0 : ‖v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have off : ‖v‖ ≠ 1 ∨ ⟪p,v⟫_ℝ ≠ 0 := by
    by_contra h
    push Not at h
    exact hr ⟨h.1,h.2⟩
  have hJ := joukowski_regularAt hp h0 off
  have ne2 : joukowski p v ≠ (2:ℝ) • p := by
    intro h
    have sq := norm_joukowski_sub_sq hp h0
    rw [h,sub_self,norm_zero] at sq
    exact div_ne_zero hD n0 (by rw [←sq]; norm_num)
  have hI := invo_regularAt (c:=4) (by norm_num) ne2
  have hT : RegularAt (fun y => mirror p y+p) (invo 4 ((2:ℝ) • p) (joukowski p v)) := by
    obtain ⟨L,hL,inj⟩ := mirror_regularAt hp (invo 4 ((2:ℝ) • p) (joukowski p v))
    exact ⟨L,hL.add_const p,inj⟩
  refine (RegularAt.comp (g:=fun y => mirror p y+p) (f:=invo 4 ((2:ℝ) • p) ∘ joukowski p) (v:=v)
    hT (hI.comp hJ)).congr ?_
  have open₁ : ∀ᶠ y in 𝓝 v, y ≠ 0 := isOpen_ne.eventually_mem h0
  have open₂ : ∀ᶠ y in 𝓝 v, foldDen p y ≠ 0 :=
    contDiff_foldDen.continuous.continuousAt.eventually_ne hD
  exact (open₁.and open₂).mono fun y hy => fold_eq_comp hp hy.1 hy.2

/-- At the center of the flat face the differential of the fold is four
times the identity. -/
theorem fold_regularAt_zero : RegularAt (fold p) 0 := by
  have hn : HasFDerivAt (fun y : V => ‖y‖^2) (0 : V →L[ℝ] ℝ) 0 := by
    have := (hasStrictFDerivAt_norm_sq (0:V)).hasFDerivAt
    simpa using this
  have hu : HasFDerivAt (fun y : V => ⟪p,y⟫_ℝ) (innerSL ℝ p) 0 := (innerSL ℝ p).hasFDerivAt
  have h1 : HasFDerivAt (fun y : V => (1+‖y‖^2) • y) (ContinuousLinearMap.id ℝ V) 0 := by
    have := ((hasFDerivAt_const (1:ℝ) (0:V)).add hn).smul (hasFDerivAt_id (0:V))
    exact this.congr_fderiv (by ext w; simp)
  have h2 : HasFDerivAt (fun y : V => (2*‖y‖^2*(1-⟪p,y⟫_ℝ)) • p) (0 : V →L[ℝ] V) 0 := by
    have := ((((hasFDerivAt_const (2:ℝ) (0:V)).mul hn).mul
      ((hasFDerivAt_const (1:ℝ) (0:V)).sub hu))).smul_const p
    exact this.congr_fderiv (by ext w; simp)
  have hk : HasFDerivAt (foldNum p) (ContinuousLinearMap.id ℝ V) 0 := by
    have := h1.add h2
    exact this.congr_fderiv (by simp)
  have D0 : foldDen p 0=1 := by simp [foldDen,den]
  have hc := ((contDiffAt_const (c:=(4:ℝ))).div (contDiff_foldDen (p:=p)).contDiffAt
    (by rw [D0]; norm_num : foldDen p 0 ≠ 0)).differentiableAt (by simp) |>.hasFDerivAt
  have key := (hc.smul hk).const_add (-p)
  refine ⟨(4:ℝ) • ContinuousLinearMap.id ℝ V,?_,?_⟩
  · convert key using 1
    · funext w
      simp [fold]
    · ext w
      simp [D0,foldNum]
  · intro a b h
    simpa using h

/-- The differential of the fold is injective at every point of the half
ball off the rim. -/
theorem fold_regularAt (hp : ‖p‖=1) {v : V} (hv : v∈halfBall p) (hr : v∉rim p) :
    RegularAt (fold p) v := by
  by_cases h0 : v=0
  · rw [h0]
    exact fold_regularAt_zero
  · exact fold_regularAt_of_ne_zero hp hv h0 hr

end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
