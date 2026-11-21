import ExtendibilityPaper.SectionNine.ReverseArmSourceCutHole
import ExtendibilityPaper.Geometry.SmoothMaximumZeroProfile

/-! # The collar of the face of a cut ball

In the coordinates of the rays from the south pole the cut body is the
part of each ray up to an exit time `a y`. The exit time is smooth, at
most one, and equal to one exactly on the directions of squared
stereographic radius at least `(1+c+η)/(1-c-η)`: the zero threshold of the
smooth maximum at zero is `-η`. So the face of the cut body, the part of
its boundary off the open lower sphere, is the graph of `a` over the round
closed disk of that radius, and its rim is the image of the boundary
sphere of the disk. The rim lies on the unit sphere.

The collar is `(s,x) ↦ κ (r x, a (r x) - s)` with `r` the radius of the
disk. It is a smooth chart on a neighborhood of `{0} × closedBall 0 1`, the
slice `s = 0` over the closed unit disk is the face, positive `s` enters
the cut body and negative `s` leaves it. The face is full: every point of
the cut body in the closure of the rest of the unit body is a point of the
slice over the closed unit disk.

Carried to the round coordinates of a core, the collar is a chart of the
ambient space on the product of the line with the horizontal Euclidean
space. Its zero slice over the closed unit disk lies on the frontier of
the enlarged hole, and small positive parameters stay off the open hole.
These are the collar data of a handle attachment at this face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.SectionNine.ReverseCompletedArm

section Exit
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The directions of the box: squared stereographic radius less than
`(1+ε)/(1-ε)`. Their rays meet the unit sphere above the height `-ε`. -/
def capDirections (ε : ℝ) : Set Y := {y | ‖y‖ ^ 2 < (1 + ε) / (1 - ε)}

theorem isOpen_capDirections (ε : ℝ) : IsOpen (capDirections (Y := Y) ε) :=
  isOpen_lt (continuous_norm.pow 2) continuous_const

/-- The cut body is transverse to the rays from the south pole. -/
theorem cutBody_transverse {ε c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) :
    TransverseBody (polarChart (Y := Y)) (capDirections ε) ((1 - (c + η)) / 4) 2
      (cutBody c η) := by
  have box : capDirections (Y := Y) ε ×ˢ Ioo ((1 - (c + η)) / 4) 2 ⊆
      (polarChart (Y := Y)).source := by
    rintro p ⟨_,hp⟩
    exact ⟨mem_univ _,show (0 : ℝ) < p.2 by linarith [hp.1]⟩
  have sκ : ContDiffOn ℝ ∞ (polarChart (Y := Y)) (polarChart (Y := Y)).source :=
    contDiff_polarMap.contDiffOn
  have sκ' : ContDiffOn ℝ ∞ (polarChart (Y := Y)).symm (polarChart (Y := Y)).target :=
    contDiffOn_polarInverse
  have closed : IsClosed (cutBody (Y := Y) c η) := isClosed_cutBody (by linarith)
  refine transverseBody_of_coordinate (polarChart (Y := Y)) sκ sκ' box closed (cutFun c η)
    (contDiff_cutFun c η) ?_ ?_ ?_ ?_
  · intro q hq
    exact mem_cutBody_iff hη hq.2
  · intro y _ τ _
    exact cutFun_fibre_derivative hη y τ
  · intro y _
    refine ⟨(1 - (c + η)) / 2,⟨by linarith,by linarith⟩,?_⟩
    have hd := polarScale_denominator_pos y
    have hs : polarScale ((y,(1 - (c + η)) / 2) : Y × ℝ) ≤ 1 - (c + η) := by
      change 2 * ((1 - (c + η)) / 2) / (1 + ‖y‖ ^ 2) ≤ 1 - (c + η)
      rw [div_le_iff₀ hd]
      nlinarith [sq_nonneg ‖y‖]
    have a1 : (1 - (c + η)) / 2 - 1 ≤ 0 := by linarith
    have a2 : polarScale ((y,(1 - (c + η)) / 2) : Y × ℝ) - 1 + c ≤ 0 := by linarith
    have a3 : (1 - (c + η)) / 2 - 1 + (polarScale ((y,(1 - (c + η)) / 2) : Y × ℝ) - 1 + c) + η
        ≤ 0 := by linarith
    exact smoothMaximum_nonpos hη a1 a2 a3
  · intro y _
    refine ⟨3 / 2,⟨by linarith,by norm_num⟩,?_⟩
    have hmax := max_le_smoothMaximum hη ((3 / 2 : ℝ) - 1)
      (polarScale ((y,3 / 2) : Y × ℝ) - 1 + c)
    have : (0 : ℝ) < (3 / 2 : ℝ) - 1 := by norm_num
    exact this.trans_le ((le_max_left _ _).trans hmax)

/-- The exit time of the cut body along the rays from the south pole. It is
smooth, at most one, and less than one exactly on the directions of
squared stereographic radius less than `(1+c+η)/(1-c-η)`. -/
theorem exists_cut_exit {ε c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ 1 / 8) :
    ∃ a : Y → ℝ, (∀ y ∈ capDirections ε, a y ∈ Ioc ((1 - (c + η)) / 4) 1) ∧
      (∀ y ∈ capDirections (Y := Y) ε, ContDiffAt ℝ ∞ a y) ∧
      (∀ y ∈ capDirections ε, ∀ τ ∈ Ioo ((1 - (c + η)) / 4) 2,
        (polarMap ((y,τ) : Y × ℝ) ∈ cutBody c η ↔ τ ≤ a y)) ∧
      ∀ y ∈ capDirections ε, (a y < 1 ↔ ‖y‖ ^ 2 < (1 + (c + η)) / (1 - (c + η))) := by
  have box : capDirections (Y := Y) ε ×ˢ Ioo ((1 - (c + η)) / 4) 2 ⊆
      (polarChart (Y := Y)).source := by
    rintro p ⟨_,hp⟩
    exact ⟨mem_univ _,show (0 : ℝ) < p.2 by linarith [hp.1]⟩
  have sκ : ContDiffOn ℝ ∞ (polarChart (Y := Y)) (polarChart (Y := Y)).source :=
    contDiff_polarMap.contDiffOn
  obtain ⟨a,ra,sa,cut⟩ := (cutBody_transverse (Y := Y) (ε := ε) hc hη hθ).exit
    sκ (isOpen_capDirections ε) box
  have le1 : ∀ y ∈ capDirections (Y := Y) ε, a y ≤ 1 := by
    intro y hy
    have mem : polarMap ((y,a y) : Y × ℝ) ∈ cutBody c η := (cut y hy (a y) (ra y hy)).mpr le_rfl
    have ball : ‖(polarMap ((y,a y) : Y × ℝ)).1‖ ^ 2 + (polarMap ((y,a y) : Y × ℝ)).2 ^ 2 ≤ 1 :=
      mem.1
    rw [polarMap_norm_sq] at ball
    have σpos : 0 < polarScale ((y,a y) : Y × ℝ) :=
      polarScale_pos (show (0 : ℝ) < a y by linarith [(ra y hy).1])
    by_contra h
    have : 0 < a y - 1 := by linarith [not_le.mp h]
    nlinarith
  refine ⟨a,fun y hy => ⟨(ra y hy).1,le1 y hy⟩,sa,cut,?_⟩
  intro y hy
  have one : (1 : ℝ) ∈ Ioo ((1 - (c + η)) / 4) 2 := ⟨by linarith,by norm_num⟩
  have hd := polarScale_denominator_pos y
  have σpos : 0 < polarScale ((y,1) : Y × ℝ) := polarScale_pos one_pos
  have key : polarMap ((y,1) : Y × ℝ) ∈ cutBody c η ↔
      (1 + (c + η)) / (1 - (c + η)) ≤ ‖y‖ ^ 2 := by
    rw [mem_cutBody_iff hη (show (-1 : ℝ) < (polarMap ((y,1) : Y × ℝ)).2 by
      change (-1 : ℝ) < polarScale ((y,1) : Y × ℝ) - 1
      linarith), polarInverse_polarMap one_pos]
    change smoothMaximum η ((1 : ℝ) - 1) (polarScale ((y,1) : Y × ℝ) - 1 + c) ≤ 0 ↔ _
    rw [sub_self, smoothMaximumZeroThreshold_nonpos_iff hη le_rfl,
      smoothMaximumZeroThreshold_at_zero hη, div_le_iff₀ (by linarith)]
    change 2 * 1 / (1 + ‖y‖ ^ 2) - 1 + c ≤ -η ↔ _
    rw [show (2 * 1 / (1 + ‖y‖ ^ 2) - 1 + c ≤ -η) ↔ (2 * 1 / (1 + ‖y‖ ^ 2) ≤ 1 - (c + η)) by
      constructor <;> intro h <;> linarith, div_le_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro lt
    by_contra h
    have := (cut y hy 1 one).mp (key.mpr (not_lt.mp h))
    linarith
  · intro lt
    by_contra h
    have mem := (cut y hy 1 one).mpr (not_lt.mp h)
    have := key.mp mem
    linarith

end Exit

section Shear
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The shear of the product by a function on the base, composed with the
scaling of the base by `r`. -/
def shearChart (r : ℝ) (hr : 0 < r) (a : Y → ℝ) (Γ : Set Y) (openΓ : IsOpen Γ)
    (sa : ∀ y ∈ Γ, ContDiffAt ℝ ∞ a y) : OpenPartialHomeomorph (ℝ × Y) (Y × ℝ) where
  toFun p := (r • p.2,a (r • p.2) - p.1)
  invFun q := (a q.1 - q.2,r⁻¹ • q.1)
  source := {p | r • p.2 ∈ Γ}
  target := {q | q.1 ∈ Γ}
  map_source' := fun _ hp => hp
  map_target' := fun q hq => by
    change r • (r⁻¹ • q.1) ∈ Γ
    rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  left_inv' := fun p _ => by
    apply Prod.ext
    · change a (r • p.2) - (a (r • p.2) - p.1) = p.1
      ring
    · change r⁻¹ • (r • p.2) = p.2
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv' := fun q _ => by
    apply Prod.ext
    · change r • (r⁻¹ • q.1) = q.1
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · change a (r • (r⁻¹ • q.1)) - (a q.1 - q.2) = q.2
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      ring
  open_source := openΓ.preimage (continuous_snd.const_smul r)
  open_target := openΓ.preimage continuous_fst
  continuousOn_toFun := by
    apply ContinuousOn.prodMk (continuous_snd.const_smul r).continuousOn
    apply ContinuousOn.sub _ continuous_fst.continuousOn
    intro p hp
    have cs : Continuous fun p : ℝ × Y => r • p.2 := continuous_snd.const_smul r
    exact (ContinuousAt.comp (f := fun p : ℝ × Y => r • p.2) (sa _ hp).continuousAt
      cs.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    apply ContinuousOn.prodMk _ (continuous_fst.const_smul r⁻¹).continuousOn
    apply ContinuousOn.sub _ continuous_snd.continuousOn
    intro q hq
    exact (ContinuousAt.comp (f := fun q : Y × ℝ => q.1) (sa _ hq).continuousAt
      continuous_fst.continuousAt).continuousWithinAt

variable (r : ℝ) (hr : 0 < r) (a : Y → ℝ) (Γ : Set Y) (openΓ : IsOpen Γ)
  (sa : ∀ y ∈ Γ, ContDiffAt ℝ ∞ a y)

@[simp] theorem shearChart_apply (p : ℝ × Y) :
    shearChart r hr a Γ openΓ sa p = (r • p.2,a (r • p.2) - p.1) := rfl

@[simp] theorem shearChart_symm_apply (q : Y × ℝ) :
    (shearChart r hr a Γ openΓ sa).symm q = (a q.1 - q.2,r⁻¹ • q.1) := rfl

theorem shearChart_source : (shearChart r hr a Γ openΓ sa).source = {p | r • p.2 ∈ Γ} := rfl

theorem shearChart_target : (shearChart r hr a Γ openΓ sa).target = {q | q.1 ∈ Γ} := rfl

theorem contDiffOn_shearChart :
    ContDiffOn ℝ ∞ (shearChart r hr a Γ openΓ sa) (shearChart r hr a Γ openΓ sa).source := by
  have scale : ContDiff ℝ ∞ fun p : ℝ × Y => r • p.2 := contDiff_snd.const_smul r
  apply ContDiffOn.prodMk scale.contDiffOn
  apply ContDiffOn.sub _ contDiff_fst.contDiffOn
  intro p hp
  exact (ContDiffAt.comp (f := fun p : ℝ × Y => r • p.2) p (sa _ hp)
    scale.contDiffAt).contDiffWithinAt

theorem contDiffOn_shearChart_symm :
    ContDiffOn ℝ ∞ (shearChart r hr a Γ openΓ sa).symm (shearChart r hr a Γ openΓ sa).target := by
  apply ContDiffOn.prodMk _ (contDiff_fst.const_smul r⁻¹).contDiffOn
  apply ContDiffOn.sub _ contDiff_snd.contDiffOn
  intro q hq
  exact (ContDiffAt.comp (f := fun q : Y × ℝ => q.1) q (sa _ hq)
    contDiff_fst.contDiffAt).contDiffWithinAt

end Shear

section ModelCollar
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A point of the unit body off the cut body lies above the height
`-c - η`, and its ray has squared stereographic radius at most
`(1+c+η)/(1-c-η)` and fibre parameter between `(1-c-η)/2` and one. -/
theorem removed_polar {c η : ℝ} (hθ : c + η < 1) {p : Y × ℝ} (hb : p ∈ unitBody)
    (hn : p ∉ cutBody c η) :
    -c - η < p.2 ∧ ‖(polarInverse p).1‖ ^ 2 ≤ (1 + (c + η)) / (1 - (c + η)) ∧
      (1 - (c + η)) / 2 ≤ (polarInverse p).2 ∧ (polarInverse p).2 ≤ 1 := by
  have high : -c - η < p.2 := by
    by_contra h
    exact hn ⟨hb,Or.inl (not_lt.mp h)⟩
  have hs : 0 < 1 + p.2 := by linarith
  have ball : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := hb
  refine ⟨high,?_,?_,?_⟩
  · change ‖(1 + p.2)⁻¹ • p.1‖ ^ 2 ≤ (1 + (c + η)) / (1 - (c + η))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, le_div_iff₀ (by linarith), inv_pow,
      mul_assoc, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  · change (1 - (c + η)) / 2 ≤ (‖p.1‖ ^ 2 + (1 + p.2) ^ 2) / (2 * (1 + p.2))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖p.1‖]
  · have := (mem_unitBody_iff (show -1 < p.2 by linarith)).mp hb
    linarith

/-- The collar of the face of the cut body in the model. -/
theorem exists_model_collar {ε c η : ℝ} (hε2 : ε ≤ 1 / 2) (hc : 0 < c) (hη : 0 < η)
    (hθ : c + η ≤ ε / 4) :
    ∃ K : OpenPartialHomeomorph (ℝ × Y) (Y × ℝ),
      ({0} : Set ℝ) ×ˢ closedBall (0 : Y) 1 ⊆ K.source ∧
      ContDiffOn ℝ ∞ K K.source ∧ ContDiffOn ℝ ∞ K.symm K.target ∧
      (∀ x ∈ closedBall (0 : Y) 1, K (0,x) ∈ cutBody c η) ∧
      (∀ x ∈ closedBall (0 : Y) 1, ∀ᶠ t in 𝓝[>] (0 : ℝ), K (t,x) ∈ cutBody c η) ∧
      (∀ x ∈ closedBall (0 : Y) 1, ∀ᶠ t in 𝓝[<] (0 : ℝ), K (t,x) ∉ cutBody c η) ∧
      (∀ x ∈ closedBall (0 : Y) 1,
        (‖(K (0,x)).1‖ ^ 2 + (K (0,x)).2 ^ 2 = 1 ↔ ‖x‖ = 1)) ∧
      (∀ x ∈ closedBall (0 : Y) 1, ‖(K (0,x)).1‖ ^ 2 + (K (0,x)).2 ^ 2 = 1 →
        -ε ≤ (K (0,x)).2) ∧
      ∀ q ∈ cutBody (Y := Y) c η, q ∈ closure (unitBody \ cutBody c η) →
        ∃ x ∈ closedBall (0 : Y) 1, K (0,x) = q := by
  obtain ⟨θ,hθdef⟩ : ∃ θ : ℝ, θ = c + η := ⟨_,rfl⟩
  have θpos : 0 < θ := by linarith
  have θsmall : θ ≤ 1 / 8 := by linarith
  have θε : θ < ε := by linarith
  obtain ⟨a,ra,sa,cut,rim⟩ := exists_cut_exit (Y := Y) (ε := ε) hc hη (hθdef ▸ θsmall)
  rw [← hθdef] at ra cut rim
  obtain ⟨r,hrdef⟩ : ∃ r : ℝ, r = Real.sqrt ((1 + θ) / (1 - θ)) := ⟨_,rfl⟩
  have ratioPos : 0 < (1 + θ) / (1 - θ) := div_pos (by linarith) (by linarith)
  have hr2 : r ^ 2 = (1 + θ) / (1 - θ) := by
    rw [hrdef]
    exact Real.sq_sqrt ratioPos.le
  have rpos : 0 < r := by
    rw [hrdef]
    exact Real.sqrt_pos.mpr ratioPos
  have ratio : (1 + θ) / (1 - θ) < (1 + ε) / (1 - ε) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have lo0 : (0 : ℝ) < (1 - θ) / 4 := by linarith
  let S := shearChart r rpos a (capDirections ε) (isOpen_capDirections ε) sa
  let K : OpenPartialHomeomorph (ℝ × Y) (Y × ℝ) := S.trans polarChart
  have apply (p : ℝ × Y) : K p = polarMap ((r • p.2,a (r • p.2) - p.1) : Y × ℝ) := rfl
  have normScale (x : Y) : ‖r • x‖ ^ 2 = (1 + θ) / (1 - θ) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr2]
  have memΓ : ∀ x ∈ closedBall (0 : Y) 1, r • x ∈ capDirections (Y := Y) ε := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    change ‖r • x‖ ^ 2 < (1 + ε) / (1 - ε)
    rw [normScale]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ratioPos.le hx2) ratio
  have srcK : K.source = S.source ∩ S ⁻¹' (polarChart (Y := Y)).source :=
    OpenPartialHomeomorph.trans_source _ _
  have tgtK : K.target = (polarChart (Y := Y)).target ∩ (polarChart (Y := Y)).symm ⁻¹' S.target :=
    OpenPartialHomeomorph.trans_target _ _
  have face : ∀ x ∈ closedBall (0 : Y) 1, K (0,x) = polarMap ((r • x,a (r • x)) : Y × ℝ) := by
    intro x _
    rw [apply]
    change polarMap ((r • x,a (r • x) - 0) : Y × ℝ) = _
    rw [sub_zero]
  have inBox : ∀ x ∈ closedBall (0 : Y) 1, a (r • x) ∈ Ioo ((1 - θ) / 4) 2 := fun x hx =>
    ⟨(ra _ (memΓ x hx)).1,lt_of_le_of_lt (ra _ (memΓ x hx)).2 (by norm_num)⟩
  refine ⟨K,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨s,x⟩ ⟨hs,hx⟩
    have s0 : s = 0 := hs
    subst s0
    rw [srcK]
    refine ⟨memΓ x hx,mem_univ _,?_⟩
    change (0 : ℝ) < a (r • x) - 0
    linarith [(ra _ (memΓ x hx)).1]
  · rw [srcK]
    exact contDiff_polarMap.comp_contDiffOn
      ((contDiffOn_shearChart r rpos a (capDirections ε) (isOpen_capDirections ε) sa).mono
        inter_subset_left)
  · rw [tgtK]
    exact (contDiffOn_shearChart_symm r rpos a (capDirections ε) (isOpen_capDirections ε) sa).comp
      (contDiffOn_polarInverse.mono inter_subset_left) (fun q hq => hq.2)
  · intro x hx
    rw [face x hx]
    exact (cut _ (memΓ x hx) _ (inBox x hx)).mpr le_rfl
  · intro x hx
    have gap : (0 : ℝ) < a (r • x) - (1 - θ) / 4 := by linarith [(ra _ (memΓ x hx)).1]
    filter_upwards [Ioo_mem_nhdsGT gap] with t ht
    rw [apply]
    change polarMap ((r • x,a (r • x) - t) : Y × ℝ) ∈ cutBody c η
    refine (cut _ (memΓ x hx) _ ⟨by linarith [ht.2],by linarith [ht.1,(inBox x hx).2]⟩).mpr ?_
    linarith [ht.1]
  · intro x hx
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
    rw [apply]
    change polarMap ((r • x,a (r • x) - t) : Y × ℝ) ∉ cutBody c η
    intro mem
    have le := (cut _ (memΓ x hx) _ ⟨by linarith [ht.2,(inBox x hx).1],
      by linarith [ht.1,(ra _ (memΓ x hx)).2]⟩).mp mem
    linarith [ht.2]
  · intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have σpos : 0 < polarScale ((r • x,a (r • x)) : Y × ℝ) :=
      polarScale_pos (show (0 : ℝ) < a (r • x) by linarith [(ra _ (memΓ x hx)).1])
    have le1 := (ra _ (memΓ x hx)).2
    have rimx := rim _ (memΓ x hx)
    rw [normScale] at rimx
    rw [face x hx, polarMap_norm_sq]
    constructor
    · intro h
      have aeq : a (r • x) = 1 := by
        change 1 + 2 * polarScale ((r • x,a (r • x)) : Y × ℝ) * (a (r • x) - 1) = 1 at h
        by_contra hne
        have lt : a (r • x) - 1 < 0 := by
          rcases lt_or_eq_of_le le1 with l | l
          · linarith
          · exact absurd l hne
        nlinarith
      have notlt : ¬ (1 + θ) / (1 - θ) * ‖x‖ ^ 2 < (1 + θ) / (1 - θ) := fun h' => by
        have := rimx.mpr h'
        linarith
      have ge : (1 : ℝ) ≤ ‖x‖ ^ 2 := by
        by_contra h'
        exact notlt (mul_lt_of_lt_one_right ratioPos (not_le.mp h'))
      nlinarith [norm_nonneg x]
    · intro h
      have aeq : a (r • x) = 1 := by
        apply le_antisymm le1
        by_contra h'
        have lt := rimx.mp (not_le.mp h')
        rw [h] at lt
        linarith
      change 1 + 2 * polarScale ((r • x,a (r • x)) : Y × ℝ) * (a (r • x) - 1) = 1
      rw [aeq]
      ring
  · intro x hx h
    have σpos : 0 < polarScale ((r • x,a (r • x)) : Y × ℝ) :=
      polarScale_pos (show (0 : ℝ) < a (r • x) by linarith [(ra _ (memΓ x hx)).1])
    have le1 := (ra _ (memΓ x hx)).2
    rw [face x hx, polarMap_norm_sq] at h
    have aeq : a (r • x) = 1 := by
      change 1 + 2 * polarScale ((r • x,a (r • x)) : Y × ℝ) * (a (r • x) - 1) = 1 at h
      by_contra hne
      have lt : a (r • x) - 1 < 0 := by
        rcases lt_or_eq_of_le le1 with l | l
        · linarith
        · exact absurd l hne
      nlinarith
    rw [face x hx]
    change -ε ≤ polarScale ((r • x,a (r • x)) : Y × ℝ) - 1
    rw [aeq]
    have hd := polarScale_denominator_pos (r • x)
    have hyΓ : ‖r • x‖ ^ 2 < (1 + ε) / (1 - ε) := memΓ x hx
    have hε1 : 0 < 1 - ε := by linarith
    have h2 : (1 - ε) * ‖r • x‖ ^ 2 < 1 + ε := by
      have := (lt_div_iff₀ hε1).mp hyΓ
      linarith
    have hge : 1 - ε ≤ polarScale ((r • x,(1 : ℝ)) : Y × ℝ) := by
      change 1 - ε ≤ 2 * 1 / (1 + ‖r • x‖ ^ 2)
      rw [le_div_iff₀ hd]
      nlinarith
    linarith
  · intro q hq hcl
    -- the removed points in the coordinates of the rays
    let Z₀ : Set (Y × ℝ) := {z | ‖z.1‖ ^ 2 ≤ (1 + θ) / (1 - θ) ∧ (1 - θ) / 2 ≤ z.2 ∧ z.2 ≤ 1}
    have closedZ₀ : IsClosed Z₀ :=
      (isClosed_le ((continuous_norm.comp continuous_fst).pow 2) continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
    have Z₀Γ : ∀ z ∈ Z₀, z.1 ∈ capDirections (Y := Y) ε := fun z hz => lt_of_le_of_lt hz.1 ratio
    have contf : ContinuousOn (fun z : Y × ℝ => a z.1 - z.2) Z₀ := by
      apply ContinuousOn.sub _ continuous_snd.continuousOn
      intro z hz
      exact (ContinuousAt.comp (f := fun z : Y × ℝ => z.1) (sa _ (Z₀Γ z hz)).continuousAt
        continuous_fst.continuousAt).continuousWithinAt
    have closedZ : IsClosed (Z₀ ∩ (fun z : Y × ℝ => a z.1 - z.2) ⁻¹' Iic 0) :=
      contf.preimage_isClosed_of_isClosed closedZ₀ isClosed_Iic
    have high : -θ ≤ q.2 := by
      have sub : (unitBody (Y := Y) \ cutBody c η) ⊆ {p : Y × ℝ | -θ ≤ p.2} := by
        rintro p ⟨hb,hn⟩
        have := (removed_polar (by linarith) hb hn).1
        change -θ ≤ p.2
        linarith
      exact closure_minimal sub (isClosed_le continuous_const continuous_snd) hcl
    have qtarget : q ∈ (polarChart (Y := Y)).target :=
      ⟨mem_univ _,show (-1 : ℝ) < q.2 by linarith⟩
    have contInv : ContinuousAt (polarInverse (Y := Y)) q :=
      contDiffOn_polarInverse.continuousOn.continuousAt
        ((polarChart (Y := Y)).open_target.mem_nhds qtarget)
    have image : polarInverse (Y := Y) '' (unitBody \ cutBody c η) ⊆
        Z₀ ∩ (fun z : Y × ℝ => a z.1 - z.2) ⁻¹' Iic 0 := by
      rintro _ ⟨p,⟨hb,hn⟩,rfl⟩
      obtain ⟨h1,h2,h3,h4⟩ := removed_polar (c := c) (η := η) (by linarith) hb hn
      rw [← hθdef] at h2 h3
      have mem0 : polarInverse p ∈ Z₀ := ⟨h2,h3,h4⟩
      refine ⟨mem0,?_⟩
      change a (polarInverse p).1 - (polarInverse p).2 ≤ 0
      by_contra hlt
      apply hn
      have back : polarMap (polarInverse p) = p := polarMap_polarInverse (by linarith)
      rw [← back]
      have inBoxp : (polarInverse p).2 ∈ Ioo ((1 - θ) / 4) 2 :=
        ⟨lt_of_lt_of_le (by linarith) h3,lt_of_le_of_lt h4 (by norm_num)⟩
      have leτ : (polarInverse p).2 ≤ a (polarInverse p).1 := by linarith [not_le.mp hlt]
      exact (cut (polarInverse p).1 (Z₀Γ _ mem0) (polarInverse p).2 inBoxp).mpr leτ
    have lim := closedZ.closure_subset_iff.mpr image (mem_closure_image contInv hcl)
    obtain ⟨⟨h1,h2,h3⟩,h4⟩ := lim
    have h4' : a (polarInverse q).1 ≤ (polarInverse q).2 := by
      have : a (polarInverse q).1 - (polarInverse q).2 ≤ 0 := h4
      linarith
    have back : polarMap (polarInverse q) = q := polarMap_polarInverse (by linarith)
    have yΓ : (polarInverse q).1 ∈ capDirections (Y := Y) ε := lt_of_le_of_lt h1 ratio
    have inBoxq : (polarInverse q).2 ∈ Ioo ((1 - θ) / 4) 2 :=
      ⟨lt_of_lt_of_le (by linarith) h2,lt_of_le_of_lt h3 (by norm_num)⟩
    have le : (polarInverse q).2 ≤ a (polarInverse q).1 := by
      apply (cut (polarInverse q).1 yΓ (polarInverse q).2 inBoxq).mp
      have eq : ((polarInverse q).1,(polarInverse q).2) = polarInverse q := rfl
      rw [eq, back]
      exact hq
    have τeq : a (polarInverse q).1 = (polarInverse q).2 := le_antisymm h4' le
    refine ⟨r⁻¹ • (polarInverse q).1,?_,?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos rpos,
        inv_mul_le_iff₀ rpos, mul_one]
      have sq : ‖(polarInverse q).1‖ ^ 2 ≤ r ^ 2 := by rw [hr2]; exact h1
      exact (sq_le_sq₀ (norm_nonneg _) rpos.le).mp sq
    · rw [apply]
      change polarMap ((r • (r⁻¹ • (polarInverse q).1),a (r • (r⁻¹ • (polarInverse q).1)) - 0) :
        Y × ℝ) = q
      rw [smul_smul, mul_inv_cancel₀ rpos.ne', one_smul, sub_zero, τeq]
      exact back

end ModelCollar

section FaceCollar
variable {d : ℕ} [NeZero d]

/-- The collar data of the marked face of a cut piece with enlarged hole
`I` and material set `M` in the round coordinates `Θ` of the core. -/
structure FaceCollar (I : SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (M : Set (Ambient d))
    (col : OpenPartialHomeomorph (ℝ × Ambient (d - 1)) (Ambient d)) : Prop where
  cover : ({0} : Set ℝ) ×ˢ closedBall (0 : Ambient (d - 1)) 1 ⊆ col.source
  smooth : ContDiffOn ℝ ∞ col col.source
  smooth_symm : ContDiffOn ℝ ∞ col.symm col.target
  face : ∀ x ∈ closedBall (0 : Ambient (d - 1)) 1, col (0,x) ∈ frontier I.image
  side : ∀ x ∈ closedBall (0 : Ambient (d - 1)) 1,
    ∀ᶠ t in 𝓝[>] (0 : ℝ), col (t,x) ∉ interior I.image
  material : ∀ x ∈ closedBall (0 : Ambient (d - 1)) 1, col (0,x) ∈ Θ '' M
  rim : ∀ x ∈ closedBall (0 : Ambient (d - 1)) 1, (col (0,x) ∈ Θ '' sphere 0 1 ↔ ‖x‖ = 1)
  full : Θ '' M ∩ closure (Θ '' (closedBall 0 1 \ M)) ⊆
    col '' (({0} : Set ℝ) ×ˢ closedBall (0 : Ambient (d - 1)) 1)

set_option synthInstance.maxHeartbeats 400000 in
/-- The collar of the marked face of a cut piece. Let `I` be the
enlargement of the hole `G` by the part of the round core off the cut ball
about the pole `e`, and let `G` be the exterior of the core near the cap of
depth `ε`. Then there is a smooth chart of the ambient space on a
neighborhood of `{0} × closedBall 0 1` in the product of the line with the
horizontal Euclidean space such that

* the slice over the closed unit disk lies on the frontier of `I` and in
  the cut ball of the core;
* small positive parameters stay off the open hole `I`;
* a point of the slice lies on the boundary sphere of the core exactly when
  its parameter is on the unit sphere of the disk;
* the face is full: every point of the cut ball in the closure of the
  removed part of the core is a point of the slice over the closed disk. -/
theorem exists_face_collar (G I : SmoothDiskEmbedding d)
    (Θ : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) (e : Ambient d) (he : ‖e‖ = 1)
    {ε c η : ℝ} (hε2 : ε ≤ 1 / 2) (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ ε / 4)
    (X : CapExterior G Θ e ε) (H : CutHole G I Θ (cutBall e he c η)) :
    ∃ col : OpenPartialHomeomorph (ℝ × Ambient (d - 1)) (Ambient d),
      FaceCollar I Θ (cutBall e he c η) col := by
  obtain ⟨U,openU,cap,exterior⟩ := X.exterior
  obtain ⟨K,coverK,sK,sK',faceK,posK,negK,rimK,heightK,fullK⟩ :=
    exists_model_collar (Y := normalHyperplane e) hε2 hc hη hθ
  let N := normalFrame e he
  let co : normalHyperplane e ≃ₗᵢ[ℝ] Ambient (d - 1) := normalHyperplaneCoordinates e he
  let A : (ℝ × Ambient (d - 1)) ≃ₜ (ℝ × normalHyperplane e) :=
    (Homeomorph.refl ℝ).prodCongr co.symm.toHomeomorph
  let col : OpenPartialHomeomorph (ℝ × Ambient (d - 1)) (Ambient d) :=
    A.toOpenPartialHomeomorph.trans
      (K.trans (N.toHomeomorph.toOpenPartialHomeomorph.trans Θ.toHomeomorph.toOpenPartialHomeomorph))
  have applyA (p : ℝ × Ambient (d - 1)) : A p = (p.1,co.symm p.2) := rfl
  have applyA' (q : ℝ × normalHyperplane e) : A.symm q = (q.1,co q.2) := rfl
  have apply (p : ℝ × Ambient (d - 1)) : col p = Θ (N (K (A p))) := rfl
  have apply' (z : Ambient d) : col.symm z = A.symm (K.symm (N.symm (Θ.symm z))) := rfl
  have src : col.source = A ⁻¹' K.source := by
    ext p
    simp [col]
  have tgt : col.target = {z | N.symm (Θ.symm z) ∈ K.target} := by
    ext z
    simp [col]
  have sA : ContDiff ℝ ∞ A :=
    contDiff_fst.prodMk (co.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  have sA' : ContDiff ℝ ∞ A.symm :=
    contDiff_fst.prodMk (co.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  have unit {x : Ambient (d - 1)} (hx : x ∈ closedBall (0 : Ambient (d - 1)) 1) :
      co.symm x ∈ closedBall (0 : normalHyperplane e) 1 := by
    rw [mem_closedBall_zero_iff, co.symm.norm_map]
    exact mem_closedBall_zero_iff.mp hx
  have inSource {x : Ambient (d - 1)} (hx : x ∈ closedBall (0 : Ambient (d - 1)) 1) :
      ((0,x) : ℝ × Ambient (d - 1)) ∈ col.source := by
    rw [src]
    exact coverK ⟨rfl,unit hx⟩
  have cutIff (q : normalHyperplane e × ℝ) : N q ∈ cutBall e he c η ↔ q ∈ cutBody c η := by
    change N.symm (N q) ∈ cutBody c η ↔ _
    rw [N.symm_apply_apply]
  have normN (q : normalHyperplane e × ℝ) : ‖N q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 :=
    normalFrame_norm_sq e he q
  have kept {q : normalHyperplane e × ℝ} (hq : q ∈ cutBody c η) :
      Θ (N q) ∉ interior I.image := fun h =>
    disjoint_left.mp H.kept h ⟨N q,(cutIff q).mpr hq,rfl⟩
  refine ⟨col,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨s,x⟩ ⟨hs,hx⟩
    have s0 : s = 0 := hs
    subst s0
    exact inSource hx
  · rw [src]
    exact (Θ.contDiff.comp N.contDiff).comp_contDiffOn
      (sK.comp sA.contDiffOn (fun p hp => hp))
  · rw [tgt]
    exact sA'.comp_contDiffOn
      (sK'.comp (N.symm.contDiff.comp Θ.symm.contDiff).contDiffOn (fun z hz => hz))
  · intro x hx
    have notInt : col (0,x) ∉ interior I.image := by
      rw [apply]
      exact kept (faceK _ (unit hx))
    refine ⟨subset_closure ?_,notInt⟩
    -- the face is a limit of points of the hole from the negative side
    have contCol : ContinuousAt (fun t : ℝ => col ((t,x) : ℝ × Ambient (d - 1))) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => ((t,x) : ℝ × Ambient (d - 1)))
        (col.continuousAt (inSource hx)) (continuous_id.prodMk continuous_const).continuousAt
    have lim : Tendsto (fun t : ℝ => col ((t,x) : ℝ × Ambient (d - 1))) (𝓝[<] (0 : ℝ))
        (𝓝 (col (0,x))) := contCol.tendsto.mono_left nhdsWithin_le_nhds
    have limB : Tendsto (fun t : ℝ => N (K (A ((t,x) : ℝ × Ambient (d - 1))))) (𝓝[<] (0 : ℝ))
        (𝓝 (N (K (A ((0,x) : ℝ × Ambient (d - 1)))))) := by
      have h := (Θ.symm.continuous.tendsto (col (0,x))).comp lim
      have e0 : Θ.symm (col (0,x)) = N (K (A ((0,x) : ℝ × Ambient (d - 1)))) := by
        rw [apply, Θ.symm_apply_apply]
      rw [e0] at h
      refine h.congr fun t => ?_
      change Θ.symm (col (t,x)) = _
      rw [apply, Θ.symm_apply_apply]
    have neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), K (A ((t,x) : ℝ × Ambient (d - 1))) ∉ cutBody c η :=
      negK _ (unit hx)
    have removedMem {t : ℝ} (out : K (A ((t,x) : ℝ × Ambient (d - 1))) ∉ cutBody c η)
        (ball : N (K (A ((t,x) : ℝ × Ambient (d - 1)))) ∈ closedBall (0 : Ambient d) 1) :
        col (t,x) ∈ I.image := by
      apply interior_subset
      apply H.removed
      exact ⟨_,⟨ball,fun h => out ((cutIff _).mp h)⟩,rfl⟩
    have ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), col ((t,x) : ℝ × Ambient (d - 1)) ∈ I.image := by
      have face0 : K (A ((0,x) : ℝ × Ambient (d - 1))) ∈ cutBody c η := faceK _ (unit hx)
      have ball0 : ‖N (K (A ((0,x) : ℝ × Ambient (d - 1))))‖ ^ 2 ≤ 1 := by
        rw [normN]
        exact face0.1
      by_cases inside : ‖N (K (A ((0,x) : ℝ × Ambient (d - 1))))‖ < 1
      · have open1 : IsOpen {z : Ambient d | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
        filter_upwards [neg, limB.eventually (open1.mem_nhds inside)] with t out small
        exact removedMem out (mem_closedBall_zero_iff.mpr (le_of_lt small))
      · have unit1 : ‖N (K (A ((0,x) : ℝ × Ambient (d - 1))))‖ = 1 := by
          apply le_antisymm _ (not_lt.mp inside)
          nlinarith [norm_nonneg (N (K (A ((0,x) : ℝ × Ambient (d - 1)))))]
        have sphere0 : ‖(K (A ((0,x) : ℝ × Ambient (d - 1)))).1‖ ^ 2 +
            (K (A ((0,x) : ℝ × Ambient (d - 1)))).2 ^ 2 = 1 := by
          rw [← normN, unit1]
          norm_num
        have height : -ε ≤ ⟪e,N (K (A ((0,x) : ℝ × Ambient (d - 1))))⟫_ℝ := by
          have h := heightK _ (unit hx) sphere0
          have eq : ⟪e,N (K (A ((0,x) : ℝ × Ambient (d - 1))))⟫_ℝ =
              (K (A ((0,x) : ℝ × Ambient (d - 1)))).2 := by
            rw [← normalFrame_symm_snd e he, N.symm_apply_apply]
          rw [eq]
          exact h
        have inU : col (0,x) ∈ U := by
          rw [apply]
          exact cap _ unit1 height
        filter_upwards [neg, lim.eventually (openU.mem_nhds inU)] with t out tU
        by_cases ball : N (K (A ((t,x) : ℝ × Ambient (d - 1)))) ∈ closedBall (0 : Ambient d) 1
        · exact removedMem out ball
        · apply H.sub
          apply exterior
          refine ⟨tU,?_⟩
          rintro ⟨b,hb,eq⟩
          rw [apply] at eq
          rw [Θ.injective eq] at hb
          exact ball hb
    exact I.isClosed_image.mem_of_tendsto lim ev
  · intro x hx
    filter_upwards [posK _ (unit hx)] with t ht
    rw [apply]
    exact kept ht
  · intro x hx
    rw [apply]
    exact ⟨_,(cutIff _).mpr (faceK _ (unit hx)),rfl⟩
  · intro x hx
    rw [apply]
    have normx : ‖co.symm x‖ = ‖x‖ := co.symm.norm_map x
    constructor
    · rintro ⟨b,hb,eq⟩
      rw [Θ.injective eq] at hb
      have unit1 : ‖N (K (A ((0,x) : ℝ × Ambient (d - 1))))‖ = 1 := mem_sphere_zero_iff_norm.mp hb
      have sphere0 : ‖(K (A ((0,x) : ℝ × Ambient (d - 1)))).1‖ ^ 2 +
          (K (A ((0,x) : ℝ × Ambient (d - 1)))).2 ^ 2 = 1 := by
        rw [← normN, unit1]
        norm_num
      rw [← normx]
      exact (rimK _ (unit hx)).mp sphere0
    · intro h
      have sphere0 := (rimK _ (unit hx)).mpr (by rw [normx]; exact h)
      refine ⟨_,?_,rfl⟩
      rw [mem_sphere_zero_iff_norm]
      have sq : ‖N (K (A ((0,x) : ℝ × Ambient (d - 1))))‖ ^ 2 = 1 := by
        rw [normN]
        exact sphere0
      nlinarith [norm_nonneg (N (K (A ((0,x) : ℝ × Ambient (d - 1)))))]
  · rintro z ⟨⟨m,hm,rfl⟩,hcl⟩
    have closureΘ : closure (Θ '' (closedBall 0 1 \ cutBall e he c η)) =
        Θ '' closure (closedBall 0 1 \ cutBall e he c η) :=
      (Θ.toHomeomorph.image_closure _).symm
    rw [closureΘ] at hcl
    obtain ⟨m',hm',eq⟩ := hcl
    rw [Θ.injective eq] at hm'
    have hq : N.symm m ∈ cutBody c η := hm
    have sub : N.symm '' (closedBall 0 1 \ cutBall e he c η) ⊆
        unitBody \ cutBody c η := by
      rintro _ ⟨w,⟨hw,hwc⟩,rfl⟩
      refine ⟨?_,hwc⟩
      change ‖(N.symm w).1‖ ^ 2 + (N.symm w).2 ^ 2 ≤ 1
      rw [normalFrame_symm_norm_sq]
      have := mem_closedBall_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    have hclq : N.symm m ∈ closure (unitBody \ cutBody (Y := normalHyperplane e) c η) := by
      apply closure_mono sub
      exact (N.symm.toHomeomorph.image_closure (closedBall 0 1 \ cutBall e he c η)).subset
        ⟨m,hm',rfl⟩
    obtain ⟨x',hx',eqK⟩ := fullK _ hq hclq
    refine ⟨(0,co x'),⟨rfl,?_⟩,?_⟩
    · rw [mem_closedBall_zero_iff, co.norm_map]
      exact mem_closedBall_zero_iff.mp hx'
    · rw [apply, applyA]
      change Θ (N (K ((0,co.symm (co x')) : ℝ × normalHyperplane e))) = Θ m
      rw [co.symm_apply_apply, eqK, N.apply_symm_apply]

end FaceCollar

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.cutBody_transverse,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_cut_exit,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.shearChart,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.contDiffOn_shearChart,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.contDiffOn_shearChart_symm,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_model_collar,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_face_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_face_collar
