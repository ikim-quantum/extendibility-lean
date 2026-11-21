import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChange
import ExtendibilityPaper.SectionNine.ReverseCompletedArmTube

/-! # The indentation of a round ball down to a rounded cut

The model is the product `Y × ℝ` of a Euclidean space with the height
line. The unit body is `‖z‖² + h² ≤ 1`. The rays from its south pole
`(0,-1)` are the fibres of the chart

`κ (y,τ) = (σ y, σ - 1)`, `σ = 2 τ / (1 + ‖y‖²)`,

in which `y` is the stereographic coordinate of the direction and `τ` is
normalized so that the unit sphere is the level `τ = 1`. The height of
`κ (y,τ)` is `σ - 1`.

The cut body at level `-c` with rounding `η` is the part of the unit body
where the smooth maximum of `τ - 1` and of `h + c` is nonpositive. It lies
in the unit body below the height `-c`, it contains the unit body below
the height `-c - η`, and inside the ball of squared radius `1 - 2 η` it is
exactly the half `h ≤ -c`. So its boundary consists of the lower part of
the unit sphere, the flat disk at height `-c`, and a rounding between them
which leaves the sphere tangentially.

Both bodies are transverse to the fibres of `κ`: the first function has
derivative one along a fibre and the height has positive derivative. They
agree off a compact part of the box over the directions of squared
stereographic radius at most `(1+c+η)/(1-c-η)`. The change of flow box
therefore gives a diffeomorphism of the model which maps the unit body
onto the cut body. It moves a point outside the open unit body only if its
height exceeds `-ε` and its squared norm is less than `(1+ρ)²`, for any
prescribed `ε ≥ 4 (c + η)` and `ρ > 0`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmSourceCut
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.SectionNine.ReverseCompletedArm

section Coordinate
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A closed body which in the coordinates of a flow box is the nonpositive
set of a smooth function increasing along the fibres is transverse to the
box. -/
theorem transverseBody_of_coordinate (κ : OpenPartialHomeomorph (Y × ℝ) P)
    (sκ : ContDiffOn ℝ ∞ κ κ.source) (sκ' : ContDiffOn ℝ ∞ κ.symm κ.target)
    {Γ : Set Y} {lo hi : ℝ} (box : Γ ×ˢ Ioo lo hi ⊆ κ.source) {Ω : Set P} (closed : IsClosed Ω)
    (ψ : Y × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (desc : ∀ q ∈ κ.target, (q ∈ Ω ↔ ψ (κ.symm q) ≤ 0))
    (pos : ∀ y ∈ Γ, ∀ τ ∈ Ioo lo hi, ∃ D : ℝ, 0 < D ∧ HasDerivAt (fun s => ψ (y,s)) D τ)
    (inside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, ψ (y,τ) ≤ 0)
    (outside : ∀ y ∈ Γ, ∃ τ ∈ Ioo lo hi, 0 < ψ (y,τ)) : TransverseBody κ Γ lo hi Ω := by
  refine ⟨closed,?_,?_,?_⟩
  · intro y hy τ hτ _
    have hp : ((y,τ) : Y × ℝ) ∈ κ.source := box ⟨hy,hτ⟩
    have ht : κ (y,τ) ∈ κ.target := κ.map_source hp
    have sφ : ContDiffAt ℝ ∞ (fun q => ψ (κ.symm q)) (κ (y,τ)) :=
      hψ.contDiffAt.comp (κ (y,τ)) (sκ'.contDiffAt (κ.open_target.mem_nhds ht))
    refine ⟨fun q => ψ (κ.symm q),sφ,?_,?_⟩
    · filter_upwards [κ.open_target.mem_nhds ht] with q hq
      exact desc q hq
    · obtain ⟨D,Dpos,hD⟩ := pos y hy τ hτ
      have dκ : DifferentiableAt ℝ κ (y,τ) :=
        (sκ.contDiffAt (κ.open_source.mem_nhds hp)).differentiableAt (by simp)
      have dφ : DifferentiableAt ℝ (fun q => ψ (κ.symm q)) (κ (y,τ)) :=
        sφ.differentiableAt (by simp)
      have line : HasDerivAt (fun s : ℝ => ((y,s) : Y × ℝ)) ((0,1) : Y × ℝ) τ :=
        (hasDerivAt_const τ y).prodMk (hasDerivAt_id τ)
      have curve : HasDerivAt (fun s : ℝ => κ (y,s)) (fderiv ℝ κ (y,τ) (0,1)) τ :=
        dκ.hasFDerivAt.comp_hasDerivAt τ line
      have comp := dφ.hasFDerivAt.comp_hasDerivAt τ curve
      have near : ∀ᶠ s in 𝓝 τ, ((y,s) : Y × ℝ) ∈ κ.source :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (κ.open_source.mem_nhds hp)
      have eq : (fun s : ℝ => ψ (y,s)) =ᶠ[𝓝 τ]
          ((fun q => ψ (κ.symm q)) ∘ fun s : ℝ => κ (y,s)) := by
        filter_upwards [near] with s hs
        change ψ (y,s) = ψ (κ.symm (κ (y,s)))
        rw [κ.left_inv hs]
      rw [(comp.congr_of_eventuallyEq eq).unique hD]
      exact Dpos
  · intro y hy
    obtain ⟨τ,hτ,h⟩ := inside y hy
    have hp : ((y,τ) : Y × ℝ) ∈ κ.source := box ⟨hy,hτ⟩
    refine ⟨τ,hτ,(desc _ (κ.map_source hp)).mpr ?_⟩
    rw [κ.left_inv hp]
    exact h
  · intro y hy
    obtain ⟨τ,hτ,h⟩ := outside y hy
    have hp : ((y,τ) : Y × ℝ) ∈ κ.source := box ⟨hy,hτ⟩
    refine ⟨τ,hτ,fun mem => ?_⟩
    have le := (desc _ (κ.map_source hp)).mp mem
    rw [κ.left_inv hp] at le
    exact absurd le (not_le.mpr h)

end Coordinate

section Model
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The stretch of the ray through the south pole in the direction of
stereographic coordinate `p.1`, at the fibre parameter `p.2`. -/
def polarScale (p : Y × ℝ) : ℝ := 2 * p.2 / (1 + ‖p.1‖ ^ 2)

theorem polarScale_denominator_pos (y : Y) : 0 < 1 + ‖y‖ ^ 2 := by positivity

theorem polarScale_pos {p : Y × ℝ} (hp : 0 < p.2) : 0 < polarScale p :=
  div_pos (by linarith) (polarScale_denominator_pos p.1)

theorem contDiff_polarScale : ContDiff ℝ ∞ (polarScale (Y := Y)) :=
  (contDiff_const.mul contDiff_snd).div (contDiff_const.add (contDiff_fst.norm_sq ℝ))
    (fun p => (polarScale_denominator_pos p.1).ne')

/-- The rays from the south pole. -/
def polarMap (p : Y × ℝ) : Y × ℝ := (polarScale p • p.1, polarScale p - 1)

/-- The stereographic direction and the fibre parameter of a point. -/
def polarInverse (q : Y × ℝ) : Y × ℝ :=
  ((1 + q.2)⁻¹ • q.1, (‖q.1‖ ^ 2 + (1 + q.2) ^ 2) / (2 * (1 + q.2)))

theorem contDiff_polarMap : ContDiff ℝ ∞ (polarMap (Y := Y)) :=
  (contDiff_polarScale.smul contDiff_fst).prodMk (contDiff_polarScale.sub contDiff_const)

theorem contDiffOn_polarInverse :
    ContDiffOn ℝ ∞ (polarInverse (Y := Y)) (univ ×ˢ Ioi (-1 : ℝ)) := by
  have ne : ∀ q ∈ (univ : Set Y) ×ˢ Ioi (-1 : ℝ), (1 + q.2) ≠ 0 := by
    rintro q ⟨_,hq⟩
    have : -1 < q.2 := hq
    linarith
  have one : ContDiffOn ℝ ∞ (fun q : Y × ℝ => 1 + q.2) (univ ×ˢ Ioi (-1 : ℝ)) :=
    (contDiff_const.add contDiff_snd).contDiffOn
  refine ((one.inv ne).smul contDiff_fst.contDiffOn).prodMk ?_
  refine ContDiffOn.div ((contDiff_fst.norm_sq ℝ).contDiffOn.add (one.pow 2))
    (contDiffOn_const.mul one) (fun q hq => mul_ne_zero two_ne_zero (ne q hq))

theorem polarInverse_polarMap {p : Y × ℝ} (hp : 0 < p.2) : polarInverse (polarMap p) = p := by
  have hσ := polarScale_pos hp
  have hd := polarScale_denominator_pos p.1
  have hdef : polarScale p * (1 + ‖p.1‖ ^ 2) = 2 * p.2 := by
    unfold polarScale
    field_simp
  apply Prod.ext
  · change (1 + (polarScale p - 1))⁻¹ • (polarScale p • p.1) = p.1
    rw [show 1 + (polarScale p - 1) = polarScale p by ring, smul_smul, inv_mul_cancel₀ hσ.ne',
      one_smul]
  · change (‖polarScale p • p.1‖ ^ 2 + (1 + (polarScale p - 1)) ^ 2) /
      (2 * (1 + (polarScale p - 1))) = p.2
    rw [show 1 + (polarScale p - 1) = polarScale p by ring, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, div_eq_iff (by positivity)]
    nlinarith

theorem polarScale_polarInverse {q : Y × ℝ} (hq : -1 < q.2) :
    polarScale (polarInverse q) = 1 + q.2 := by
  have hs : 0 < 1 + q.2 := by linarith
  change 2 * ((‖q.1‖ ^ 2 + (1 + q.2) ^ 2) / (2 * (1 + q.2))) / (1 + ‖(1 + q.2)⁻¹ • q.1‖ ^ 2) =
    1 + q.2
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hd : 0 < 1 + ((1 + q.2)⁻¹) ^ 2 * ‖q.1‖ ^ 2 := by positivity
  rw [div_eq_iff hd.ne']
  field_simp
  ring

theorem polarMap_polarInverse {q : Y × ℝ} (hq : -1 < q.2) : polarMap (polarInverse q) = q := by
  have hs : 0 < 1 + q.2 := by linarith
  have hσ := polarScale_polarInverse hq
  apply Prod.ext
  · change polarScale (polarInverse q) • ((1 + q.2)⁻¹ • q.1) = q.1
    rw [hσ, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · change polarScale (polarInverse q) - 1 = q.2
    rw [hσ]
    ring

/-- The chart of the rays from the south pole, between the upper half of
the product and the part of the model above the height `-1`. -/
def polarChart : OpenPartialHomeomorph (Y × ℝ) (Y × ℝ) where
  toFun := polarMap
  invFun := polarInverse
  source := univ ×ˢ Ioi (0 : ℝ)
  target := univ ×ˢ Ioi (-1 : ℝ)
  map_source' := fun p hp => by
    have h := polarScale_pos (show (0 : ℝ) < p.2 from hp.2)
    refine ⟨mem_univ _,?_⟩
    change (-1 : ℝ) < polarScale p - 1
    linarith
  map_target' := fun q hq => by
    have h : (-1 : ℝ) < q.2 := hq.2
    refine ⟨mem_univ _,?_⟩
    change (0 : ℝ) < (‖q.1‖ ^ 2 + (1 + q.2) ^ 2) / (2 * (1 + q.2))
    have hs : 0 < 1 + q.2 := by linarith
    positivity
  left_inv' := fun p hp => polarInverse_polarMap hp.2
  right_inv' := fun q hq => polarMap_polarInverse hq.2
  open_source := isOpen_univ.prod isOpen_Ioi
  open_target := isOpen_univ.prod isOpen_Ioi
  continuousOn_toFun := contDiff_polarMap.continuous.continuousOn
  continuousOn_invFun := contDiffOn_polarInverse.continuousOn

@[simp] theorem polarChart_apply (p : Y × ℝ) : polarChart p = polarMap p := rfl
@[simp] theorem polarChart_symm_apply (q : Y × ℝ) : polarChart.symm q = polarInverse q := rfl
theorem polarChart_source : (polarChart (Y := Y)).source = univ ×ˢ Ioi (0 : ℝ) := rfl
theorem polarChart_target : (polarChart (Y := Y)).target = univ ×ˢ Ioi (-1 : ℝ) := rfl

/-- The squared norm along a ray. The unit sphere is the level one of the
fibre parameter. -/
theorem polarMap_norm_sq (p : Y × ℝ) :
    ‖(polarMap p).1‖ ^ 2 + (polarMap p).2 ^ 2 = 1 + 2 * polarScale p * (p.2 - 1) := by
  have hd := polarScale_denominator_pos p.1
  have hdef : polarScale p * (1 + ‖p.1‖ ^ 2) = 2 * p.2 := by
    unfold polarScale
    field_simp
  change ‖polarScale p • p.1‖ ^ 2 + (polarScale p - 1) ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith

/-- The unit body of the model. -/
def unitBody : Set (Y × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1}

theorem isClosed_unitBody : IsClosed (unitBody (Y := Y)) :=
  isClosed_le (((continuous_norm.comp continuous_fst).pow 2).add (continuous_snd.pow 2))
    continuous_const

/-- Above the height `-1` the unit body is the part of the rays up to the
fibre parameter one. -/
theorem mem_unitBody_iff {q : Y × ℝ} (hq : -1 < q.2) :
    q ∈ unitBody ↔ (polarInverse q).2 - 1 ≤ 0 := by
  have hs : 0 < 1 + q.2 := by linarith
  change ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 ↔ (‖q.1‖ ^ 2 + (1 + q.2) ^ 2) / (2 * (1 + q.2)) - 1 ≤ 0
  rw [sub_nonpos, div_le_one (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The defining function of the cut body in the coordinates of the rays. -/
def cutFun (c η : ℝ) (p : Y × ℝ) : ℝ := smoothMaximum η (p.2 - 1) (polarScale p - 1 + c)

theorem contDiff_cutFun (c η : ℝ) : ContDiff ℝ ∞ (cutFun (Y := Y) c η) :=
  (smoothMaximum_contDiff η).comp
    ((contDiff_snd.sub contDiff_const).prodMk
      ((contDiff_polarScale.sub contDiff_const).add contDiff_const))

/-- The unit body cut at the height `-c`, with the corner rounded at the
scale `η`. -/
def cutBody (c η : ℝ) : Set (Y × ℝ) :=
  {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 ∧ (q.2 ≤ -c - η ∨ cutFun c η (polarInverse q) ≤ 0)}

theorem cutBody_subset_unitBody (c η : ℝ) : cutBody (Y := Y) c η ⊆ unitBody := fun _ h => h.1

/-- The unit body below the height `-c - η` belongs to the cut body. -/
theorem mem_cutBody_of_low {c η : ℝ} {q : Y × ℝ} (hq : q ∈ unitBody) (low : q.2 ≤ -c - η) :
    q ∈ cutBody c η := ⟨hq,Or.inl low⟩

/-- Above the height `-1` the cut body is the nonpositive set of its
defining function. -/
theorem mem_cutBody_iff {c η : ℝ} (hη : 0 < η) {q : Y × ℝ} (hq : -1 < q.2) :
    q ∈ cutBody c η ↔ cutFun c η (polarInverse q) ≤ 0 := by
  have hσ := polarScale_polarInverse hq
  constructor
  · rintro ⟨hb,low | h⟩
    · have ha := (mem_unitBody_iff hq).mp hb
      change smoothMaximum η ((polarInverse q).2 - 1) (polarScale (polarInverse q) - 1 + c) ≤ 0
      rw [hσ]
      exact smoothMaximum_nonpos hη ha (by linarith) (by linarith)
    · exact h
  · intro h
    have hmax := max_le_smoothMaximum hη ((polarInverse q).2 - 1)
      (polarScale (polarInverse q) - 1 + c)
    refine ⟨(mem_unitBody_iff hq).mpr ((le_max_left _ _).trans (hmax.trans h)),Or.inr h⟩

/-- The cut body lies below the height `-c`. -/
theorem cutBody_height {c η : ℝ} (hη : 0 < η) (hc : c ≤ 1) {q : Y × ℝ} (hq : q ∈ cutBody c η) :
    q.2 ≤ -c := by
  rcases hq.2 with low | h
  · linarith
  · by_cases hs : -1 < q.2
    · have hmax := max_le_smoothMaximum hη ((polarInverse q).2 - 1)
        (polarScale (polarInverse q) - 1 + c)
      have hb := (le_max_right _ _).trans (hmax.trans h)
      rw [polarScale_polarInverse hs] at hb
      linarith
    · linarith [not_lt.mp hs]

/-- The flat part. Inside the ball of squared radius `1 - 2 η` every point
at height at most `-c` belongs to the cut body. -/
theorem mem_cutBody_of_flat {c η : ℝ} (hη : 0 < η) (hc : 0 ≤ c) {q : Y × ℝ}
    (small : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 - 2 * η) (low : q.2 ≤ -c) : q ∈ cutBody c η := by
  have hb : q ∈ unitBody := by
    change ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1
    linarith
  by_cases hs : -1 < q.2
  · apply (mem_cutBody_iff hη hs).mpr
    have hs0 : 0 < 1 + q.2 := by linarith
    change smoothMaximum η ((polarInverse q).2 - 1) (polarScale (polarInverse q) - 1 + c) ≤ 0
    rw [polarScale_polarInverse hs]
    have ha : (polarInverse q).2 - 1 ≤ -η := by
      change (‖q.1‖ ^ 2 + (1 + q.2) ^ 2) / (2 * (1 + q.2)) - 1 ≤ -η
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith
    exact smoothMaximum_nonpos hη (by linarith) (by linarith) (by linarith)
  · have h1 : q.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖q.1‖]
    have h2 : q.2 ≤ -1 := not_lt.mp hs
    have h3 : (1 : ℝ) ≤ q.2 ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖q.1‖]

/-- Inside the ball of squared radius `1 - 2 η` the cut body is exactly the
half below the height `-c`. -/
theorem mem_cutBody_flat_iff {c η : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (hc1 : c ≤ 1) {q : Y × ℝ}
    (small : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 - 2 * η) : q ∈ cutBody c η ↔ q.2 ≤ -c :=
  ⟨cutBody_height hη hc1,mem_cutBody_of_flat hη hc small⟩

theorem isClosed_cutBody {c η : ℝ} (hθ : c + η < 1) : IsClosed (cutBody (Y := Y) c η) := by
  have split : cutBody (Y := Y) c η =
      (unitBody ∩ {q | q.2 ≤ -c - η}) ∪
        (unitBody ∩ ({q : Y × ℝ | -c - η ≤ q.2} ∩ (fun q => cutFun c η (polarInverse q)) ⁻¹' Iic 0)) := by
    ext q
    constructor
    · rintro ⟨hb,low | h⟩
      · exact Or.inl ⟨hb,low⟩
      · rcases le_total q.2 (-c - η) with l | l
        · exact Or.inl ⟨hb,l⟩
        · exact Or.inr ⟨hb,l,h⟩
    · rintro (⟨hb,low⟩ | ⟨hb,_,h⟩)
      · exact ⟨hb,Or.inl low⟩
      · exact ⟨hb,Or.inr h⟩
  rw [split]
  have closedHalf : IsClosed {q : Y × ℝ | -c - η ≤ q.2} := isClosed_le continuous_const continuous_snd
  have cont : ContinuousOn (fun q : Y × ℝ => cutFun c η (polarInverse q)) {q : Y × ℝ | -c - η ≤ q.2} := by
    apply (contDiff_cutFun c η).continuous.comp_continuousOn
    apply contDiffOn_polarInverse.continuousOn.mono
    intro q hq
    have : -c - η ≤ q.2 := hq
    exact ⟨mem_univ _,show (-1 : ℝ) < q.2 by linarith⟩
  exact (isClosed_unitBody.inter (isClosed_le continuous_snd continuous_const)).union
    (isClosed_unitBody.inter (cont.preimage_isClosed_of_isClosed closedHalf isClosed_Iic))

/-- The derivative of the defining function of the cut body along a fibre
is positive. -/
theorem cutFun_fibre_derivative {c η : ℝ} (hη : 0 < η) (y : Y) (τ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (fun s : ℝ => cutFun c η ((y,s) : Y × ℝ)) D τ := by
  have hd := polarScale_denominator_pos y
  set g : ℝ := 2 / (1 + ‖y‖ ^ 2) with hg
  have gpos : 0 < g := div_pos two_pos hd
  have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 τ := (hasDerivAt_id τ).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => polarScale ((y,s) : Y × ℝ) - 1 + c) g τ := by
    have h := ((((hasDerivAt_id τ).const_mul 2).div_const (1 + ‖y‖ ^ 2)).sub_const 1).add_const c
    have e : (2 * 1 : ℝ) / (1 + ‖y‖ ^ 2) = g := by rw [mul_one]
    rw [e] at h
    exact h
  have pair : HasDerivAt (fun s : ℝ => ((s - 1,polarScale ((y,s) : Y × ℝ) - 1 + c) : ℝ × ℝ))
      ((1,g) : ℝ × ℝ) τ := h1.prodMk h2
  have comp := (smoothMaximum_hasFDerivAt η (τ - 1,polarScale ((y,τ) : Y × ℝ) - 1 + c)).comp_hasDerivAt
    τ pair
  obtain ⟨l0,_,r0,_,sum⟩ := smoothMaximum_weights hη (τ - 1) (polarScale ((y,τ) : Y × ℝ) - 1 + c)
  set lw := smoothMaximumLeftWeight η (τ - 1) (polarScale ((y,τ) : Y × ℝ) - 1 + c)
  set rw' := smoothMaximumRightWeight η (τ - 1) (polarScale ((y,τ) : Y × ℝ) - 1 + c)
  refine ⟨lw * 1 + rw' * g,?_,?_⟩
  · rcases l0.eq_or_lt with z | p
    · have : rw' = 1 := by linarith
      rw [← z, this]
      linarith
    · have := mul_nonneg r0 gpos.le
      linarith
  · have e : (lw • ContinuousLinearMap.fst ℝ ℝ ℝ + rw' • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1,g) : ℝ × ℝ) = lw * 1 + rw' * g := by
      simp [smul_eq_mul]
    rw [e] at comp
    exact comp

end Model

section Indentation
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The indentation of the unit body. For `4 (c + η) ≤ ε ≤ 1/2` and
`ρ > 0` a diffeomorphism of the model maps the unit body onto the cut body
at the level `-c` with rounding `η`. A point outside the open unit body is
moved only if its height exceeds `-ε` and its squared norm is less than
`(1+ρ)²`. -/
theorem exists_cut_indentation {ε ρ c η : ℝ} (hε2 : ε ≤ 1 / 2) (hρ : 0 < ρ)
    (hc : 0 < c) (hη : 0 < η) (hθ : c + η ≤ ε / 4) :
    ∃ H : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ), H '' unitBody = cutBody c η ∧
      ∀ p : Y × ℝ, 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 →
        ((1 + ρ) ^ 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 ∨ p.2 ≤ -ε) → H p = p := by
  obtain ⟨θ,hθdef⟩ : ∃ θ : ℝ, θ = c + η := ⟨_,rfl⟩
  have θpos : 0 < θ := by linarith
  have θsmall : θ ≤ 1 / 8 := by linarith
  obtain ⟨ν,hνdef⟩ : ∃ ν : ℝ, ν = min 1 (ρ / 4) := ⟨_,rfl⟩
  have νpos : 0 < ν := by
    rw [hνdef]
    exact lt_min one_pos (by positivity)
  have ν1 : ν ≤ 1 := hνdef ▸ min_le_left _ _
  have νρ : ν ≤ ρ / 4 := hνdef ▸ min_le_right _ _
  let κ : OpenPartialHomeomorph (Y × ℝ) (Y × ℝ) := polarChart
  let Γ : Set Y := {y | ‖y‖ ^ 2 < (1 + ε) / (1 - ε)}
  let C : Set Y := {y | ‖y‖ ^ 2 ≤ (1 + θ) / (1 - θ)}
  have openΓ : IsOpen Γ := isOpen_lt (continuous_norm.pow 2) continuous_const
  have ratio : (1 + θ) / (1 - θ) < (1 + ε) / (1 - ε) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have subC : C ⊆ Γ := fun y hy => lt_of_le_of_lt hy ratio
  have compactC : IsCompact C := by
    apply (isCompact_closedBall (0 : Y) 2).of_isClosed_subset
      (isClosed_le (continuous_norm.pow 2) continuous_const)
    intro y hy
    have h1 : ‖y‖ ^ 2 ≤ (1 + θ) / (1 - θ) := hy
    have h2 : (1 + θ) / (1 - θ) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg y]
  have sκ : ContDiffOn ℝ ∞ κ κ.source := contDiff_polarMap.contDiffOn
  have sκ' : ContDiffOn ℝ ∞ κ.symm κ.target := contDiffOn_polarInverse
  have lo0 : (0 : ℝ) < (1 - θ) / 4 := by linarith
  have box : Γ ×ˢ Ioo ((1 - θ) / 4) (1 + ν) ⊆ κ.source := by
    rintro p ⟨_,hp⟩
    exact ⟨mem_univ _,show (0 : ℝ) < p.2 from lo0.trans hp.1⟩
  have B : TransverseBody κ Γ ((1 - θ) / 4) (1 + ν) (unitBody (Y := Y)) := by
    apply transverseBody_of_coordinate κ sκ sκ' box isClosed_unitBody (fun p => p.2 - 1)
      (contDiff_snd.sub contDiff_const)
    · intro q hq
      exact mem_unitBody_iff hq.2
    · intro y _ τ _
      exact ⟨1,one_pos,(hasDerivAt_id τ).sub_const 1⟩
    · intro y _
      exact ⟨1,⟨by linarith,by linarith⟩,by norm_num⟩
    · intro y _
      exact ⟨1 + ν / 2,⟨by linarith,by linarith⟩,
        show (0 : ℝ) < (1 + ν / 2) - 1 by linarith⟩
  have B' : TransverseBody κ Γ ((1 - θ) / 4) (1 + ν) (cutBody (Y := Y) c η) := by
    apply transverseBody_of_coordinate κ sκ sκ' box (isClosed_cutBody (by linarith)) (cutFun c η)
      (contDiff_cutFun c η)
    · intro q hq
      exact mem_cutBody_iff hη hq.2
    · intro y _ τ _
      exact cutFun_fibre_derivative hη y τ
    · intro y _
      refine ⟨(1 - θ) / 2,⟨by linarith,by linarith⟩,?_⟩
      have hd := polarScale_denominator_pos y
      have hs : polarScale ((y,(1 - θ) / 2) : Y × ℝ) ≤ 1 - θ := by
        change 2 * ((1 - θ) / 2) / (1 + ‖y‖ ^ 2) ≤ 1 - θ
        rw [div_le_iff₀ hd]
        nlinarith [sq_nonneg ‖y‖]
      have a1 : (1 - θ) / 2 - 1 ≤ 0 := by linarith
      have a2 : polarScale ((y,(1 - θ) / 2) : Y × ℝ) - 1 + c ≤ 0 := by linarith
      have a3 : (1 - θ) / 2 - 1 + (polarScale ((y,(1 - θ) / 2) : Y × ℝ) - 1 + c) + η ≤ 0 := by
        linarith
      exact smoothMaximum_nonpos hη a1 a2 a3
    · intro y _
      refine ⟨1 + ν / 2,⟨by linarith,by linarith⟩,?_⟩
      have hmax := max_le_smoothMaximum hη ((1 + ν / 2) - 1)
        (polarScale ((y,1 + ν / 2) : Y × ℝ) - 1 + c)
      have : (0 : ℝ) < (1 + ν / 2) - 1 := by linarith
      exact this.trans_le ((le_max_left _ _).trans hmax)
  have agree : ∀ p, p ∉ κ '' (C ×ˢ Icc ((1 - θ) / 2) 1) →
      (p ∈ unitBody (Y := Y) ↔ p ∈ cutBody c η) := by
    intro p hp
    refine ⟨fun hb => ?_,fun h => h.1⟩
    by_contra hn
    apply hp
    have high : -c - η < p.2 := by
      by_contra h
      exact hn ⟨hb,Or.inl (not_lt.mp h)⟩
    have hs : 0 < 1 + p.2 := by linarith
    have hs' : 1 - θ < 1 + p.2 := by linarith
    have ball : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := hb
    refine ⟨polarInverse p,⟨?_,?_,?_⟩,polarMap_polarInverse (by linarith)⟩
    · change ‖(1 + p.2)⁻¹ • p.1‖ ^ 2 ≤ (1 + θ) / (1 - θ)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, le_div_iff₀ (by linarith), inv_pow,
        mul_assoc, inv_mul_le_iff₀ (by positivity)]
      nlinarith
    · change (1 - θ) / 2 ≤ (‖p.1‖ ^ 2 + (1 + p.2) ^ 2) / (2 * (1 + p.2))
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖p.1‖]
    · have := (mem_unitBody_iff (show -1 < p.2 by linarith)).mp hb
      linarith
  obtain ⟨H,K,_,subK,fix,_,image⟩ := exists_flow_box_change κ sκ sκ' openΓ box B B' compactC subC
    (show (1 - θ) / 4 < (1 - θ) / 2 by linarith) (show (1 : ℝ) < 1 + ν by linarith) agree
  refine ⟨H,image,fun p out far => fix p fun hpK => ?_⟩
  obtain ⟨⟨y,τ⟩,⟨hy,hτ⟩,rfl⟩ := subK hpK
  have hyΓ : ‖y‖ ^ 2 < (1 + ε) / (1 - ε) := hy
  have hτ1 : (1 - θ) / 4 < τ := hτ.1
  have hτ2 : τ < 1 + ν := hτ.2
  have τpos : 0 < τ := lo0.trans hτ1
  have hd := polarScale_denominator_pos y
  have σpos : 0 < polarScale ((y,τ) : Y × ℝ) := polarScale_pos τpos
  have σle : polarScale ((y,τ) : Y × ℝ) ≤ 2 * τ := by
    change 2 * τ / (1 + ‖y‖ ^ 2) ≤ 2 * τ
    rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg ‖y‖]
  have norm := polarMap_norm_sq ((y,τ) : Y × ℝ)
  change 1 ≤ ‖(polarMap ((y,τ) : Y × ℝ)).1‖ ^ 2 + (polarMap ((y,τ) : Y × ℝ)).2 ^ 2 at out
  change (1 + ρ) ^ 2 ≤ ‖(polarMap ((y,τ) : Y × ℝ)).1‖ ^ 2 + (polarMap ((y,τ) : Y × ℝ)).2 ^ 2 ∨
    (polarMap ((y,τ) : Y × ℝ)).2 ≤ -ε at far
  rw [norm] at out far
  have τge : 1 ≤ τ := by
    by_contra h
    have : τ - 1 < 0 := by linarith [not_le.mp h]
    nlinarith
  rcases far with big | low
  · have h1 : polarScale ((y,τ) : Y × ℝ) * (τ - 1) ≤ 4 * ν := by
      have a1 : polarScale ((y,τ) : Y × ℝ) ≤ 4 := by linarith
      have a2 : τ - 1 ≤ ν := by linarith
      have a3 : 0 ≤ τ - 1 := by linarith
      nlinarith
    nlinarith
  · have low' : polarScale ((y,τ) : Y × ℝ) - 1 ≤ -ε := low
    have hge : (1 - ε) < polarScale ((y,τ) : Y × ℝ) := by
      change 1 - ε < 2 * τ / (1 + ‖y‖ ^ 2)
      rw [lt_div_iff₀ hd]
      have hε1 : 0 < 1 - ε := by linarith
      have h2 : (1 - ε) * ‖y‖ ^ 2 < 1 + ε := by
        have := (lt_div_iff₀ hε1).mp hyΓ
        linarith
      nlinarith
    linarith

end Indentation

end ExtendibilityPaper.SectionNine.ReverseArmSourceCut

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.transverseBody_of_coordinate,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.polarChart,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.mem_cutBody_iff,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.cutBody_height,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.mem_cutBody_flat_iff,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.isClosed_cutBody,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.cutFun_fibre_derivative,
      ``ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_cut_indentation] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmSourceCut.exists_cut_indentation
