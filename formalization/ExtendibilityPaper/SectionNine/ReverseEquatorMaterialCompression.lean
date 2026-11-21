import ExtendibilityPaper.SectionNine.ReverseArmSourceCutHole

/-! # The compression of the upper part of a round ball to its cap

The model is the product `Y × ℝ` with the unit body `‖z‖² + h² ≤ 1` and the
chart `κ` of the rays from the south pole, in which the unit sphere is the
level `τ = 1` of the fibre parameter.

For `0 < δ ≤ c ≤ 1/2` two closed bodies are transverse to the rays over the
directions of squared stereographic radius less than `(1+c)/(1-c)`. The
first is the half space `h ≤ -c`. The second is the smooth union of that
half space with the part `τ ≤ 1 - δ` of the rays, rounded at the scale
`δ/3`. They agree off a compact part of the box over the fibre interval
`[(1-c)/2, 1 - δ/2]`. The change of flow box is a diffeomorphism of the
model which maps the first body onto the second and is the identity off a
compact subset of the open unit body.

Hence it preserves the unit body, and it maps every point of the unit body
above the height `-c` to a point of the unit body above the height `-c`
whose fibre parameter exceeds `1 - δ`. The same statement holds in a
Euclidean space about a pole `e`, through the orthogonal frame of the
pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseEquatorMaterial
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.SectionNine.ReverseCompletedArm
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut

section Minimum

/-- The smooth minimum is at most its first argument. -/
theorem smoothMinimum_le_left {η : ℝ} (hη : 0 < η) (A B : ℝ) :
    -smoothMaximum η (-A) (-B) ≤ A := by
  have h1 := max_le_smoothMaximum hη (-A) (-B)
  have h2 := le_max_left (-A) (-B)
  linarith

/-- The smooth minimum is at most its second argument. -/
theorem smoothMinimum_le_right {η : ℝ} (hη : 0 < η) (A B : ℝ) :
    -smoothMaximum η (-A) (-B) ≤ B := by
  have h1 := max_le_smoothMaximum hη (-A) (-B)
  have h2 := le_max_right (-A) (-B)
  linarith

/-- If the smooth minimum of `A` and of a positive number is nonpositive,
then `A` is at most three halves of the scale. -/
theorem le_of_smoothMinimum_nonpos {η A B : ℝ} (hη : 0 < η)
    (h : -smoothMaximum η (-A) (-B) ≤ 0) (hB : 0 < B) : A ≤ 3 * η / 2 := by
  rcases le_or_gt η (B - A) with h1 | h1
  · have e := smoothMaximum_eq_left hη (a := -A) (b := -B) (by linarith)
    rw [e] at h
    linarith
  · rcases le_or_gt η (A - B) with h2 | h2
    · have e := smoothMaximum_eq_right hη (a := -A) (b := -B) (by linarith)
      rw [e] at h
      linarith
    · have up := smoothMaximum_le_max_add hη (-A) (-B)
      rcases le_total A B with ab | ba
      · rw [max_eq_left (by linarith : -B ≤ -A)] at up
        linarith
      · rw [max_eq_right (by linarith : -A ≤ -B)] at up
        linarith

end Minimum

section Model
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The defining function of the compressed body in the coordinates of the
rays: the smooth minimum of `τ - (1 - δ)` and of `h + c`. -/
def compFun (c δ : ℝ) (p : Y × ℝ) : ℝ :=
  -smoothMaximum (δ / 3) (-(p.2 - (1 - δ))) (-(polarScale p - 1 + c))

theorem contDiff_compFun (c δ : ℝ) : ContDiff ℝ ∞ (compFun (Y := Y) c δ) :=
  ((smoothMaximum_contDiff (δ / 3)).comp
    ((contDiff_snd.sub contDiff_const).neg.prodMk
      ((contDiff_polarScale.sub contDiff_const).add contDiff_const).neg)).neg

/-- The half space below the height `-c` together with the part of the
rays from the south pole up to the fibre parameter `1 - δ`, with the
corner between them rounded at the scale `δ/3`. -/
def compBody (c δ : ℝ) : Set (Y × ℝ) :=
  {q | q.2 ≤ -c ∨ (-1 < q.2 ∧ compFun c δ (polarInverse q) ≤ 0)}

/-- Above the height `-1` the compressed body is the nonpositive set of its
defining function. -/
theorem mem_compBody_iff {c δ : ℝ} (hδ : 0 < δ) {q : Y × ℝ} (hq : -1 < q.2) :
    q ∈ compBody c δ ↔ compFun c δ (polarInverse q) ≤ 0 := by
  have hη : 0 < δ / 3 := by positivity
  constructor
  · rintro (low | ⟨_,h⟩)
    · have hσ := polarScale_polarInverse hq
      have hb := smoothMinimum_le_right hη ((polarInverse q).2 - (1 - δ))
        (polarScale (polarInverse q) - 1 + c)
      change -smoothMaximum (δ / 3) (-((polarInverse q).2 - (1 - δ)))
        (-(polarScale (polarInverse q) - 1 + c)) ≤ 0
      rw [hσ] at hb ⊢
      linarith
    · exact h
  · intro h
    exact Or.inr ⟨hq,h⟩

theorem isClosed_compBody {c δ : ℝ} (hc : c < 1) : IsClosed (compBody (Y := Y) c δ) := by
  have split : compBody (Y := Y) c δ =
      {q : Y × ℝ | q.2 ≤ -c} ∪
        ({q : Y × ℝ | -c ≤ q.2} ∩ (fun q => compFun c δ (polarInverse q)) ⁻¹' Iic 0) := by
    ext q
    constructor
    · rintro (low | ⟨hq,h⟩)
      · exact Or.inl low
      · rcases le_total q.2 (-c) with l | l
        · exact Or.inl l
        · exact Or.inr ⟨l,h⟩
    · rintro (low | ⟨l,h⟩)
      · exact Or.inl low
      · have l' : -c ≤ q.2 := l
        exact Or.inr ⟨by linarith,h⟩
  rw [split]
  have closedHalf : IsClosed {q : Y × ℝ | -c ≤ q.2} := isClosed_le continuous_const continuous_snd
  have cont : ContinuousOn (fun q : Y × ℝ => compFun c δ (polarInverse q))
      {q : Y × ℝ | -c ≤ q.2} := by
    apply (contDiff_compFun c δ).continuous.comp_continuousOn
    apply contDiffOn_polarInverse.continuousOn.mono
    intro q hq
    have : -c ≤ q.2 := hq
    exact ⟨mem_univ _,show (-1 : ℝ) < q.2 by linarith⟩
  exact (isClosed_le continuous_snd continuous_const).union
    (cont.preimage_isClosed_of_isClosed closedHalf isClosed_Iic)

/-- The derivative of the defining function of the compressed body along a
fibre is positive. -/
theorem compFun_fibre_derivative {c δ : ℝ} (hδ : 0 < δ) (y : Y) (τ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (fun s : ℝ => compFun c δ ((y,s) : Y × ℝ)) D τ := by
  have hη : 0 < δ / 3 := by positivity
  have hd := polarScale_denominator_pos y
  set g : ℝ := 2 / (1 + ‖y‖ ^ 2) with hg
  have gpos : 0 < g := div_pos two_pos hd
  have h1 : HasDerivAt (fun s : ℝ => -(s - (1 - δ))) (-1) τ :=
    ((hasDerivAt_id τ).sub_const (1 - δ)).neg
  have h2 : HasDerivAt (fun s : ℝ => -(polarScale ((y,s) : Y × ℝ) - 1 + c)) (-g) τ := by
    have h := ((((hasDerivAt_id τ).const_mul 2).div_const (1 + ‖y‖ ^ 2)).sub_const 1).add_const c
    have e : (2 * 1 : ℝ) / (1 + ‖y‖ ^ 2) = g := by rw [mul_one]
    rw [e] at h
    exact h.neg
  have pair : HasDerivAt
      (fun s : ℝ => ((-(s - (1 - δ)),-(polarScale ((y,s) : Y × ℝ) - 1 + c)) : ℝ × ℝ))
      ((-1,-g) : ℝ × ℝ) τ := h1.prodMk h2
  have comp := (smoothMaximum_hasFDerivAt (δ / 3)
    (-(τ - (1 - δ)),-(polarScale ((y,τ) : Y × ℝ) - 1 + c))).comp_hasDerivAt τ pair
  obtain ⟨l0,_,r0,_,sum⟩ := smoothMaximum_weights hη (-(τ - (1 - δ)))
    (-(polarScale ((y,τ) : Y × ℝ) - 1 + c))
  set lw := smoothMaximumLeftWeight (δ / 3) (-(τ - (1 - δ)))
    (-(polarScale ((y,τ) : Y × ℝ) - 1 + c))
  set rw' := smoothMaximumRightWeight (δ / 3) (-(τ - (1 - δ)))
    (-(polarScale ((y,τ) : Y × ℝ) - 1 + c))
  refine ⟨lw * 1 + rw' * g,?_,?_⟩
  · rcases l0.eq_or_lt with z | p
    · have : rw' = 1 := by linarith
      rw [← z, this]
      linarith
    · have := mul_nonneg r0 gpos.le
      linarith
  · have e : (lw • ContinuousLinearMap.fst ℝ ℝ ℝ + rw' • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-1,-g) : ℝ × ℝ) = -(lw * 1 + rw' * g) := by
      simp [smul_eq_mul]
      ring
    rw [e] at comp
    have neg := comp.neg
    rw [neg_neg] at neg
    exact neg

end Model

section Compression
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The compression of the unit body. For `0 < δ ≤ c ≤ 1/2` a
diffeomorphism of the model is the identity off the open unit body and maps
every point of the unit body above the height `-c` to a point of the unit
body above the height `-c` whose fibre parameter along the rays from the
south pole exceeds `1 - δ`. -/
theorem exists_cap_compression {c δ : ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hδ : 0 < δ)
    (hδc : δ ≤ c) :
    ∃ H : (Y × ℝ) ≃ₘ[ℝ] (Y × ℝ),
      (∀ p : Y × ℝ, 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 → H p = p) ∧
      ∀ p : Y × ℝ, p ∈ unitBody → -c < p.2 →
        H p ∈ unitBody ∧ -c < (H p).2 ∧ 1 - δ < (polarInverse (H p)).2 := by
  have hη : 0 < δ / 3 := by positivity
  have c1 : 0 < 1 - c := by linarith
  let κ : OpenPartialHomeomorph (Y × ℝ) (Y × ℝ) := polarChart
  let Γ : Set Y := {y | ‖y‖ ^ 2 < (1 + c) / (1 - c)}
  let C : Set Y := {y | ‖y‖ ^ 2 ≤ (1 + c - δ) / (1 - c)}
  let Ω : Set (Y × ℝ) := {q | q.2 ≤ -c}
  have openΓ : IsOpen Γ := isOpen_lt (continuous_norm.pow 2) continuous_const
  have ratio : (1 + c - δ) / (1 - c) < (1 + c) / (1 - c) :=
    div_lt_div_of_pos_right (by linarith) c1
  have subC : C ⊆ Γ := fun y hy => lt_of_le_of_lt hy ratio
  have compactC : IsCompact C := by
    apply (isCompact_closedBall (0 : Y) 2).of_isClosed_subset
      (isClosed_le (continuous_norm.pow 2) continuous_const)
    intro y hy
    have h1 : ‖y‖ ^ 2 ≤ (1 + c - δ) / (1 - c) := hy
    have h2 : (1 + c - δ) / (1 - c) ≤ 4 := by
      rw [div_le_iff₀ c1]
      linarith
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg y]
  have sκ : ContDiffOn ℝ ∞ κ κ.source := contDiff_polarMap.contDiffOn
  have sκ' : ContDiffOn ℝ ∞ κ.symm κ.target := contDiffOn_polarInverse
  have lo0 : (0 : ℝ) < (1 - c) / 4 := by linarith
  have box : Γ ×ˢ Ioo ((1 - c) / 4) 1 ⊆ κ.source := by
    rintro p ⟨_,hp⟩
    exact ⟨mem_univ _,show (0 : ℝ) < p.2 from lo0.trans hp.1⟩
  have gammaBound : ∀ y ∈ Γ, (1 - c) * (1 + ‖y‖ ^ 2) < 2 := by
    intro y hy
    have h : ‖y‖ ^ 2 < (1 + c) / (1 - c) := hy
    have := (lt_div_iff₀ c1).mp h
    nlinarith
  have B : TransverseBody κ Γ ((1 - c) / 4) 1 Ω := by
    apply transverseBody_of_coordinate κ sκ sκ' box
      (isClosed_le continuous_snd continuous_const) (fun p => polarScale p - 1 + c)
      ((contDiff_polarScale.sub contDiff_const).add contDiff_const)
    · intro q hq
      have hσ := polarScale_polarInverse (show (-1 : ℝ) < q.2 from hq.2)
      change q.2 ≤ -c ↔ polarScale (polarInverse q) - 1 + c ≤ 0
      rw [hσ]
      constructor <;> intro h <;> linarith
    · intro y _ τ _
      have hd := polarScale_denominator_pos y
      refine ⟨2 / (1 + ‖y‖ ^ 2),div_pos two_pos hd,?_⟩
      have h := ((((hasDerivAt_id τ).const_mul 2).div_const (1 + ‖y‖ ^ 2)).sub_const 1).add_const c
      have e : (2 * 1 : ℝ) / (1 + ‖y‖ ^ 2) = 2 / (1 + ‖y‖ ^ 2) := by rw [mul_one]
      rw [e] at h
      exact h
    · intro y _
      refine ⟨3 * (1 - c) / 8,⟨by linarith,by linarith⟩,?_⟩
      have hd := polarScale_denominator_pos y
      have hs : polarScale ((y,3 * (1 - c) / 8) : Y × ℝ) ≤ 1 - c := by
        change 2 * (3 * (1 - c) / 8) / (1 + ‖y‖ ^ 2) ≤ 1 - c
        rw [div_le_iff₀ hd]
        nlinarith [sq_nonneg ‖y‖]
      linarith
    · intro y hy
      have hd := polarScale_denominator_pos y
      have gb := gammaBound y hy
      refine ⟨((1 - c) * (1 + ‖y‖ ^ 2) / 2 + 1) / 2,⟨by nlinarith [sq_nonneg ‖y‖],by linarith⟩,?_⟩
      have hs : 1 - c < polarScale ((y,((1 - c) * (1 + ‖y‖ ^ 2) / 2 + 1) / 2) : Y × ℝ) := by
        change 1 - c < 2 * (((1 - c) * (1 + ‖y‖ ^ 2) / 2 + 1) / 2) / (1 + ‖y‖ ^ 2)
        rw [lt_div_iff₀ hd]
        linarith
      linarith
  have B' : TransverseBody κ Γ ((1 - c) / 4) 1 (compBody (Y := Y) c δ) := by
    apply transverseBody_of_coordinate κ sκ sκ' box (isClosed_compBody (by linarith))
      (compFun c δ) (contDiff_compFun c δ)
    · intro q hq
      exact mem_compBody_iff hδ hq.2
    · intro y _ τ _
      exact compFun_fibre_derivative hδ y τ
    · intro y _
      refine ⟨3 * (1 - c) / 8,⟨by linarith,by linarith⟩,?_⟩
      have hd := polarScale_denominator_pos y
      have hs : polarScale ((y,3 * (1 - c) / 8) : Y × ℝ) ≤ 1 - c := by
        change 2 * (3 * (1 - c) / 8) / (1 + ‖y‖ ^ 2) ≤ 1 - c
        rw [div_le_iff₀ hd]
        nlinarith [sq_nonneg ‖y‖]
      have hb := smoothMinimum_le_right hη (3 * (1 - c) / 8 - (1 - δ))
        (polarScale ((y,3 * (1 - c) / 8) : Y × ℝ) - 1 + c)
      change -smoothMaximum (δ / 3) (-(3 * (1 - c) / 8 - (1 - δ)))
        (-(polarScale ((y,3 * (1 - c) / 8) : Y × ℝ) - 1 + c)) ≤ 0
      linarith
    · intro y hy
      have hd := polarScale_denominator_pos y
      have gb := gammaBound y hy
      obtain ⟨t,htdef⟩ : ∃ t : ℝ, t = (max (1 - δ / 2) ((1 - c) * (1 + ‖y‖ ^ 2) / 2) + 1) / 2 :=
        ⟨_,rfl⟩
      have m1 : 1 - δ / 2 ≤ max (1 - δ / 2) ((1 - c) * (1 + ‖y‖ ^ 2) / 2) := le_max_left _ _
      have m2 : (1 - c) * (1 + ‖y‖ ^ 2) / 2 ≤ max (1 - δ / 2) ((1 - c) * (1 + ‖y‖ ^ 2) / 2) :=
        le_max_right _ _
      have m3 : max (1 - δ / 2) ((1 - c) * (1 + ‖y‖ ^ 2) / 2) < 1 := max_lt (by linarith) (by linarith)
      refine ⟨t,⟨by linarith,by linarith⟩,?_⟩
      have hs : 1 - c < polarScale ((y,t) : Y × ℝ) := by
        change 1 - c < 2 * t / (1 + ‖y‖ ^ 2)
        rw [lt_div_iff₀ hd]
        linarith
      by_contra hneg
      have le := le_of_smoothMinimum_nonpos hη (A := t - (1 - δ))
        (B := polarScale ((y,t) : Y × ℝ) - 1 + c) (not_lt.mp hneg) (by linarith)
      linarith
  have agree : ∀ p, p ∉ κ '' (C ×ˢ Icc ((1 - c) / 2) (1 - δ / 2)) →
      (p ∈ Ω ↔ p ∈ compBody (Y := Y) c δ) := by
    intro p hp
    refine ⟨fun h => Or.inl h,fun h => ?_⟩
    by_contra hn
    apply hp
    have high : -c < p.2 := not_le.mp hn
    have hq : (-1 : ℝ) < p.2 := by linarith
    have hs : 0 < 1 + p.2 := by linarith
    have fn := (mem_compBody_iff hδ hq).mp h
    have hσ := polarScale_polarInverse hq
    have le := le_of_smoothMinimum_nonpos hη (A := (polarInverse p).2 - (1 - δ))
      (B := polarScale (polarInverse p) - 1 + c) fn (by rw [hσ]; linarith)
    have τle : (polarInverse p).2 ≤ 1 - δ / 2 := by linarith
    have τge : (1 - c) / 2 ≤ (polarInverse p).2 := by
      change (1 - c) / 2 ≤ (‖p.1‖ ^ 2 + (1 + p.2) ^ 2) / (2 * (1 + p.2))
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖p.1‖]
    refine ⟨polarInverse p,⟨?_,τge,τle⟩,polarMap_polarInverse hq⟩
    have hd := polarScale_denominator_pos (polarInverse p).1
    have hσ' : 2 * (polarInverse p).2 / (1 + ‖(polarInverse p).1‖ ^ 2) = 1 + p.2 := hσ
    rw [div_eq_iff hd.ne'] at hσ'
    change ‖(polarInverse p).1‖ ^ 2 ≤ (1 + c - δ) / (1 - c)
    rw [le_div_iff₀ c1]
    nlinarith [sq_nonneg ‖(polarInverse p).1‖]
  obtain ⟨H,K,_,subK,fix,mem,_⟩ := exists_flow_box_change κ sκ sκ' openΓ box B B' compactC subC
    (show (1 - c) / 4 < (1 - c) / 2 by linarith) (show 1 - δ / 2 < (1 : ℝ) by linarith) agree
  have fixOut : ∀ p : Y × ℝ, 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 → H p = p := by
    intro p out
    apply fix
    intro hpK
    obtain ⟨⟨y,τ⟩,⟨_,hτ⟩,rfl⟩ := subK hpK
    have hτ1 : (1 - c) / 4 < τ := hτ.1
    have hτ2 : τ < 1 := hτ.2
    have σpos : 0 < polarScale ((y,τ) : Y × ℝ) := polarScale_pos (lo0.trans hτ1)
    have norm := polarMap_norm_sq ((y,τ) : Y × ℝ)
    change 1 ≤ ‖(polarMap ((y,τ) : Y × ℝ)).1‖ ^ 2 + (polarMap ((y,τ) : Y × ℝ)).2 ^ 2 at out
    rw [norm] at out
    have : τ - 1 < 0 := by linarith
    nlinarith
  refine ⟨H,fixOut,fun p hp high => ?_⟩
  have body : H p ∈ unitBody := by
    by_contra hn
    have out : 1 ≤ ‖(H p).1‖ ^ 2 + (H p).2 ^ 2 := by
      have : ¬ ‖(H p).1‖ ^ 2 + (H p).2 ^ 2 ≤ 1 := hn
      linarith [not_le.mp this]
    have same := H.injective (fixOut (H p) out)
    rw [same] at hn
    exact hn hp
  have notΩ : H p ∉ compBody (Y := Y) c δ := fun h => by
    have hΩ : p.2 ≤ -c := (mem p).mp h
    linarith
  have high' : -c < (H p).2 := by
    by_contra h
    exact notΩ (Or.inl (not_lt.mp h))
  refine ⟨body,high',?_⟩
  have pos : 0 < compFun c δ (polarInverse (H p)) := by
    by_contra h
    exact notΩ (Or.inr ⟨by linarith,not_lt.mp h⟩)
  have le := smoothMinimum_le_left hη ((polarInverse (H p)).2 - (1 - δ))
    (polarScale (polarInverse (H p)) - 1 + c)
  have pos' : 0 < -smoothMaximum (δ / 3) (-((polarInverse (H p)).2 - (1 - δ)))
      (-(polarScale (polarInverse (H p)) - 1 + c)) := pos
  linarith

end Compression

section Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (e : E) (he : ‖e‖ = 1)

/-- The compression of the round unit ball about the pole `e`. For
`0 < δ ≤ c ≤ 1/2` a diffeomorphism of the ambient space is the identity off
the open unit ball and maps every point of the closed unit ball above the
height `-c` to a point of the closed unit ball above the height `-c` whose
fibre parameter along the rays from the opposite pole exceeds `1 - δ`. -/
theorem exists_ball_compression {c δ : ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hδ : 0 < δ)
    (hδc : δ ≤ c) :
    ∃ Φ : E ≃ₘ[ℝ] E, (∀ p : E, 1 ≤ ‖p‖ → Φ p = p) ∧
      ∀ p : E, ‖p‖ ≤ 1 → -c < ⟪e,p⟫_ℝ →
        ‖Φ p‖ ≤ 1 ∧ -c < ⟪e,Φ p⟫_ℝ ∧
          1 - δ < (polarInverse ((normalFrame e he).symm (Φ p))).2 := by
  obtain ⟨H,fix,comp⟩ := exists_cap_compression (Y := normalHyperplane e) hc hc2 hδ hδc
  let N := normalFrame e he
  let Φ : E ≃ₘ[ℝ] E := N.symm.toDiffeomorph.trans (H.trans N.toDiffeomorph)
  have apply (p : E) : Φ p = N (H (N.symm p)) := rfl
  refine ⟨Φ,?_,?_⟩
  · intro p out
    rw [apply]
    have keep : H (N.symm p) = N.symm p := by
      apply fix
      rw [normalFrame_symm_norm_sq]
      nlinarith
    rw [keep, N.apply_symm_apply]
  · intro p hp high
    have inBody : N.symm p ∈ unitBody := by
      change ‖(N.symm p).1‖ ^ 2 + (N.symm p).2 ^ 2 ≤ 1
      rw [normalFrame_symm_norm_sq]
      nlinarith [norm_nonneg p]
    obtain ⟨body,high',param⟩ := comp (N.symm p) inBody high
    refine ⟨?_,?_,?_⟩
    · have h1 : ‖(H (N.symm p)).1‖ ^ 2 + (H (N.symm p)).2 ^ 2 ≤ 1 := body
      rw [← normalFrame_norm_sq e he] at h1
      rw [apply]
      nlinarith [norm_nonneg (N (H (N.symm p)))]
    · rw [apply, ← normalFrame_symm_snd e he, N.symm_apply_apply]
      exact high'
    · rw [apply, N.symm_apply_apply]
      exact param

end Frame

end ExtendibilityPaper.SectionNine.ReverseEquatorMaterial

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.le_of_smoothMinimum_nonpos,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.mem_compBody_iff,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.isClosed_compBody,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.compFun_fibre_derivative,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_cap_compression,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_ball_compression] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseEquatorMaterial.exists_ball_compression
