import ExtendibilityPaper.SectionNine.BridgeAxialSubmersion
import ExtendibilityPaper.SectionNine.BridgeCapPhysicalRounding
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # The capped handle with overhanging seam cross-sections

A compact set `Ω` equals the union of the two caps and the physical handle
outside two narrow axial bands about the attaching rims. In the bands it
is the sublevel of a smooth function whose transverse derivative is
nonzero on the zero level. No sign of a radial derivative and no interior
point of the cross-sections is assumed, so the cross-sections need not be
star-shaped. Then `Ω` is the image of the closed unit ball under a
diffeomorphism.

The reference is the rounded handle, the sublevel of `‖y‖² - q t`. The
given function is glued to the reference function by a cutoff in the
axial coordinate. Where the cutoff is strictly between zero and one both
functions have the same sublevel in the cross-section, so their transverse
derivatives on the zero level are positive multiples of each other and
the glued function has a nonzero transverse derivative. The two bands are
then replaced by the reference one after the other by the recognition
theorem for an axial submersion, first at the right cap and then at the
left cap. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeAxialSubmersion
open ExtendibilityPaper.Geometry BridgeSpine.CapHandle

section Multiple
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function vanishing at `y` is positive on a short initial part of
every ray along which its derivative is positive. -/
theorem eventually_ray_pos {φ : E → ℝ} {A : E →L[ℝ] ℝ} {y v : E} (hφ : HasFDerivAt φ A y)
    (zero : φ y = 0) (pos : 0 < A v) : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < φ (y + s • v) := by
  have line : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have base : HasFDerivAt φ A (y + (0:ℝ) • v) := by simpa using hφ
  have comp : HasDerivAt (fun s : ℝ => φ (y + s • v)) (A v) 0 :=
    base.comp_hasDerivAt (0:ℝ) line
  have sign := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun s : ℝ => φ (y + s • v))
    (x₀ := 0) (by rw [comp.deriv]; exact pos) (by simp [zero])
  filter_upwards [sign.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hpos
  have one : SignType.sign (φ (y + s • v)) = 1 := by
    rw [hs,sub_zero]
    exact sign_pos hpos
  exact sign_eq_one_iff.mp one

/-- Two functions with the same sublevel, both vanishing at `y` with
nonzero derivative there, have derivatives at `y` that are positive
multiples of each other. -/
theorem fderiv_pos_smul_of_same_sublevel {φ ψ : E → ℝ} {y : E}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (zφ : φ y = 0) (zψ : ψ y = 0)
    (same : ∀ z, φ z ≤ 0 ↔ ψ z ≤ 0) (nφ : fderiv ℝ φ y ≠ 0) (nψ : fderiv ℝ ψ y ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ fderiv ℝ ψ y = k • fderiv ℝ φ y := by
  set A := fderiv ℝ φ y with hA
  set B := fderiv ℝ ψ y with hB
  have side (v : E) (neg : A v < 0) : B v ≤ 0 := by
    by_contra pos
    have below := eventually_ray_pos (φ := fun z => -φ z) (A := -A) (v := v) hφ.hasFDerivAt.neg
      (by simp [zφ]) (by simpa using neg)
    have above := eventually_ray_pos (v := v) hψ.hasFDerivAt zψ (not_le.mp pos)
    obtain ⟨s,hb,ha⟩ := (below.and above).exists
    have inside : φ (y + s • v) ≤ 0 := by linarith
    exact absurd ((same _).mp inside) (not_le.mpr ha)
  obtain ⟨u₀,hu₀⟩ : ∃ u₀, A u₀ ≠ 0 := by
    by_contra none
    exact nφ (ContinuousLinearMap.ext fun v => by simpa using not_not.mp (not_exists.mp none v))
  obtain ⟨u,Au⟩ : ∃ u, A u = -1 :=
    ⟨(-(A u₀)⁻¹) • u₀,by rw [map_smul,smul_eq_mul,neg_mul,inv_mul_cancel₀ hu₀]⟩
  have kernel (v : E) (hv : A v = 0) : B v = 0 := by
    by_contra ne
    have h := side (u + ((1 - B u) / B v) • v) (by
      rw [map_add,map_smul,hv,smul_zero,add_zero,Au]
      norm_num)
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at h
    linarith
  have Bu : B u ≤ 0 := side u (by rw [Au]; norm_num)
  have formula (z : E) : B z = -(B u) * A z := by
    have h := kernel (z + A z • u) (by rw [map_add,map_smul,Au,smul_eq_mul]; ring)
    rw [map_add,map_smul,smul_eq_mul] at h
    linarith
  refine ⟨-(B u),lt_of_le_of_ne (by linarith) ?_,ContinuousLinearMap.ext fun z => by
    rw [formula z]; rfl⟩
  intro zero
  apply nψ
  refine ContinuousLinearMap.ext fun z => ?_
  rw [formula z,← zero,zero_mul]
  rfl

end Multiple

section Glue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reference function `Ψ` and the local function `Φ` glued by a
cutoff in the axial coordinate. -/
def glue (Ψ Φ : ℝ × E → ℝ) (θ : ℝ → ℝ) (p : ℝ × E) : ℝ :=
  (1 - θ p.1) * Ψ p + θ p.1 * Φ p

variable {Ψ Φ : ℝ × E → ℝ} {θ : ℝ → ℝ}

theorem glue_eventuallyEq {t : ℝ} (y : E) (off : θ =ᶠ[𝓝 t] 0) :
    glue Ψ Φ θ =ᶠ[𝓝 (t,y)] Ψ := by
  have pull : ∀ᶠ q : ℝ × E in 𝓝 (t,y), θ q.1 = 0 :=
    (continuous_fst.tendsto (t,y)).eventually off
  filter_upwards [pull] with q hq
  simp [glue,hq]

theorem contDiff_glue (sΨ : ContDiff ℝ ∞ Ψ) (sθ : ContDiff ℝ ∞ θ) {U : Set ℝ}
    (sΦ : ∀ t ∈ U, ∀ y, ContDiffAt ℝ ∞ Φ (t,y)) (off : ∀ t, t ∉ U → θ =ᶠ[𝓝 t] 0) :
    ContDiff ℝ ∞ (glue Ψ Φ θ) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,y⟩
  by_cases ht : t ∈ U
  · have c : ContDiffAt ℝ ∞ (fun q : ℝ × E => θ q.1) (t,y) :=
      sθ.contDiffAt.comp (t,y) contDiffAt_fst
    exact ((contDiffAt_const.sub c).mul sΨ.contDiffAt).add (c.mul (sΦ t ht y))
  · exact sΨ.contDiffAt.congr_of_eventuallyEq (glue_eventuallyEq y (off t ht))

theorem glue_le (θ0 : ∀ t, 0 ≤ θ t) (θ1 : ∀ t, θ t ≤ 1) {p : ℝ × E} (hp : glue Ψ Φ θ p ≤ 0) :
    Ψ p ≤ 0 ∨ (0 < θ p.1 ∧ Φ p ≤ 0) := by
  by_contra none
  obtain ⟨a,b⟩ := not_or.mp none
  have posΨ : 0 < Ψ p := not_le.mp a
  change (1 - θ p.1) * Ψ p + θ p.1 * Φ p ≤ 0 at hp
  rcases eq_or_lt_of_le (θ0 p.1) with zero|pos
  · rw [← zero] at hp
    linarith
  · have posΦ : 0 < Φ p := not_le.mp fun h => b ⟨pos,h⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr (θ1 p.1)) posΨ.le,mul_pos pos posΦ]

/-- Where the two functions have the same sign, so has the glued one. -/
theorem glue_le_iff (θ0 : ∀ t, 0 ≤ θ t) (θ1 : ∀ t, θ t ≤ 1) {p : ℝ × E}
    (same : Ψ p ≤ 0 ↔ Φ p ≤ 0) : glue Ψ Φ θ p ≤ 0 ↔ Ψ p ≤ 0 := by
  constructor
  · intro hp
    rcases glue_le θ0 θ1 hp with h|h
    · exact h
    · exact same.mpr h.2
  · intro h
    have hΦ := same.mp h
    change (1 - θ p.1) * Ψ p + θ p.1 * Φ p ≤ 0
    nlinarith [mul_nonneg (sub_nonneg.mpr (θ1 p.1)) (neg_nonneg.mpr h),
      mul_nonneg (θ0 p.1) (neg_nonneg.mpr hΦ)]

/-- The glued function has a nonzero transverse derivative on its zero
level in every cross-section where both functions have. -/
theorem glue_slice_ne_zero (θ0 : ∀ t, 0 ≤ θ t) (θ1 : ∀ t, θ t ≤ 1) {t : ℝ} {y : E}
    (dΨ : DifferentiableAt ℝ Ψ (t,y)) (dΦ : θ t ≠ 0 → DifferentiableAt ℝ Φ (t,y))
    (same : 0 < θ t → θ t < 1 → ∀ z, Ψ (t,z) ≤ 0 ↔ Φ (t,z) ≤ 0)
    (tΨ : Ψ (t,y) = 0 → fderiv ℝ (fun z : E => Ψ (t,z)) y ≠ 0)
    (tΦ : θ t ≠ 0 → Φ (t,y) = 0 → fderiv ℝ (fun z : E => Φ (t,z)) y ≠ 0)
    (hy : glue Ψ Φ θ (t,y) = 0) : fderiv ℝ (fun z : E => glue Ψ Φ θ (t,z)) y ≠ 0 := by
  change (1 - θ t) * Ψ (t,y) + θ t * Φ (t,y) = 0 at hy
  by_cases zero : θ t = 0
  · have e : (fun z : E => glue Ψ Φ θ (t,z)) = fun z : E => Ψ (t,z) := by
      funext z; simp [glue,zero]
    rw [e]
    exact tΨ (by simpa [zero] using hy)
  by_cases one : θ t = 1
  · have e : (fun z : E => glue Ψ Φ θ (t,z)) = fun z : E => Φ (t,z) := by
      funext z; simp [glue,one]
    rw [e]
    exact tΦ zero (by simpa [one] using hy)
  have pos : 0 < θ t := lt_of_le_of_ne (θ0 t) (Ne.symm zero)
  have lt : θ t < 1 := lt_of_le_of_ne (θ1 t) one
  have both : Ψ (t,y) = 0 ∧ Φ (t,y) = 0 := by
    by_cases inside : Ψ (t,y) ≤ 0
    · have hΦ := (same pos lt y).mp inside
      constructor <;>
        nlinarith [mul_nonneg (sub_pos.mpr lt).le (neg_nonneg.mpr inside),
          mul_nonneg pos.le (neg_nonneg.mpr hΦ),mul_pos (sub_pos.mpr lt) pos]
    · have hΨ : 0 < Ψ (t,y) := not_le.mp inside
      have hΦ : 0 < Φ (t,y) := not_le.mp fun h => inside ((same pos lt y).mpr h)
      nlinarith [mul_pos (sub_pos.mpr lt) hΨ,mul_pos pos hΦ]
  have hA := hasFDerivAt_slice_snd dΨ
  have hB := hasFDerivAt_slice_snd (dΦ zero)
  have nA := tΨ both.1
  have nB := tΦ zero both.2
  rw [← hA.fderiv] at hA
  rw [← hB.fderiv] at hB
  obtain ⟨k,hk,eq⟩ := fderiv_pos_smul_of_same_sublevel hA.differentiableAt hB.differentiableAt
    both.1 both.2 (same pos lt) nA nB
  have total : HasFDerivAt (fun z : E => (1 - θ t) * Ψ (t,z) + θ t * Φ (t,z))
      ((1 - θ t) • fderiv ℝ (fun z : E => Ψ (t,z)) y +
        θ t • fderiv ℝ (fun z : E => Φ (t,z)) y) y :=
    (hA.const_mul (1 - θ t)).add (hB.const_mul (θ t))
  have e : (fun z : E => glue Ψ Φ θ (t,z)) =
      fun z : E => (1 - θ t) * Ψ (t,z) + θ t * Φ (t,z) := rfl
  rw [e,total.fderiv,eq,smul_smul,← add_smul]
  exact smul_ne_zero (by nlinarith [mul_pos pos hk,sub_pos.mpr lt]) nA

end Glue

section Handle
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "P" => ℝ × E

/-- The rounded handle as the sublevel of `‖y‖² - q t`. The squared radius
`q` is positive between the two tips and is that of the round caps beyond
the bands. -/
theorem exists_reference {δ : ℝ} (hd : 0 < δ) (small : δ ≤ 1/4) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] P) (q : ℝ → ℝ), ContDiff ℝ ∞ q ∧
      (∀ t, |t| < 4 → 0 < q t) ∧ (∀ t, 3 + δ ≤ |t| → q t = 1 - (|t| - 3)^2) ∧
      (∀ t y, (t,y) ∈ D '' closedBall 0 1 ↔ ‖y‖^2 - q t ≤ 0) ∧
      ∀ t y, δ ≤ abs (|t| - 3) → ((t,y) ∈ D '' closedBall 0 1 ↔ (t,y) ∈ handleBody m) := by
  obtain ⟨D,g,sg,pg,profile,off,-⟩ := rounded_handle_disk (m := m) hd (by linarith)
  let e : E := (RoundBall.boundaryBasepoint m).val
  have he : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp (RoundBall.boundaryBasepoint m).property
  let q : ℝ → ℝ := fun t => if |t| < 7/2 then g t * (16 - t^2) else 1 - (|t| - 3)^2
  have cap (t : ℝ) (y : E) (ht : 3 + δ ≤ |t|) :
      (t,y) ∈ D '' closedBall 0 1 ↔ ‖y‖^2 ≤ 1 - (|t| - 3)^2 := by
    rw [off t y (Or.inr ht),handleBody_slice,ite_eq_right (by linarith)]
    constructor <;> intro h <;> linarith
  have outer (t : ℝ) (ht : 3 + δ ≤ |t|) : q t = 1 - (|t| - 3)^2 := by
    by_cases inner : |t| < 7/2
    · have value : q t = g t * (16 - t^2) := ite_eq_left inner
      rw [value]
      have sq : t^2 < 16 := by
        have h := abs_lt.mp (inner.trans (by norm_num : (7:ℝ)/2 < 4))
        nlinarith [h.1,h.2]
      have a0 : 0 ≤ g t * (16 - t^2) := (mul_pos (pg t) (by linarith)).le
      have b0 : 0 ≤ 1 - (|t| - 3)^2 := by nlinarith
      have same (r : ℝ) (hr : 0 ≤ r) : r^2 ≤ g t * (16 - t^2) ↔ r^2 ≤ 1 - (|t| - 3)^2 := by
        have h := (profile t (r • e)).symm.trans (cap t (r • e) ht)
        simpa [norm_smul,he,abs_of_nonneg hr] using h
      apply le_antisymm
      · have h := (same _ (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt a0])
        rwa [Real.sq_sqrt a0] at h
      · have h := (same _ (Real.sqrt_nonneg _)).mpr (by rw [Real.sq_sqrt b0])
        rwa [Real.sq_sqrt b0] at h
    · exact ite_eq_right inner
  have sq : ContDiff ℝ ∞ q := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases inner : |t| < 7/2
    · have op : IsOpen {s : ℝ | |s| < 7/2} := isOpen_lt continuous_abs continuous_const
      apply ((sg.mul (contDiff_const.sub (contDiff_id.pow 2))).contDiffAt (x := t)).congr_of_eventuallyEq
      filter_upwards [op.mem_nhds inner] with s hs
      exact ite_eq_left hs
    · have far : (13:ℝ)/4 < |t| := by linarith [not_lt.mp inner]
      have nz : t ≠ 0 := by
        rintro rfl
        norm_num at far
      have op : IsOpen {s : ℝ | (13:ℝ)/4 < |s|} := isOpen_lt continuous_const continuous_abs
      have model : ContDiffAt ℝ ∞ (fun s : ℝ => 1 - (|s| - 3)^2) t :=
        contDiffAt_const.sub (((contDiffAt_norm ℝ nz).sub contDiffAt_const).pow 2)
      apply model.congr_of_eventuallyEq
      filter_upwards [op.mem_nhds far] with s hs
      exact outer s (by linarith [show (13:ℝ)/4 < |s| from hs])
  refine ⟨D,q,sq,?_,outer,?_,?_⟩
  · intro t ht
    by_cases inner : |t| < 7/2
    · have value : q t = g t * (16 - t^2) := ite_eq_left inner
      rw [value]
      have h := abs_lt.mp ht
      exact mul_pos (pg t) (by nlinarith [h.1,h.2])
    · have value : q t = 1 - (|t| - 3)^2 := ite_eq_right inner
      rw [value]
      nlinarith [not_lt.mp inner]
  · intro t y
    by_cases inner : |t| < 7/2
    · have value : q t = g t * (16 - t^2) := ite_eq_left inner
      rw [profile,value]
      constructor <;> intro h <;> linarith
    · rw [cap t y (by linarith [not_lt.mp inner]),outer t (by linarith [not_lt.mp inner])]
      constructor <;> intro h <;> linarith
  · intro t y far
    apply off
    rcases le_abs.mp far with h|h
    · right; linarith
    · left; linarith

section Reference
variable {q : ℝ → ℝ} {δ : ℝ}

/-- The reference function. -/
def refFn (q : ℝ → ℝ) (p : P) : ℝ := ‖p.2‖^2 - q p.1

theorem contDiff_refFn (sq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (refFn (m := m) q) :=
  ((contDiff_norm_sq ℝ).comp contDiff_snd).sub (sq.comp contDiff_fst)

theorem refFn_slice_ne_zero (t : ℝ) {y : E} (hy : y ≠ 0) :
    fderiv ℝ (fun z : E => refFn q (t,z)) y ≠ 0 := by
  have hd : HasFDerivAt (fun z : E => refFn q (t,z)) (2 • innerSL ℝ y) y :=
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).sub_const (q t)
  rw [hd.fderiv]
  intro zero
  have h : (2 • innerSL ℝ y : E →L[ℝ] ℝ) y = 0 := by rw [zero]; rfl
  exact hy (by simpa using h)

theorem refFn_axial_right (outer : ∀ t, 3 + δ ≤ |t| → q t = 1 - (|t| - 3)^2) (hd : 0 < δ)
    (sq : ContDiff ℝ ∞ q) {t : ℝ} (y : E) (ht : 3 + δ < t) :
    fderiv ℝ (refFn q) (t,y) (1,0) = 2 * (t - 3) := by
  have axial := hasDerivAt_slice_fst
    ((contDiff_refFn (m := m) sq).differentiable (by simp) (t,y))
  have h1 : HasDerivAt (fun s : ℝ => s - 3) 1 t := (hasDerivAt_id' t).sub_const 3
  have model : HasDerivAt (fun s : ℝ => ‖y‖^2 - (1 - (s - 3) * (s - 3))) (2 * (t - 3)) t :=
    (((h1.mul h1).const_sub 1).const_sub (‖y‖^2)).congr_deriv (by ring)
  have near : (fun s : ℝ => refFn q (s,y)) =ᶠ[𝓝 t]
      fun s : ℝ => ‖y‖^2 - (1 - (s - 3) * (s - 3)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds ht] with s hs
    have hs' : 3 + δ < s := hs
    have pos : 0 < s := by linarith
    change ‖y‖^2 - q s = _
    rw [outer s (by rw [abs_of_pos pos]; linarith),abs_of_pos pos]
    ring
  exact axial.unique (model.congr_of_eventuallyEq near)

theorem refFn_axial_left (outer : ∀ t, 3 + δ ≤ |t| → q t = 1 - (|t| - 3)^2) (hd : 0 < δ)
    (sq : ContDiff ℝ ∞ q) {t : ℝ} (y : E) (ht : t < -(3 + δ)) :
    fderiv ℝ (refFn q) (t,y) (1,0) = 2 * (t + 3) := by
  have axial := hasDerivAt_slice_fst
    ((contDiff_refFn (m := m) sq).differentiable (by simp) (t,y))
  have h1 : HasDerivAt (fun s : ℝ => -s - 3) (-1) t := (hasDerivAt_neg t).sub_const 3
  have model : HasDerivAt (fun s : ℝ => ‖y‖^2 - (1 - (-s - 3) * (-s - 3))) (2 * (t + 3)) t :=
    (((h1.mul h1).const_sub 1).const_sub (‖y‖^2)).congr_deriv (by ring)
  have near : (fun s : ℝ => refFn q (s,y)) =ᶠ[𝓝 t]
      fun s : ℝ => ‖y‖^2 - (1 - (-s - 3) * (-s - 3)) := by
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds ht] with s hs
    have hs' : s < -(3 + δ) := hs
    have neg : s < 0 := by linarith
    change ‖y‖^2 - q s = _
    rw [outer s (by rw [abs_of_neg neg]; linarith),abs_of_neg neg]
    ring
  exact axial.unique (model.congr_of_eventuallyEq near)

theorem refFn_regular (pos : ∀ t, |t| < 4 → 0 < q t)
    (outer : ∀ t, 3 + δ ≤ |t| → q t = 1 - (|t| - 3)^2) (hd : 0 < δ) (small : δ ≤ 1/4)
    (sq : ContDiff ℝ ∞ q) (p : P) (hp : refFn q p = 0) : fderiv ℝ (refFn q) p ≠ 0 := by
  obtain ⟨t,y⟩ := p
  have diff := (contDiff_refFn (m := m) sq).differentiable (by simp) (t,y)
  by_cases hy : y = 0
  · subst hy
    have value : q t = 0 := by
      have h : ‖(0:E)‖^2 - q t = 0 := hp
      simpa using h
    have far : 4 ≤ |t| := by
      by_contra near
      linarith [pos t (not_le.mp near)]
    have tip := outer t (by linarith)
    rw [value] at tip
    have four : |t| = 4 := by nlinarith
    intro zero
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 4) |>.mp four with rfl|rfl
    · have h := refFn_axial_right (m := m) outer hd sq (0:E) (by linarith : 3 + δ < (4:ℝ))
      rw [zero] at h
      norm_num at h
    · have h := refFn_axial_left (m := m) outer hd sq (0:E) (by linarith : (-4:ℝ) < -(3 + δ))
      rw [zero] at h
      norm_num at h
  · exact fderiv_ne_zero_of_slice diff (refFn_slice_ne_zero t hy)

end Reference

/-- A cutoff in the axial coordinate supported in the two seam bands and
strictly between zero and one only off their cores. -/
structure SeamCutoff (δ : ℝ) (θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  nonneg : ∀ t, 0 ≤ θ t
  le_one : ∀ t, θ t ≤ 1
  support : ∀ t, θ t ≠ 0 → abs (|t| - 3) < 7 * δ / 4
  overlap : ∀ t, 0 < θ t → θ t < 1 → δ ≤ abs (|t| - 3)

theorem SeamCutoff.eventually_zero {δ : ℝ} {θ : ℝ → ℝ} (C : SeamCutoff δ θ) {t : ℝ}
    (far : 7 * δ / 4 < abs (|t| - 3)) : θ =ᶠ[𝓝 t] 0 := by
  have op : IsOpen {s : ℝ | 7 * δ / 4 < abs (|s| - 3)} :=
    isOpen_lt continuous_const ((continuous_abs.sub continuous_const).abs)
  filter_upwards [op.mem_nhds far] with s hs
  by_contra ne
  exact absurd (C.support s ne) (not_lt.mpr (le_of_lt hs))

theorem SeamCutoff.zero (δ : ℝ) : SeamCutoff δ (fun _ => 0) :=
  ⟨contDiff_const,fun _ => le_rfl,fun _ => zero_le_one,fun _ h => absurd rfl h,
    fun _ h => absurd h (lt_irrefl _)⟩

private theorem abs_band {c t δ : ℝ} (hc : c = 3 ∨ c = -3) (small : δ ≤ 1/4)
    (near : |t - c| < 7 * δ / 4) : abs (|t| - 3) = |t - c| := by
  have h := abs_lt.mp near
  rcases hc with rfl|rfl
  · rw [abs_of_pos (by linarith : 0 < t)]
  · rw [abs_of_neg (by linarith : t < 0),show -t - 3 = -(t - -3) by ring,abs_neg]

/-- One bump about a rim. -/
theorem SeamCutoff.bump {δ : ℝ} (hd : 0 < δ) (small : δ ≤ 1/4) {c : ℝ} (hc : c = 3 ∨ c = -3)
    (χ : ContDiffBump c) (hin : χ.rIn = 5 * δ / 4) (hout : χ.rOut = 7 * δ / 4) :
    SeamCutoff δ χ := by
  have supp (t : ℝ) (ne : χ t ≠ 0) : |t - c| < 7 * δ / 4 := by
    by_contra far
    apply ne
    apply χ.zero_of_le_dist
    rw [hout,Real.dist_eq]
    exact not_lt.mp far
  refine ⟨χ.contDiff,fun _ => χ.nonneg,fun _ => χ.le_one,fun t ne => ?_,fun t pos lt => ?_⟩
  · rw [abs_band hc small (supp t ne)]
    exact supp t ne
  · rw [abs_band hc small (supp t pos.ne')]
    by_contra close
    apply lt.ne
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall,Real.dist_eq,hin]
    linarith [not_le.mp close]

section Glued
variable {Φ : ℝ × Ambient m → ℝ} {θ : ℝ → ℝ} {δ : ℝ} {Ω : Set (ℝ × Ambient m)}

/-- The data of the theorem: the reference function `Ψ`, a body `Ω` equal
to the reference body off the bands, and a local function `Φ` with a
transverse submersion on the bands. -/
structure SeamData (δ : ℝ) (Ω : Set P) (Ψ Φ : P → ℝ) : Prop where
  hd : 0 < δ
  small : δ ≤ 1/4
  compact : IsCompact Ω
  refSmooth : ContDiff ℝ ∞ Ψ
  refCompact : IsCompact {p | Ψ p ≤ 0}
  refRegular : ∀ p, Ψ p = 0 → fderiv ℝ Ψ p ≠ 0
  refSlice : ∀ t y, |t| < 4 → Ψ (t,y) = 0 → fderiv ℝ (fun z : E => Ψ (t,z)) y ≠ 0
  refRight : ∀ t y, 3 + δ < t → 0 < fderiv ℝ Ψ (t,y) (1,0)
  refLeft : ∀ t y, t < -(3 + δ) → fderiv ℝ Ψ (t,y) (1,0) < 0
  refMem : ∀ t y, δ ≤ abs (|t| - 3) → ((t,y) ∈ Ω ↔ Ψ (t,y) ≤ 0)
  smooth : ∀ t y, abs (|t| - 3) < 2 * δ → ContDiffAt ℝ ∞ Φ (t,y)
  mem : ∀ t y, abs (|t| - 3) < 2 * δ → ((t,y) ∈ Ω ↔ Φ (t,y) ≤ 0)
  submersion : ∀ t y, abs (|t| - 3) < 2 * δ → Φ (t,y) = 0 →
    fderiv ℝ (fun z : E => Φ (t,z)) y ≠ 0

namespace SeamData
variable {Ψ : ℝ × Ambient m → ℝ} (S : SeamData δ Ω Ψ Φ) (C : SeamCutoff δ θ)
include S C

theorem band {t : ℝ} (ne : θ t ≠ 0) : abs (|t| - 3) < 2 * δ := by
  linarith [C.support t ne,S.hd]

theorem contDiff_glue : ContDiff ℝ ∞ (glue Ψ Φ θ) :=
  BridgeAxialSubmersion.contDiff_glue (U := {t | abs (|t| - 3) < 2 * δ}) S.refSmooth C.smooth
    (fun t ht y => S.smooth t y ht)
    (fun t ht => C.eventually_zero (by
      linarith [not_lt.mp (show ¬ abs (|t| - 3) < 2 * δ from ht),S.hd]))

theorem same {t : ℝ} (pos : 0 < θ t) (lt : θ t < 1) (z : E) : Ψ (t,z) ≤ 0 ↔ Φ (t,z) ≤ 0 :=
  (S.refMem t z (C.overlap t pos lt)).symm.trans (S.mem t z (S.band C pos.ne'))

theorem isCompact_glue : IsCompact {p | glue Ψ Φ θ p ≤ 0} := by
  apply (S.refCompact.union S.compact).of_isClosed_subset
    (isClosed_le (S.contDiff_glue C).continuous continuous_const)
  rintro ⟨t,y⟩ hp
  rcases glue_le C.nonneg C.le_one hp with h|h
  · exact Or.inl h
  · exact Or.inr ((S.mem t y (S.band C h.1.ne')).mpr h.2)

theorem glue_slice {t : ℝ} {y : E} (ht : |t| < 4) (hy : glue Ψ Φ θ (t,y) = 0) :
    fderiv ℝ (fun z : E => glue Ψ Φ θ (t,z)) y ≠ 0 :=
  glue_slice_ne_zero (Ψ := Ψ) (Φ := Φ) (θ := θ) C.nonneg C.le_one
    (S.refSmooth.differentiable (by simp) _)
    (fun ne => (S.smooth t y (S.band C ne)).differentiableAt (by simp))
    (fun pos lt => S.same C pos lt) (S.refSlice t y ht)
    (fun ne => S.submersion t y (S.band C ne)) hy

theorem glue_regular (p : P) (hp : glue Ψ Φ θ p = 0) : fderiv ℝ (glue Ψ Φ θ) p ≠ 0 := by
  obtain ⟨t,y⟩ := p
  by_cases ht : |t| < 4
  · exact fderiv_ne_zero_of_slice ((S.contDiff_glue C).differentiable (by simp) _)
      (S.glue_slice C ht hp)
  · have far : 7 * δ / 4 < abs (|t| - 3) := by
      have h : 1 ≤ |t| - 3 := by linarith [not_lt.mp ht]
      linarith [le_abs_self (|t| - 3),S.small]
    have near := glue_eventuallyEq (Ψ := Ψ) (Φ := Φ) y (C.eventually_zero far)
    rw [near.fderiv_eq]
    exact S.refRegular _ (near.self_of_nhds ▸ hp)

/-- The glued function at the right cap. -/
theorem axialCap : AxialCap (glue Ψ Φ θ) (δ / 8) (3 - 7 * δ / 4) (3 + 2 * δ) := by
  refine ⟨S.contDiff_glue C,S.isCompact_glue C,S.glue_regular C,?_,?_⟩
  · intro t ht y hy
    exact S.glue_slice C (abs_lt.mpr ⟨by linarith [ht.1,S.hd,S.small],
      by linarith [ht.2,S.small]⟩) hy
  · intro t y ht
    have far : 7 * δ / 4 < abs (|t| - 3) := by
      have pos : 0 < t := by linarith [S.hd]
      rw [abs_of_pos pos]
      linarith [le_abs_self (t - 3),S.hd]
    have near := glue_eventuallyEq (Ψ := Ψ) (Φ := Φ) y (C.eventually_zero far)
    rw [near.fderiv_eq]
    exact S.refRight t y (by linarith [S.hd])

/-- The mirror image of the glued function at the left cap. -/
theorem axialCap_mirror :
    AxialCap (fun p : P => glue Ψ Φ θ (-p.1,p.2)) (δ / 8) (3 - 7 * δ / 4) (3 + 2 * δ) := by
  apply AxialCap.mirror (S.contDiff_glue C) (S.isCompact_glue C) (S.glue_regular C)
  · intro t ht y hy
    exact S.glue_slice C (abs_lt.mpr ⟨by linarith [ht.1,S.small],
      by linarith [ht.2,S.hd,S.small]⟩) hy
  · intro t y ht
    have far : 7 * δ / 4 < abs (|t| - 3) := by
      have neg : t < 0 := by linarith [S.hd]
      rw [abs_of_neg neg]
      linarith [le_abs_self (-t - 3),S.hd]
    have near := glue_eventuallyEq (Ψ := Ψ) (Φ := Φ) y (C.eventually_zero far)
    rw [near.fderiv_eq]
    exact S.refLeft t y (by linarith [S.hd])

end SeamData

/-- **Recognition from the seam data.** The body is the image of the
reference body under a diffeomorphism of the ambient space. -/
theorem SeamData.exists_diffeomorph {Ψ : P → ℝ} (S : SeamData δ Ω Ψ Φ) :
    ∃ H : P ≃ₘ[ℝ] P, H '' {p | Ψ p ≤ 0} = Ω := by
  have hd := S.hd
  have small := S.small
  let χr : ContDiffBump (3:ℝ) := ⟨5 * δ / 4,7 * δ / 4,by positivity,by linarith⟩
  let χl : ContDiffBump (-3:ℝ) := ⟨5 * δ / 4,7 * δ / 4,by positivity,by linarith⟩
  have Cr : SeamCutoff δ χr := SeamCutoff.bump hd small (Or.inl rfl) χr rfl rfl
  have Cl : SeamCutoff δ χl := SeamCutoff.bump hd small (Or.inr rfl) χl rfl rfl
  have right {t : ℝ} (ne : χr t ≠ 0) : |t - 3| < 7 * δ / 4 := by
    by_contra far
    exact ne (χr.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.mp far))
  have left {t : ℝ} (ne : χl t ≠ 0) : |t - -3| < 7 * δ / 4 := by
    by_contra far
    exact ne (χl.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.mp far))
  have apart (t : ℝ) : χl t = 0 ∨ χr t = 0 := by
    by_contra both
    obtain ⟨a,b⟩ := not_or.mp both
    have h₁ := abs_lt.mp (left a)
    have h₂ := abs_lt.mp (right b)
    linarith
  let θ : ℝ → ℝ := fun t => χl t + χr t
  have value (t : ℝ) : θ t = χl t ∨ θ t = χr t := by
    rcases apart t with h|h
    · exact Or.inr (by simp [θ,h])
    · exact Or.inl (by simp [θ,h])
  have C : SeamCutoff δ θ := by
    refine ⟨χl.contDiff.add χr.contDiff,fun t => add_nonneg χl.nonneg χr.nonneg,fun t => ?_,
      fun t ne => ?_,fun t pos lt => ?_⟩
    · rcases value t with h|h <;> rw [h]
      · exact χl.le_one
      · exact χr.le_one
    · rcases value t with h|h
      · exact Cl.support t (h ▸ ne)
      · exact Cr.support t (h ▸ ne)
    · rcases value t with h|h
      · exact Cl.overlap t (h ▸ pos) (h ▸ lt)
      · exact Cr.overlap t (h ▸ pos) (h ▸ lt)
  have C0 := SeamCutoff.zero δ
  have core (t : ℝ) (ht : abs (|t| - 3) < δ) : θ t = 1 := by
    by_cases pos : 0 ≤ t
    · rw [abs_of_nonneg pos] at ht
      have one : χr t = 1 := χr.one_of_mem_closedBall (by
        rw [mem_closedBall,Real.dist_eq]
        change |t - 3| ≤ 5 * δ / 4
        linarith)
      rcases apart t with h|h
      · simp [θ,h,one]
      · rw [h] at one
        norm_num at one
    · rw [abs_of_neg (not_le.mp pos)] at ht
      have one : χl t = 1 := χl.one_of_mem_closedBall (by
        rw [mem_closedBall,Real.dist_eq]
        change |t - -3| ≤ 5 * δ / 4
        rw [show t - -3 = -(-t - 3) by ring,abs_neg]
        linarith)
      rcases apart t with h|h
      · rw [h] at one
        norm_num at one
      · simp [θ,h,one]
  have body : {p | glue Ψ Φ θ p ≤ 0} = Ω := by
    ext ⟨t,y⟩
    change glue Ψ Φ θ (t,y) ≤ 0 ↔ (t,y) ∈ Ω
    by_cases inner : abs (|t| - 3) < δ
    · have e : glue Ψ Φ θ (t,y) = Φ (t,y) := by simp [glue,core t inner]
      rw [e]
      exact (S.mem t y (by linarith)).symm
    · have off := S.refMem t y (not_lt.mp inner)
      by_cases zero : θ t = 0
      · have e : glue Ψ Φ θ (t,y) = Ψ (t,y) := by simp [glue,zero]
        rw [e]
        exact off.symm
      · rw [glue_le_iff C.nonneg C.le_one (off.symm.trans (S.mem t y (S.band C zero)))]
        exact off.symm
  have refBody : {p | glue Ψ Φ (fun _ => 0) p ≤ 0} = {p | Ψ p ≤ 0} := by
    ext p
    simp [glue]
  have hw : 0 < δ / 8 := by positivity
  have hmb : 3 - 7 * δ / 4 ≤ 3 + 2 * δ := by linarith
  obtain ⟨A,hA⟩ := (S.axialCap C).exists_diffeomorph (S.axialCap Cl) hw hmb (by
    intro t y ht
    have zero : χr t = 0 := by
      by_contra ne
      have h := abs_lt.mp (right ne)
      linarith
    simp [glue,θ,zero])
  obtain ⟨B,hB⟩ := AxialCap.exists_diffeomorph_left (S.axialCap_mirror Cl)
    (S.axialCap_mirror C0) hw hmb (by
    intro t y ht
    have zero : χl t = 0 := by
      by_contra ne
      have h := abs_lt.mp (left ne)
      linarith
    simp [glue,zero])
  refine ⟨B.symm.trans A.symm,?_⟩
  rw [Diffeomorph.coe_trans,image_comp,← refBody,← hB,B.symm_image_image,← hA,
    A.symm_image_image,body]

end Glued

/-- **Lemma 9.4 with overhanging seam cross-sections.** The capped body is
a disk if, in the two seam bands, the axial projection has no critical
point on its boundary: the transverse derivative of a defining function is
nonzero on the zero level. Neither a sign of the radial derivative nor a
point of the axis inside the cross-sections is assumed. -/
theorem disk_of_axial_submersion_seams (Ω : Set P) (compact : IsCompact Ω) {δ : ℝ}
    (hd : 0 < δ) (small : δ ≤ 1/4)
    (outside : ∀ t x, δ ≤ abs (|t| - 3) → ((t,x) ∈ Ω ↔ (t,x) ∈ handleBody m))
    (Φ : P → ℝ) (smooth : ∀ t x, abs (|t| - 3) < 2 * δ → ContDiffAt ℝ ∞ Φ (t,x))
    (section_mem : ∀ t x, abs (|t| - 3) < 2 * δ → ((t,x) ∈ Ω ↔ Φ (t,x) ≤ 0))
    (submersion : ∀ t x, abs (|t| - 3) < 2 * δ → Φ (t,x) = 0 →
      fderiv ℝ (fun y : E => Φ (t,y)) x ≠ 0) :
    ∃ Ψ : Ambient (m+1) ≃ₘ[ℝ] P, Ψ '' closedBall 0 1 = Ω := by
  obtain ⟨D,q,sq,pos,outer,ref,off⟩ := exists_reference (m := m) hd small
  have refSet : {p : P | refFn q p ≤ 0} = D '' closedBall 0 1 := by
    ext ⟨t,y⟩
    exact (ref t y).symm
  have S : SeamData δ Ω (refFn q) Φ := {
    hd := hd
    small := small
    compact := compact
    refSmooth := contDiff_refFn sq
    refCompact := by
      rw [refSet]
      exact (isCompact_closedBall _ _).image D.continuous
    refRegular := refFn_regular pos outer hd small sq
    refSlice := by
      intro t y ht zero
      apply refFn_slice_ne_zero
      rintro rfl
      have h : ‖(0:E)‖^2 - q t = 0 := zero
      simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub,
        neg_eq_zero] at h
      linarith [pos t ht]
    refRight := by
      intro t y ht
      rw [refFn_axial_right outer hd sq y ht]
      linarith
    refLeft := by
      intro t y ht
      rw [refFn_axial_left outer hd sq y ht]
      linarith
    refMem := fun t y far => (outside t y far).trans ((off t y far).symm.trans (ref t y))
    smooth := smooth
    mem := section_mem
    submersion := submersion }
  obtain ⟨H,hH⟩ := S.exists_diffeomorph
  refine ⟨D.trans H,?_⟩
  rw [Diffeomorph.coe_trans,image_comp,← refSet,hH]

end Handle

end ExtendibilityPaper.SectionNine.BridgeAxialSubmersion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.fderiv_pos_smul_of_same_sublevel,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.glue_slice_ne_zero,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.exists_reference,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.refFn_regular,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.SeamData.axialCap,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.SeamData.axialCap_mirror,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.SeamData.exists_diffeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.disk_of_axial_submersion_seams] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeAxialSubmersion.disk_of_axial_submersion_seams
