import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChange
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth union of two regular bodies.

The ramp is a smooth function on the line which vanishes on `(-∞,-1]`, is
the identity on `[1,∞)` and has slope between zero and one. For two
functions `W` and `C` the smooth union `W - σ ramp ((W - C)/σ)` equals `W`
where `W ≤ C - σ` and `C` where `C ≤ W - σ`. Its derivative is everywhere a
convex combination of the derivatives of `W` and `C`. Hence its zero set is
transverse to every direction which is outward for both `W` and `C`, with
no condition on the size of the two derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology MeasureTheory
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

/-- The primitive of the smooth transition. -/
def rampPrimitive (v : ℝ) : ℝ := ∫ x in (0:ℝ)..v, Real.smoothTransition x

theorem hasDerivAt_rampPrimitive (v : ℝ) :
    HasDerivAt rampPrimitive (Real.smoothTransition v) v :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 v).hasDerivAt

theorem contDiff_rampPrimitive : ContDiff ℝ ∞ rampPrimitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun v => (hasDerivAt_rampPrimitive v).differentiableAt,?_⟩
  have eq : deriv rampPrimitive=Real.smoothTransition :=
    funext fun v => (hasDerivAt_rampPrimitive v).deriv
  rw [eq]
  exact Real.smoothTransition.contDiff

theorem rampPrimitive_of_nonpos {v : ℝ} (h : v ≤ 0) : rampPrimitive v=0 := by
  have eq : EqOn Real.smoothTransition (fun _ => (0:ℝ)) (uIcc 0 v) := fun x hx => by
    rw [uIcc_of_ge h] at hx
    exact Real.smoothTransition.zero_of_nonpos hx.2
  rw [rampPrimitive,intervalIntegral.integral_congr eq]
  simp

theorem rampPrimitive_nonneg (v : ℝ) : 0 ≤ rampPrimitive v := by
  rcases le_total v 0 with h|h
  · rw [rampPrimitive_of_nonpos h]
  · exact intervalIntegral.integral_nonneg h fun u _ => Real.smoothTransition.nonneg u

theorem rampPrimitive_le {v : ℝ} (h : 0 ≤ v) : rampPrimitive v ≤ v := by
  have mono := intervalIntegral.integral_mono_on (μ:=volume) h
    (Real.smoothTransition.continuous.intervalIntegrable 0 v)
    ((continuous_const (y:=(1:ℝ))).intervalIntegrable 0 v)
    (fun x _ => Real.smoothTransition.le_one x)
  simpa [rampPrimitive] using mono

theorem rampPrimitive_of_one_le {v : ℝ} (h : 1 ≤ v) :
    rampPrimitive v=rampPrimitive 1+(v-1) := by
  have split := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (Real.smoothTransition.continuous.intervalIntegrable 0 1)
    (Real.smoothTransition.continuous.intervalIntegrable 1 v)
  have eq : EqOn Real.smoothTransition (fun _ => (1:ℝ)) (uIcc 1 v) := fun x hx => by
    rw [uIcc_of_le h] at hx
    exact Real.smoothTransition.one_of_one_le hx.1
  have tail : ∫ x in (1:ℝ)..v, Real.smoothTransition x=v-1 := by
    rw [intervalIntegral.integral_congr eq]
    simp
  rw [rampPrimitive,←split,tail]
  rfl

/-- The ramp. -/
def ramp (u : ℝ) : ℝ := rampPrimitive (u+(1-rampPrimitive 1))

/-- The slope of the ramp. -/
def rampSlope (u : ℝ) : ℝ := Real.smoothTransition (u+(1-rampPrimitive 1))

theorem hasDerivAt_ramp (u : ℝ) : HasDerivAt ramp (rampSlope u) u := by
  have h := (hasDerivAt_rampPrimitive (u+(1-rampPrimitive 1))).comp u
    ((hasDerivAt_id u).add_const (1-rampPrimitive 1))
  rw [mul_one] at h
  exact h

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_rampPrimitive.comp (contDiff_id.add contDiff_const)

theorem rampSlope_nonneg (u : ℝ) : 0 ≤ rampSlope u := Real.smoothTransition.nonneg _

theorem rampSlope_le_one (u : ℝ) : rampSlope u ≤ 1 := Real.smoothTransition.le_one _

private theorem unit_nonneg : 0 ≤ rampPrimitive 1 := rampPrimitive_nonneg 1

private theorem unit_le : rampPrimitive 1 ≤ 1 := rampPrimitive_le zero_le_one

theorem ramp_of_le_neg_one {u : ℝ} (h : u ≤ -1) : ramp u=0 :=
  rampPrimitive_of_nonpos (by linarith [unit_nonneg])

theorem ramp_of_one_le {u : ℝ} (h : 1 ≤ u) : ramp u=u := by
  rw [ramp,rampPrimitive_of_one_le (by linarith [unit_le])]
  ring

theorem ramp_nonneg (u : ℝ) : 0 ≤ ramp u := rampPrimitive_nonneg _

theorem ramp_le (u : ℝ) : ramp u ≤ max u 0+1 := by
  rcases le_total (u+(1-rampPrimitive 1)) 0 with h|h
  · rw [ramp,rampPrimitive_of_nonpos h]
    linarith [le_max_right u 0]
  · have := rampPrimitive_le h
    rw [ramp]
    linarith [le_max_left u 0,unit_nonneg]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The smooth union of the nonpositive sets of `W` and `C` at scale `σ`. -/
def smoothUnion (σ : ℝ) (W C : X → ℝ) (q : X) : ℝ := W q-σ*ramp (σ⁻¹*(W q-C q))

/-- The weight of `C` in the derivative of the smooth union. -/
def unionWeight (σ : ℝ) (W C : X → ℝ) (q : X) : ℝ := rampSlope (σ⁻¹*(W q-C q))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem smoothUnion_of_le {σ : ℝ} (hσ : 0<σ) {W C : X → ℝ} {q : X} (h : W q-C q ≤ -σ) :
    smoothUnion σ W C q=W q := by
  have arg : σ⁻¹*(W q-C q) ≤ -1 := by
    rw [inv_mul_le_iff₀ hσ]
    linarith
  rw [smoothUnion,ramp_of_le_neg_one arg,mul_zero,sub_zero]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem smoothUnion_of_ge {σ : ℝ} (hσ : 0<σ) {W C : X → ℝ} {q : X} (h : σ ≤ W q-C q) :
    smoothUnion σ W C q=C q := by
  have arg : 1 ≤ σ⁻¹*(W q-C q) := by
    rw [le_inv_mul_iff₀ hσ]
    linarith
  rw [smoothUnion,ramp_of_one_le arg,←mul_assoc,mul_inv_cancel₀ hσ.ne']
  ring

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem smoothUnion_le {σ : ℝ} (hσ : 0<σ) (W C : X → ℝ) (q : X) : smoothUnion σ W C q ≤ W q := by
  have := mul_nonneg hσ.le (ramp_nonneg (σ⁻¹*(W q-C q)))
  rw [smoothUnion]
  linarith

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem smoothUnion_ge {σ : ℝ} (hσ : 0<σ) (W C : X → ℝ) (q : X) :
    min (W q) (C q)-σ ≤ smoothUnion σ W C q := by
  have bound := mul_le_mul_of_nonneg_left (ramp_le (σ⁻¹*(W q-C q))) hσ.le
  have cancel : σ*(σ⁻¹*(W q-C q))=W q-C q := by
    rw [←mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul]
  rw [smoothUnion]
  rcases le_total 0 (W q-C q) with h|h
  · have arg : 0 ≤ σ⁻¹*(W q-C q) := mul_nonneg (inv_nonneg.mpr hσ.le) h
    rw [max_eq_left arg,mul_add,cancel,mul_one] at bound
    linarith [min_le_right (W q) (C q)]
  · have arg : σ⁻¹*(W q-C q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hσ.le) h
    rw [max_eq_right arg,zero_add,mul_one] at bound
    linarith [min_le_left (W q) (C q)]

/-- The derivative of the smooth union is the convex combination of the
derivatives of `W` and `C` with weight `unionWeight`. -/
theorem hasFDerivAt_smoothUnion {σ : ℝ} (hσ : σ≠0) {W C : X → ℝ} {q : X} {W' C' : X →L[ℝ] ℝ}
    (dW : HasFDerivAt W W' q) (dC : HasFDerivAt C C' q) :
    HasFDerivAt (smoothUnion σ W C)
      ((1-unionWeight σ W C q) • W'+unionWeight σ W C q • C') q := by
  have inner : HasFDerivAt (fun p => σ⁻¹*(W p-C p)) (σ⁻¹ • (W'-C')) q :=
    (dW.sub dC).const_mul σ⁻¹
  have outer := HasDerivAt.comp_hasFDerivAt (h₂:=ramp) q (hasDerivAt_ramp (σ⁻¹*(W q-C q))) inner
  refine (dW.sub (outer.const_mul σ)).congr_fderiv ?_
  ext v
  change W' v-σ*(rampSlope (σ⁻¹*(W q-C q))*(σ⁻¹*(W' v-C' v)))=
    (1-rampSlope (σ⁻¹*(W q-C q)))*W' v+rampSlope (σ⁻¹*(W q-C q))*C' v
  field_simp
  ring

/-- A direction which is outward for both functions is outward for their
smooth union. -/
theorem smoothUnion_outward {σ : ℝ} (W C : X → ℝ) (q : X) {W' C' : X →L[ℝ] ℝ} {v : X}
    (hW : 0<W' v) (hC : 0<C' v) :
    0<((1-unionWeight σ W C q) • W'+unionWeight σ W C q • C') v := by
  have lo : 0 ≤ unionWeight σ W C q := rampSlope_nonneg _
  have hi : unionWeight σ W C q ≤ 1 := rampSlope_le_one _
  change 0<(1-unionWeight σ W C q)*W' v+unionWeight σ W C q*C' v
  nlinarith [mul_nonneg lo hC.le,mul_nonneg (sub_nonneg.mpr hi) hW.le,
    mul_pos (show (0:ℝ)<1/2 by norm_num) hW,mul_pos (show (0:ℝ)<1/2 by norm_num) hC]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.contDiff_ramp,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ramp_le,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.hasFDerivAt_smoothUnion,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.smoothUnion_outward] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.hasFDerivAt_smoothUnion
