import ExtendibilityPaper.Geometry.RoundedGraphLensData
import ExtendibilityPaper.Geometry.RoundedLensTransversality

/-! # Regularity of the actual rounded graph-lens boundary

The nested smooth maximum supplies its actual convex derivative weights.
The two cap constraints cannot both be near zero because their sum is at
most `-2b`. Thus every zero-level derivative is a side derivative, a cap
derivative, or a quantitatively transverse blend of one side and one cap.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric ContinuousLinearMap
open scoped NNReal ContDiff

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal derivative of the nested two-cap smoothing, written using
its left weights; the right weights are exactly their complements. -/
def roundedLensDerivative (α γ : ℝ) (A L U : E →L[ℝ] ℝ) :
    WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
  sideCapDerivative α A (γ • L - (1-γ) • U) (1-2*γ)

private theorem blend_norm_of_zero {η s t : ℝ} (hη : 0 < η)
    (hz : smoothMaximum η s t = 0) (A W : E →L[ℝ] ℝ)
    (hA : -2*η ≤ s → s ≤ 0 → (1/2 : ℝ) ≤ ‖A‖)
    (hW : ‖W‖ ≤ 1) {ε : ℝ} (hε : |ε| = 1) :
    (1/5 : ℝ) ≤ ‖sideCapDerivative (smoothMaximumLeftWeight η s t) A W ε‖ := by
  have hw := smoothMaximum_weights hη s t
  have hs : s ≤ 0 := (le_max_left s t).trans ((max_le_smoothMaximum hη s t).trans_eq hz)
  by_cases hside : -2*η ≤ s
  · exact sideCapDerivative_norm_ge_fifth A W hw.1 hw.2.1 (hA hside hs) hW hε
  · have ht : -η/2 ≤ t := by
      have hmax := smoothMaximum_le_max_add hη s t
      rw [hz] at hmax
      rcases le_total s t with hst | hts
      · rw [max_eq_right hst] at hmax
        linarith
      · rw [max_eq_left hts] at hmax
        linarith
    have halpha := (smoothMaximum_weights_of_right hη (by linarith : η ≤ t-s)).1
    rw [halpha]
    have h := sideCapDerivative_vertical_bound A W (by norm_num : (0:ℝ) ≤ 1) hε
    norm_num at h
    linarith

/-- Quantitative nonvanishing follows from the actual nested maximum and
the separated cap values, not from an assumed gradient certificate. -/
theorem roundedLensDerivative_norm_ge_fifth {η s l u : ℝ} (hη : 0 < η)
    (hsum : l+u ≤ -8*η) (hz : smoothMaximum η s (smoothMaximum η l u) = 0)
    (A L U : E →L[ℝ] ℝ)
    (hA : -2*η ≤ s → s ≤ 0 → (1/2:ℝ) ≤ ‖A‖)
    (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) :
    (1/5:ℝ) ≤ ‖roundedLensDerivative
      (smoothMaximumLeftWeight η s (smoothMaximum η l u))
      (smoothMaximumLeftWeight η l u) A L U‖ := by
  let t := smoothMaximum η l u
  let α := smoothMaximumLeftWeight η s t
  let γ := smoothMaximumLeftWeight η l u
  change (1/5:ℝ) ≤ ‖roundedLensDerivative α γ A L U‖
  have hs : s ≤ 0 := (le_max_left s t).trans ((max_le_smoothMaximum hη s t).trans_eq hz)
  by_cases hc : max l u ≤ -2*η
  · have ht : t ≤ -3*η/2 := by
      have h := smoothMaximum_le_max_add hη l u
      change t ≤ max l u+η/2 at h
      linarith
    have hslower : -η/2 ≤ s := by
      have h := smoothMaximum_le_max_add hη s t
      rw [hz] at h
      rcases le_total t s with hts | hst
      · rw [max_eq_left hts] at h
        linarith
      · rw [max_eq_right hst] at h
        linarith
    have ha : α = 1 := (smoothMaximum_weights_of_left hη (by linarith : η ≤ s-t)).1
    have he : roundedLensDerivative α γ A L U = sideCapDerivative 1 A 0 1 := by
      rw [ha]
      apply ContinuousLinearMap.ext
      intro z
      simp [roundedLensDerivative]
    rw [he]
    exact sideCapDerivative_norm_ge_fifth A 0 (by norm_num) (by norm_num)
      (hA (by linarith) hs) (by simp) (by norm_num)
  · have hchoice : γ = 1 ∨ γ = 0 := by
      rcases le_total u l with hul | hlu
      · rw [max_eq_left hul] at hc
        exact Or.inl (smoothMaximum_weights_of_left hη (by linarith : η ≤ l-u)).1
      · rw [max_eq_right hlu] at hc
        exact Or.inr (smoothMaximum_weights_of_right hη (by linarith : η ≤ u-l)).1
    rcases hchoice with hg | hg
    · have he : roundedLensDerivative α γ A L U = sideCapDerivative α A L (-1) := by
        norm_num [roundedLensDerivative, hg]
      rw [he]
      exact blend_norm_of_zero hη hz A L hA hL (by norm_num)
    · have he : roundedLensDerivative α γ A L U = sideCapDerivative α A (-U) 1 := by
        simp [roundedLensDerivative, hg]
      rw [he]
      exact blend_norm_of_zero hη hz A (-U) hA (by simpa only [norm_neg] using hU) (by norm_num)

/-- Chain rule for the same smooth maximum, exposing its true weights. -/
theorem hasFDerivAt_smoothMaximum_comp (η : ℝ) {f g : E → ℝ} {x : E}
    {F G : E →L[ℝ] ℝ} (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x) :
    HasFDerivAt (fun y => smoothMaximum η (f y) (g y))
      (smoothMaximumLeftWeight η (f x) (g x) • F +
        smoothMaximumRightWeight η (f x) (g x) • G) x := by
  have h := (smoothMaximum_hasFDerivAt η (f x, g x)).comp x (hf.prodMk hg)
  have he : (smoothMaximumLeftWeight η (f x) (g x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      smoothMaximumRightWeight η (f x) (g x) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (F.prod G) = smoothMaximumLeftWeight η (f x) (g x) • F +
        smoothMaximumRightWeight η (f x) (g x) • G := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  rw [he] at h
  exact h

/-- Actual derivative of the rounded lens at any differentiability point. -/
theorem roundedGraphLensFunction_hasFDerivAt (η b : ℝ) {ψ lower upper : E → ℝ}
    (p : WithLp 2 (E × ℝ)) {A L U : E →L[ℝ] ℝ}
    (hψ : HasFDerivAt ψ A p.fst) (hl : HasFDerivAt lower L p.fst)
    (hu : HasFDerivAt upper U p.fst) :
    HasFDerivAt (roundedGraphLensFunction η b ψ lower upper)
      (roundedLensDerivative
        (smoothMaximumLeftWeight η (ψ p.fst)
          (smoothMaximum η (lower p.fst-b-p.snd) (p.snd-upper p.fst-b)))
        (smoothMaximumLeftWeight η (lower p.fst-b-p.snd) (p.snd-upper p.fst-b)) A L U) p := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
  let H := (ContinuousLinearMap.fst ℝ E ℝ).comp e
  let V := (ContinuousLinearMap.snd ℝ E ℝ).comp e
  have hh : HasFDerivAt (fun q : WithLp 2 (E × ℝ) => q.fst) H p := H.hasFDerivAt
  have hv : HasFDerivAt (fun q : WithLp 2 (E × ℝ) => q.snd) V p := V.hasFDerivAt
  have hs := hψ.comp p hh
  have hl' := ((hl.comp p hh).sub_const b).sub hv
  have hu' := (hv.sub (hu.comp p hh)).sub_const b
  have hi := hasFDerivAt_smoothMaximum_comp η hl' hu'
  have ho := hasFDerivAt_smoothMaximum_comp η hs hi
  let l := lower p.fst-b-p.snd
  let u := p.snd-upper p.fst-b
  let t := smoothMaximum η l u
  let α := smoothMaximumLeftWeight η (ψ p.fst) t
  let β := smoothMaximumRightWeight η (ψ p.fst) t
  let γ := smoothMaximumLeftWeight η l u
  let δ := smoothMaximumRightWeight η l u
  have hβ : β = 1-α := by
    dsimp [β, α, smoothMaximumLeftWeight, smoothMaximumRightWeight]
    ring
  have hδ : δ = 1-γ := by
    dsimp [δ, γ, smoothMaximumLeftWeight, smoothMaximumRightWeight]
    ring
  have he : α • A.comp H + β • (γ • (L.comp H-V) + δ • (V-U.comp H)) =
      roundedLensDerivative α γ A L U := by
    apply ContinuousLinearMap.ext
    intro z
    change α*A (H z)+β*(γ*(L (H z)-V z)+δ*(V z-U (H z))) = _
    rw [roundedLensDerivative, sideCapDerivative_apply, hβ, hδ]
    change α*A z.fst+(1-α)*(γ*(L z.fst-z.snd)+(1-γ)*(z.snd-U z.fst)) =
      α*A z.fst+(1-α)*(γ*L z.fst-(1-γ)*U z.fst)+(1-α)*(1-2*γ)*z.snd
    ring
  change HasFDerivAt (roundedGraphLensFunction η b ψ lower upper)
    (α • A.comp H + β • (γ • (L.comp H-V) + δ • (V-U.comp H))) p at ho
  rw [he] at ho
  exact ho

/-- Pointwise regularity of the actual defining function. Only the side
derivative in its relevant thin strip and the two cap derivatives at this
point enter the estimate. No regularity certificate for the lens is assumed. -/
theorem roundedGraphLensFunction_fderiv_norm_ge_fifth {η b : ℝ}
    (hη : 0 < η) (hb : 4*η ≤ b) {ψ lower upper : E → ℝ}
    (p : WithLp 2 (E × ℝ))
    (hψ : DifferentiableAt ℝ ψ p.fst) (hl : DifferentiableAt ℝ lower p.fst)
    (hu : DifferentiableAt ℝ upper p.fst)
    (horder : lower p.fst ≤ upper p.fst)
    (hside : -2*η ≤ ψ p.fst → ψ p.fst ≤ 0 → (1/2:ℝ) ≤ ‖fderiv ℝ ψ p.fst‖)
    (hL : ‖fderiv ℝ lower p.fst‖ ≤ 1) (hU : ‖fderiv ℝ upper p.fst‖ ≤ 1)
    (hz : roundedGraphLensFunction η b ψ lower upper p = 0) :
    (1/5:ℝ) ≤ ‖fderiv ℝ (roundedGraphLensFunction η b ψ lower upper) p‖ := by
  rw [(roundedGraphLensFunction_hasFDerivAt η b p hψ.hasFDerivAt hl.hasFDerivAt hu.hasFDerivAt).fderiv]
  exact roundedLensDerivative_norm_ge_fifth hη (by linarith) hz
    (fderiv ℝ ψ p.fst) (fderiv ℝ lower p.fst) (fderiv ℝ upper p.fst) hside hL hU

theorem roundedGraphLensFunction_fderiv_ne_zero {η b : ℝ}
    (hη : 0 < η) (hb : 4*η ≤ b) {ψ lower upper : E → ℝ}
    (p : WithLp 2 (E × ℝ))
    (hψ : DifferentiableAt ℝ ψ p.fst) (hl : DifferentiableAt ℝ lower p.fst)
    (hu : DifferentiableAt ℝ upper p.fst)
    (horder : lower p.fst ≤ upper p.fst)
    (hside : -2*η ≤ ψ p.fst → ψ p.fst ≤ 0 → (1/2:ℝ) ≤ ‖fderiv ℝ ψ p.fst‖)
    (hL : ‖fderiv ℝ lower p.fst‖ ≤ 1) (hU : ‖fderiv ℝ upper p.fst‖ ≤ 1)
    (hz : roundedGraphLensFunction η b ψ lower upper p = 0) :
    fderiv ℝ (roundedGraphLensFunction η b ψ lower upper) p ≠ 0 := by
  have h := roundedGraphLensFunction_fderiv_norm_ge_fifth hη hb p hψ hl hu horder hside hL hU hz
  intro he
  rw [he, norm_zero] at h
  norm_num at h

/-- Convenient whole-level form for smooth graph data. All quantitative
assumptions concern the original three scalar constraints. -/
theorem roundedGraphLensFunction_level_regular {η b : ℝ}
    (hη : 0 < η) (hb : 4*η ≤ b) {ψ lower upper : E → ℝ}
    (hψ : Differentiable ℝ ψ) (hl : Differentiable ℝ lower)
    (hu : Differentiable ℝ upper)
    (horder : ∀ z, lower z ≤ upper z)
    (hside : ∀ z, -2*η ≤ ψ z → ψ z ≤ 0 → (1/2:ℝ) ≤ ‖fderiv ℝ ψ z‖)
    (hL : ∀ z, ‖fderiv ℝ lower z‖ ≤ 1) (hU : ∀ z, ‖fderiv ℝ upper z‖ ≤ 1) :
    ∀ p : WithLp 2 (E × ℝ), roundedGraphLensFunction η b ψ lower upper p = 0 →
      (1/5:ℝ) ≤ ‖fderiv ℝ (roundedGraphLensFunction η b ψ lower upper) p‖ := by
  intro p hz
  exact roundedGraphLensFunction_fderiv_norm_ge_fifth hη hb p
    (hψ p.fst) (hl p.fst) (hu p.fst) (horder p.fst) (hside p.fst) (hL p.fst) (hU p.fst) hz

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.roundedLensDerivative_norm_ge_fifth,
      ``ExtendibilityPaper.Geometry.hasFDerivAt_smoothMaximum_comp,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_hasFDerivAt,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_fderiv_norm_ge_fifth,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_fderiv_ne_zero,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_level_regular] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
