import Mathlib.Analysis.Calculus.MeanValue
import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Curvature bounds control normal variation along a curve

The mean value theorem converts the pointwise curvature estimate
`R * ‖normalVelocity‖ ≤ ‖ambientVelocity‖` and a speed bound into the
quantitative estimate `‖normal t - normal 0‖ ≤ speed * t / R`.
Derivatives within the closed interval allow one-sided endpoint derivatives.
The speed-two, time-`R / 8` corollary keeps the normal within `1 / 4` of its
initial value, strictly inside the radius-`1 / 2` cap used in continuation.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Curvature and speed control, using derivatives within the closed time
interval. The velocity in the curvature bound is allowed to be supplied by
any differentiable ambient curve. -/
theorem normalVariation_le_of_hasDerivWithinAt
    {normal normalVelocity ambientVelocity : ℝ → E} {R speed T : ℝ}
    (hR : 0 < R)
    (hnormal : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt normal (normalVelocity t) (Icc 0 T) t)
    (hcurvature : ∀ t ∈ Ico 0 T, R * ‖normalVelocity t‖ ≤ ‖ambientVelocity t‖)
    (hspeed : ∀ t ∈ Ico 0 T, ‖ambientVelocity t‖ ≤ speed)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normal t - normal 0‖ ≤ speed * t / R := by
  have hbound : ∀ s ∈ Ico 0 T, ‖normalVelocity s‖ ≤ speed / R := by
    intro s hs
    apply (le_div_iff₀ hR).mpr
    simpa only [mul_comm] using (hcurvature s hs).trans (hspeed s hs)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hnormal hbound t ht
  calc
    _ ≤ (speed / R) * (t - 0) := h
    _ = _ := by ring

/-- The same estimate with ordinary derivatives at every time, retaining
the actual ambient-curve velocity in the hypotheses. -/
theorem normalVariation_le_of_hasDerivAt
    {pos normal posVelocity normalVelocity : ℝ → E} {R speed T : ℝ}
    (hR : 0 < R)
    (hpos : ∀ t ∈ Icc 0 T, HasDerivAt pos (posVelocity t) t)
    (hnormal : ∀ t ∈ Icc 0 T, HasDerivAt normal (normalVelocity t) t)
    (hcurvature : ∀ t ∈ Ico 0 T, R * ‖deriv normal t‖ ≤ ‖deriv pos t‖)
    (hspeed : ∀ t ∈ Ico 0 T, ‖posVelocity t‖ ≤ speed)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normal t - normal 0‖ ≤ speed * t / R := by
  apply normalVariation_le_of_hasDerivWithinAt hR
    (fun s hs ↦ (hnormal s hs).hasDerivWithinAt) (ambientVelocity := posVelocity)
    ?_ hspeed ht
  intro s hs
  simpa only [(hnormal s (Ico_subset_Icc_self hs)).deriv,
    (hpos s (Ico_subset_Icc_self hs)).deriv] using hcurvature s hs

/-- An ambient speed at most two and travel time at most `R / 8`
keep the normal within a quarter of its initial value. -/
theorem normalVariation_le_quarter
    {normal normalVelocity ambientVelocity : ℝ → E} {R T : ℝ}
    (hR : 0 < R)
    (hnormal : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt normal (normalVelocity t) (Icc 0 T) t)
    (hcurvature : ∀ t ∈ Ico 0 T, R * ‖normalVelocity t‖ ≤ ‖ambientVelocity t‖)
    (hspeed : ∀ t ∈ Ico 0 T, ‖ambientVelocity t‖ ≤ 2)
    (hT : T ≤ R / 8) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normal t - normal 0‖ ≤ (1 : ℝ) / 4 := by
  have h := normalVariation_le_of_hasDerivWithinAt hR hnormal hcurvature hspeed ht
  apply h.trans
  apply (div_le_iff₀ hR).mpr
  linarith [ht.2]

/-- The quarter-cap bound has a strict margin before the half-cap boundary. -/
theorem normalVariation_lt_half
    {normal normalVelocity ambientVelocity : ℝ → E} {R T : ℝ}
    (hR : 0 < R)
    (hnormal : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt normal (normalVelocity t) (Icc 0 T) t)
    (hcurvature : ∀ t ∈ Ico 0 T, R * ‖normalVelocity t‖ ≤ ‖ambientVelocity t‖)
    (hspeed : ∀ t ∈ Ico 0 T, ‖ambientVelocity t‖ ≤ 2)
    (hT : T ≤ R / 8) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normal t - normal 0‖ < (1 : ℝ) / 2 := by
  have h := normalVariation_le_quarter hR hnormal hcurvature hspeed hT ht
  linarith

end Curves

section ImmersedBoundary

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- The manifold chain rule gives the actual ambient velocity of a curve
on the immersed boundary, including one-sided derivatives in time. -/
theorem boundaryCurve_hasDerivWithinAt (f : ImmersedRegion d M N)
    {curve : ℝ → N} {s : Set ℝ} {t : ℝ}
    {curveDerivative : ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1))
      curve s t curveDerivative) :
    HasDerivWithinAt (fun u ↦ f.boundaryMap (curve u))
      (f.boundaryDerivative (curve t) (curveDerivative 1)) s t := by
  have hf := f.boundaryMap.contMDiff.mdifferentiableAt (x := curve t) (by simp)
  have hc : HasFDerivWithinAt (fun u ↦ f.boundaryMap (curve u))
      ((f.boundaryDerivative (curve t)).comp curveDerivative) s t :=
    (hf.hasMFDerivAt.comp_hasMFDerivWithinAt t hcurve).hasFDerivWithinAt
  exact hc.hasDerivWithinAt

/-- The normal velocity along a boundary curve is the shape derivative
applied to the curve's tangent velocity. -/
theorem normalCurve_hasDerivWithinAt {f : ImmersedRegion d M N} (normal : f.UnitNormal)
    {curve : ℝ → N} {s : Set ℝ} {t : ℝ}
    {curveDerivative : ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1))
      curve s t curveDerivative) :
    HasDerivWithinAt (fun u ↦ normal.map (curve u))
      (normal.derivative (curve t) (curveDerivative 1)) s t := by
  have hn := normal.map.contMDiff.mdifferentiableAt (x := curve t) (by simp)
  have hc : HasFDerivWithinAt (fun u ↦ normal.map (curve u))
      ((normal.derivative (curve t)).comp curveDerivative) s t :=
    (hn.hasMFDerivAt.comp_hasMFDerivWithinAt t hcurve).hasFDerivWithinAt
  exact hc.hasDerivWithinAt

/-- The geometric curvature hypothesis supplies the normal-velocity bound
along an actual differentiable curve on the boundary. -/
theorem CurvatureBound.normalVariation_le
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R speed T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ t ∈ Icc 0 T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 T) t (curveDerivative t))
    (hspeed : ∀ t ∈ Ico 0 T,
      ‖f.boundaryDerivative (curve t) (curveDerivative t 1)‖ ≤ speed)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normal.map (curve t) - normal.map (curve 0)‖ ≤ speed * t / R := by
  apply normalVariation_le_of_hasDerivWithinAt hR
    (fun s hs ↦ normalCurve_hasDerivWithinAt normal (hcurve s hs))
    (ambientVelocity := fun s ↦ f.boundaryDerivative (curve s) (curveDerivative s 1))
    (fun s _ ↦ hcurvature (curve s) (curveDerivative s 1)) hspeed ht

/-- The quantitative quarter-cap estimate for an actual boundary path. -/
theorem CurvatureBound.normalVariation_le_quarter
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ t ∈ Icc 0 T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 T) t (curveDerivative t))
    (hspeed : ∀ t ∈ Ico 0 T,
      ‖f.boundaryDerivative (curve t) (curveDerivative t 1)‖ ≤ 2)
    (hT : T ≤ R / 8) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normal.map (curve t) - normal.map (curve 0)‖ ≤ (1 : ℝ) / 4 := by
  have h := hcurvature.normalVariation_le hR hcurve hspeed ht
  have hquarter : (2 : ℝ) * t / R ≤ 1 / 4 := by
    apply (div_le_iff₀ hR).mpr
    linarith [ht.2]
  exact h.trans hquarter

/-- A speed-two lifted boundary path of length at most `R / 8` remains
strictly inside the normal cap of radius `1 / 2`. -/
theorem CurvatureBound.normalVariation_lt_half
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    {curve : ℝ → N}
    {curveDerivative : (t : ℝ) → ℝ →L[ℝ] TangentSpace (𝓡 (d - 1)) (curve t)}
    (hcurve : ∀ t ∈ Icc 0 T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc 0 T) t (curveDerivative t))
    (hspeed : ∀ t ∈ Ico 0 T,
      ‖f.boundaryDerivative (curve t) (curveDerivative t 1)‖ ≤ 2)
    (hT : T ≤ R / 8) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖normal.map (curve t) - normal.map (curve 0)‖ < (1 : ℝ) / 2 := by
  have h := hcurvature.normalVariation_le_quarter hR hcurve hspeed hT ht
  linarith

end ImmersedRegion

end ImmersedBoundary

end ExtendibilityPaper.Geometry
