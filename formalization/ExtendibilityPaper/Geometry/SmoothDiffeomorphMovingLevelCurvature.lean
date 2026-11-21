import ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel
import ExtendibilityPaper.Geometry.SmoothLevelFamilyNormal

/-! # A common curvature radius for actual transported regular levels

The original compact regular level is moved by the actual smooth family of
diffeomorphisms. Joint inverse smoothness, regularity of the transported
function, and compactness of the moving locus give a bound for its actual
unit-normal derivative. A single positive radius follows from that bound.
-/
noncomputable section
open Set
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (H : P → E ≃ₘ[ℝ] E) (g : E → ℝ)
variable (hH : ContDiff ℝ ∞ (fun p : P×E => H p.1 p.2)) (hg : ContDiff ℝ ∞ g)
variable {K : Set P} (hK : IsCompact K) {a : ℝ}
variable (hlevel : IsCompact {x | g x=a})
variable (hreg : ∀x, g x=a → 0<‖fderiv ℝ g x‖)

include hH hg hK hlevel hreg in
/-- The actual normal derivatives are uniformly bounded on the actual compact
moving level, with no normal-field or derivative-bound premise. -/
theorem exists_uniform_normalDerivative_bound :
    ∃B : ℝ, 0<B ∧ ∀t∈K, ∀z, function H g t z=a →
      ‖fderiv ℝ (SmoothLevel.normal (function H g t)) z‖≤B := by
  have hregular : ∀p∈{p : P×E | p.1∈K ∧ function H g p.1 p.2=a},
      0<‖fderiv ℝ (fun z => function H g p.1 z) p.2‖ :=
    fun p hp => regular_level H g hg hreg p.1 p.2 hp.2
  obtain ⟨B,hB,hbound⟩ := SmoothLevelFamily.exists_pos_bound_fderiv_normal
    (contDiff_joint H g hH hg) (isCompact_locus H g hH hK hlevel) hregular
  exact ⟨B,hB,fun t ht z hz => hbound (t,z) ⟨ht,hz⟩⟩

include hH hg hK hlevel hreg in
/-- One positive radius satisfies the operator-norm curvature inequality for
every parameter in the original compact set and every point of its moved level. -/
theorem exists_uniform_curvatureRadius :
    ∃r : ℝ, 0<r ∧ ∀t∈K, ∀z, function H g t z=a →
      r*‖fderiv ℝ (SmoothLevel.normal (function H g t)) z‖≤1 := by
  obtain ⟨B,hB,hbound⟩ := exists_uniform_normalDerivative_bound H g hH hg hK hlevel hreg
  refine ⟨B⁻¹,inv_pos.mpr hB,?_⟩
  intro t ht z hz
  calc
    B⁻¹*‖fderiv ℝ (SmoothLevel.normal (function H g t)) z‖ ≤ B⁻¹*B :=
      mul_le_mul_of_nonneg_left (hbound t ht z hz) (inv_nonneg.mpr hB.le)
    _ = 1 := inv_mul_cancel₀ hB.ne'

include hH hg hK hlevel hreg in
/-- The common radius can simultaneously respect any given positive ceiling,
without changing the level function, parameter set, or moved level. -/
theorem exists_uniform_curvatureRadius_le {ε : ℝ} (hε : 0<ε) :
    ∃r : ℝ, 0<r ∧ r≤ε ∧ ∀t∈K, ∀z, function H g t z=a →
      r*‖fderiv ℝ (SmoothLevel.normal (function H g t)) z‖≤1 := by
  obtain ⟨r,hr,hbound⟩ := exists_uniform_curvatureRadius H g hH hg hK hlevel hreg
  refine ⟨min r ε,lt_min hr hε,min_le_right _ _,?_⟩
  intro t ht z hz
  exact (mul_le_mul_of_nonneg_right (min_le_left r ε) (norm_nonneg _)).trans
    (hbound t ht z hz)

end ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.exists_uniform_normalDerivative_bound,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.exists_uniform_curvatureRadius,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel.exists_uniform_curvatureRadius_le] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
