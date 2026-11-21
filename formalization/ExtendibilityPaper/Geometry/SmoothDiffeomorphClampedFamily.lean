import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Extending a smooth compact-time motion to all real times

Smooth transition reparametrizes the original unit interval, preserves its
endpoints, and is constant before zero and after one. Every slice remains
the original actual diffeomorphism at a parameter in the unit interval.
-/
noncomputable section
open Set
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (H : ℝ → E ≃ₘ[ℝ] E)

def family (u : ℝ) : E ≃ₘ[ℝ] E := H (Real.smoothTransition u)

theorem parameter_mem (u : ℝ) : Real.smoothTransition u∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u,Real.smoothTransition.le_one u⟩

@[simp] theorem family_zero : family H 0=H 0 := by
  simp [family,Real.smoothTransition.zero_of_nonpos le_rfl]

@[simp] theorem family_one : family H 1=H 1 := by
  simp [family,Real.smoothTransition.one_of_one_le le_rfl]

theorem family_of_nonpos {u : ℝ} (hu : u≤0) : family H u=H 0 := by
  simp [family,Real.smoothTransition.zero_of_nonpos hu]

theorem family_of_one_le {u : ℝ} (hu : 1≤u) : family H u=H 1 := by
  simp [family,Real.smoothTransition.one_of_one_le hu]

theorem contDiff_family (hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ×E => family H p.1 p.2) :=
  hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)

theorem contDiff_family_symm [FiniteDimensional ℝ E]
    (hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ×E => (family H p.1).symm p.2) :=
  SmoothDiffeomorphFamilyInverse.contDiff_inverse_family (family H) (contDiff_family H hH)

/-- Any property proved throughout the original compact interval holds at
every real time after this explicit smooth reparametrization. -/
theorem property_family (Q : (E ≃ₘ[ℝ] E) → Prop)
    (hQ : ∀ t∈Icc (0:ℝ) 1, Q (H t)) (u : ℝ) : Q (family H u) :=
  hQ (Real.smoothTransition u) (parameter_mem u)

end ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.parameter_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.family_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.family_one,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.family_of_nonpos,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.family_of_one_le,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.contDiff_family,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.contDiff_family_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphClampedFamily.property_family] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
