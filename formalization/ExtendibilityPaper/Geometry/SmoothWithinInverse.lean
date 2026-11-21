import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smoothness of an actual inverse up to a boundary

The source and target sets need unique derivatives, not openness. Starting
from an actual continuous inverse, the within-set derivative formula and
induction prove C∞ regularity. This does not construct the inverse or assume
a smooth extension across the boundary.
-/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {g : F → E} {s : Set E} {t : Set F}

omit [CompleteSpace E] in
/-- An actual inverse has the inverse within-set differential. No inverse
differentiability is an input. -/
theorem hasFDerivWithinAt_inverse_of_continuous
    (hg : ContinuousOn g t) (hgs : MapsTo g t s)
    (hfg : ∀ y ∈ t, f (g y) = y) {y : F} (hy : y ∈ t)
    (A : E ≃L[ℝ] F) (hf : HasFDerivWithinAt f (A : E →L[ℝ] F) s (g y)) :
    HasFDerivWithinAt g (A.symm : F →L[ℝ] E) t y := by
  apply HasFDerivWithinAt.of_local_left_inverse ((hg y hy).tendsto_nhdsWithin hgs) hf hy
  exact Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => hfg z hz)

/-- Smoothness of a continuous actual inverse on sets with unique
derivatives, including half-spaces. Invertibility is required of the actual
forward differential; no regularity of its inverse family is supplied. -/
theorem contDiffOn_inverse_of_continuous
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContinuousOn g t) (hgs : MapsTo g t s)
    (hfg : ∀ y ∈ t, f (g y) = y)
    (hinv : ∀ x ∈ s, ∃ A : E ≃L[ℝ] F,
      HasFDerivWithinAt f (A : E →L[ℝ] F) s x) :
    ContDiffOn ℝ ∞ g t := by
  let D : F → F →L[ℝ] E := fun y =>
    ContinuousLinearMap.inverse (fderivWithin ℝ f s (g y))
  have hD : ∀ y ∈ t, HasFDerivWithinAt g (D y) t y := by
    intro y hy
    obtain ⟨A,hA⟩ := hinv (g y) (hgs hy)
    have heq := hA.fderivWithin (hs (g y) (hgs hy))
    simpa only [D,heq,ContinuousLinearMap.inverse_equiv] using
      hasFDerivWithinAt_inverse_of_continuous hg hgs hfg hy A hA
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hg
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn ht).mpr
    refine ⟨by simp, D, ?_, hD⟩
    have hdf : ContDiffOn ℝ n (fderivWithin ℝ f s) s :=
      hf.fderivWithin hs (by simp)
    have hcomp := hdf.comp ih hgs
    intro y hy
    obtain ⟨A,hA⟩ := hinv (g y) (hgs hy)
    have heq := hA.fderivWithin (hs (g y) (hgs hy))
    have hInv : ContDiffAt ℝ n ContinuousLinearMap.inverse
        (fderivWithin ℝ f s (g y)) := by
      rw [heq]
      exact contDiffAt_map_inverse A
    exact hInv.comp_contDiffWithinAt y (hcomp y hy)

/-- Finite-dimensional form stated directly using the actual forward
derivative, with no supplied inverse or equivalence for that derivative. -/
theorem contDiffOn_inverse_of_bijective_fderivWithin
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContinuousOn g t) (hgs : MapsTo g t s)
    (hfg : ∀ y ∈ t, f (g y) = y)
    (hinv : ∀ x ∈ s, Function.Bijective (fderivWithin ℝ f s x)) :
    ContDiffOn ℝ ∞ g t := by
  apply contDiffOn_inverse_of_continuous hs ht hf hg hgs hfg
  intro x hx
  let A : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderivWithin ℝ f s x).toLinearMap (hinv x hx)).toContinuousLinearEquiv
  exact ⟨A, (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.hasFDerivWithinAt_inverse_of_continuous,
      ``ExtendibilityPaper.Geometry.contDiffOn_inverse_of_continuous,
      ``ExtendibilityPaper.Geometry.contDiffOn_inverse_of_bijective_fderivWithin] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
