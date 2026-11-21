import ExtendibilityPaper.Geometry.SmoothNearIdentity
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # An actual isotopy of a smooth small perturbation

The straight interpolation is a diffeomorphism at every real time after
smooth clamping to the unit interval. Both directions depend smoothly on
time, and every fixed point of the original map remains fixed throughout.
-/
noncomputable section
open Set
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def familyMap (g : E → E) (u : ℝ) (x : E) : E :=
  x + Real.smoothTransition u • (g x-x)

@[simp] theorem familyMap_zero (g : E → E) (x : E) : familyMap g 0 x=x := by
  simp [familyMap]

@[simp] theorem familyMap_one (g : E → E) (x : E) : familyMap g 1 x=g x := by
  simp [familyMap]

theorem familyMap_fixed {g : E → E} {x : E} (hx : g x=x) (u : ℝ) :
    familyMap g u x=x := by
  simp [familyMap,hx]

theorem contDiff_familyMap {g : E → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ×E => familyMap g p.1 p.2) :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
    ((hg.comp contDiff_snd).sub contDiff_snd))

theorem lipschitz_deviation {g : E → E} {c : ℝ≥0}
    (h : LipschitzWith c (fun x => g x-x)) (u : ℝ) :
    LipschitzWith c (fun x => familyMap g u x-x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [familyMap,add_sub_cancel_left,dist_smul₀]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg u)]
  calc
    Real.smoothTransition u * dist (g x-x) (g y-y) ≤
        1 * dist (g x-x) (g y-y) :=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one u) dist_nonneg
    _ ≤ (c:ℝ) * dist x y := by simpa using h.dist_le_mul x y

variable [CompleteSpace E]

def diffeomorph (g : E → E) {c : ℝ≥0} (hc : c<1)
    (h : LipschitzWith c (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) (u : ℝ) :
    Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞ :=
  perturbationDiffeomorph (familyMap g u) hc (lipschitz_deviation h u)
    ((contDiff_familyMap hg).comp (contDiff_const.prodMk contDiff_id))

@[simp] theorem diffeomorph_apply (g : E → E) {c : ℝ≥0} (hc : c<1)
    (h : LipschitzWith c (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) (u : ℝ) (x : E) :
    diffeomorph g hc h hg u x=familyMap g u x := rfl

variable [FiniteDimensional ℝ E]

/-- A jointly smooth actual isotopy and inverse, starting at the identity
and ending at the specified map, preserving its full fixed locus. -/
theorem exists_isotopy (g : E → E) {c : ℝ≥0} (hc : c<1)
    (h : LipschitzWith c (fun x => g x-x)) (hg : ContDiff ℝ ∞ g) :
    ∃ H : ℝ → Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞,
      ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ x, H 1 x=g x) ∧
      (∀ u x, g x=x → H u x=x) := by
  let H := diffeomorph g hc h hg
  have hH : ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) := contDiff_familyMap hg
  refine ⟨H,hH,?_,familyMap_zero g,familyMap_one g,?_⟩
  · exact SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH
  · intro u x hx
    exact familyMap_fixed hx u

end ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.familyMap_zero,
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.familyMap_one,
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.familyMap_fixed,
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.contDiff_familyMap,
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.lipschitz_deviation,
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.diffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.diffeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy.exists_isotopy] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
