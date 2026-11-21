import ExtendibilityPaper.Geometry.SmallPerturbation
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Homeomorph.Defs

/-!
# Genuine homeomorphisms from small displacements

A globally Lipschitz displacement with constant below one gives an actual
homeomorphism by the contraction mapping argument in `SmallPerturbation`.
For controlled local domains, a supplied nonexpansive retraction extends the
displacement without increasing its constant. No general Lipschitz extension
or global inversion principle is assumed.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem displacement_add_lipschitz (D : F → F) {c : ℝ≥0} (hD : LipschitzWith c D) :
    LipschitzWith (1 + c) (fun x => x + D x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb := hD.dist_le_mul x y
  have ht := dist_add_add_le x (D x) y (D y)
  simp only [NNReal.coe_add, NNReal.coe_one]
  nlinarith

/-- The bijection produced by the proved contraction argument. -/
def smallDisplacementEquiv (D : F → F) {c : ℝ≥0} (hc : c < 1)
    (hD : LipschitzWith c D) : F ≃ F :=
  Equiv.ofBijective (fun x => x + D x)
    (perturbation_bijective _ hc (by simpa only [add_sub_cancel_left] using hD))

@[simp] theorem smallDisplacementEquiv_apply (D : F → F) {c : ℝ≥0}
    (hc : c < 1) (hD : LipschitzWith c D) (x : F) :
    smallDisplacementEquiv D hc hD x = x + D x := rfl

theorem smallDisplacementEquiv_symm_lipschitz (D : F → F) {c : ℝ≥0}
    (hc : c < 1) (hD : LipschitzWith c D) :
    LipschitzWith (1 - c)⁻¹ (smallDisplacementEquiv D hc hD).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let e := smallDisplacementEquiv D hc hD
  have hdev : LipschitzWith c (fun x => (x + D x) - x) := by
    simpa only [add_sub_cancel_left] using hD
  have hb := perturbation_inverse_bound (fun x => x + D x) hc hdev (e.symm x) (e.symm y)
  change dist (e.symm x) (e.symm y) ≤ (1 - (c : ℝ))⁻¹ * dist (e (e.symm x)) (e (e.symm y)) at hb
  simpa only [Equiv.apply_symm_apply, NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one] using hb

/-- A small global displacement determines a global homeomorphism, including
continuous inverse with the quantitative bound proved above. -/
def smallDisplacementHomeomorph (D : F → F) {c : ℝ≥0} (hc : c < 1)
    (hD : LipschitzWith c D) : F ≃ₜ F where
  toEquiv := smallDisplacementEquiv D hc hD
  continuous_toFun := (displacement_add_lipschitz D hD).continuous
  continuous_invFun := (smallDisplacementEquiv_symm_lipschitz D hc hD).continuous

@[simp] theorem smallDisplacementHomeomorph_apply (D : F → F) {c : ℝ≥0}
    (hc : c < 1) (hD : LipschitzWith c D) (x : F) :
    smallDisplacementHomeomorph D hc hD x = x + D x := rfl

theorem smallDisplacementHomeomorph_deviation_lipschitz (D : F → F) {c : ℝ≥0}
    (hc : c < 1) (hD : LipschitzWith c D) :
    LipschitzWith c (fun x => smallDisplacementHomeomorph D hc hD x - x) := by
  simpa only [smallDisplacementHomeomorph_apply, add_sub_cancel_left] using hD

theorem smallDisplacementHomeomorph_lipschitz (D : F → F) {c : ℝ≥0}
    (hc : c < 1) (hD : LipschitzWith c D) :
    LipschitzWith (1 + c) (smallDisplacementHomeomorph D hc hD) :=
  displacement_add_lipschitz D hD

theorem smallDisplacementHomeomorph_symm_lipschitz (D : F → F) {c : ℝ≥0}
    (hc : c < 1) (hD : LipschitzWith c D) :
    LipschitzWith (1 - c)⁻¹ (smallDisplacementHomeomorph D hc hD).symm :=
  smallDisplacementEquiv_symm_lipschitz D hc hD

theorem smallDisplacementHomeomorph_inverse_bound (D : F → F) {c : ℝ≥0}
    (hc : c < 1) (hD : LipschitzWith c D) (x y : F) :
    dist ((smallDisplacementHomeomorph D hc hD).symm x)
        ((smallDisplacementHomeomorph D hc hD).symm y) ≤
      (1 - (c : ℝ))⁻¹ * dist x y := by
  simpa only [NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one] using
    (smallDisplacementHomeomorph_symm_lipschitz D hc hD).dist_le_mul x y

omit [CompleteSpace F] in
/-- An explicit nonexpansive retraction extends any local displacement with
the same Lipschitz bound. This is the controlled-domain extension used here. -/
theorem retracted_displacement_lipschitz {S : Set F} (Φ ret : F → F) {c : ℝ≥0}
    (hlocal : LipschitzOnWith c (fun x => Φ x - x) S)
    (hret : LipschitzWith 1 ret) (hmaps : ∀ x, ret x ∈ S) :
    LipschitzWith c (fun x => Φ (ret x) - ret x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ c * dist (ret x) (ret y) := hlocal.dist_le_mul _ (hmaps x) _ (hmaps y)
    _ ≤ c * dist x y := mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul] using hret.dist_le_mul x y) c.coe_nonneg

/-- Extend a locally prescribed map by retracting its displacement, then
invert the resulting global small perturbation. -/
def retractedPerturbationHomeomorph {S : Set F} (Φ ret : F → F) {c : ℝ≥0}
    (hc : c < 1) (hlocal : LipschitzOnWith c (fun x => Φ x - x) S)
    (hret : LipschitzWith 1 ret) (hmaps : ∀ x, ret x ∈ S) : F ≃ₜ F :=
  smallDisplacementHomeomorph (fun x => Φ (ret x) - ret x) hc
    (retracted_displacement_lipschitz Φ ret hlocal hret hmaps)

theorem retractedPerturbationHomeomorph_agrees {S : Set F} (Φ ret : F → F) {c : ℝ≥0}
    (hc : c < 1) (hlocal : LipschitzOnWith c (fun x => Φ x - x) S)
    (hret : LipschitzWith 1 ret) (hmaps : ∀ x, ret x ∈ S)
    (hfix : ∀ x ∈ S, ret x = x) :
    Set.EqOn (retractedPerturbationHomeomorph Φ ret hc hlocal hret hmaps) Φ S := by
  intro x hx
  change x + (Φ (ret x) - ret x) = Φ x
  rw [hfix x hx]
  abel

/-- The local construction provides a genuine homeomorphism with both
forward-deviation and inverse Lipschitz estimates. -/
theorem exists_homeomorph_of_retracted_displacement {S : Set F} (Φ ret : F → F) {c : ℝ≥0}
    (hc : c < 1) (hlocal : LipschitzOnWith c (fun x => Φ x - x) S)
    (hret : LipschitzWith 1 ret) (hmaps : ∀ x, ret x ∈ S)
    (hfix : ∀ x ∈ S, ret x = x) :
    ∃ H : F ≃ₜ F, Set.EqOn H Φ S ∧
      LipschitzWith c (fun x => H x - x) ∧ LipschitzWith (1 - c)⁻¹ H.symm := by
  refine ⟨retractedPerturbationHomeomorph Φ ret hc hlocal hret hmaps,
    retractedPerturbationHomeomorph_agrees Φ ret hc hlocal hret hmaps hfix, ?_, ?_⟩
  · exact smallDisplacementHomeomorph_deviation_lipschitz _ hc _
  · exact smallDisplacementHomeomorph_symm_lipschitz _ hc _

end ExtendibilityPaper.Geometry.MicroRecipe
