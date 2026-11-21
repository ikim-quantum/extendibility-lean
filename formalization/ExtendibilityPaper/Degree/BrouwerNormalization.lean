import ExtendibilityPaper.Degree.BrouwerInstance

/-!
# Concrete normalization of the constructed integer degree

The constructed Brouwer degree computes the signed regular-fiber count of any
smooth approximation of the homogeneous extension with the stated error.
In particular, sphere homeomorphisms have degree `1` or `-1`. No degree
interface or normalization law is assumed in these statements.
-/

noncomputable section
namespace ExtendibilityPaper.Degree

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- An explicit signed-count characterization of the concrete sphere degree.
The coercivity needed for finiteness of the regular fiber follows from the
approximation bound, so it is not an additional premise. -/
theorem brouwerDegree_eq_signed_count (f : C(Sph F, Sph F)) {g : F → F}
    (hg : ContDiff ℝ 2 g)
    (happrox : ∀ x, ‖g x - homExt f x‖ ≤ (1 / 4) * ‖x‖ + 1 / 4)
    {y : F} (hy : ∀ x, g x = y → detD g x ≠ 0) :
    letI : MeasurableSpace F := borel F
    letI : BorelSpace F := ⟨rfl⟩
    ((brouwerDegree F).deg f : ℝ) =
      ∑ x ∈ (finite_preimage_regular (hg.of_le (by norm_num))
        (coercive_of_approx_quarter f le_rfl happrox) hy).toFinset,
        ((SignType.sign (detD g x) : SignType) : ℝ) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  change (sdeg f : ℝ) = _
  rw [sdeg_eq_adeg_of_approx f le_rfl hg happrox]
  exact adeg_eq_sum_of_regular (sphMeasure F) hg
    (coercive_of_approx_quarter f le_rfl happrox) hy

/-- The degree of a sphere homeomorphism is an integer unit. -/
theorem brouwerDegree_homeomorph (e : Sph F ≃ₜ Sph F) :
    (brouwerDegree F).deg e.toContinuousMap = 1 ∨
      (brouwerDegree F).deg e.toContinuousMap = -1 := by
  have h := brouwerDegree_comp e.toContinuousMap e.symm.toContinuousMap
  have he : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id _ := by
    ext x
    simp
  rw [he, brouwerDegree_id] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one h.symm

/-- The same integer normalization holds for a map homotopic to a
sphere homeomorphism. -/
theorem brouwerDegree_of_homotopic_homeomorph {f : C(Sph F, Sph F)}
    (e : Sph F ≃ₜ Sph F) (h : f.Homotopic e.toContinuousMap) :
    (brouwerDegree F).deg f = 1 ∨ (brouwerDegree F).deg f = -1 := by
  rw [(brouwerDegree F).homotopy_inv h]
  exact brouwerDegree_homeomorph e

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.brouwerDegree_eq_signed_count,
      ``ExtendibilityPaper.Degree.brouwerDegree_homeomorph,
      ``ExtendibilityPaper.Degree.brouwerDegree_of_homotopic_homeomorph] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
