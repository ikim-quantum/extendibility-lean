import Mathlib
import ExtendibilityPaper.Degree.ProductFormula
import ExtendibilityPaper.Geometry.SphereLinkingInterior

/-!
# The Brouwer degree as a `SphereDegree`

We package the analytic sphere degree `sdeg` as an instance of the abstract interface
`ExtendibilityPaper.Geometry.MicroRecipe.SphereDegree F`, for every finite-dimensional real
normed space `F`.  The measurable structure needed by `sdeg` is chosen internally
(`borel F`), so callers need not supply any measurable-space instance.

* `brouwerDegree F : SphereDegree F`;
* `brouwerDegree_id`: the identity has degree `1`;
* `brouwerDegree_comp`: the degree is multiplicative under composition.

The case `dim F = 0` (empty sphere) needs no special treatment: all formulas are proved
for arbitrary `F`.
-/

open ExtendibilityPaper.Geometry.MicroRecipe

namespace ExtendibilityPaper.Degree

/-- The Brouwer degree of self-maps of the unit sphere, as a `SphereDegree`: homotopy invariant,
zero on constants, and nonzero on homeomorphisms (since `deg h * deg h⁻¹ = deg id = 1`). -/
noncomputable def brouwerDegree (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : SphereDegree F :=
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  { deg := fun f => sdeg f
    homotopy_inv := fun h => sdeg_homotopy h
    const_zero := fun v => sdeg_const v
    homeo_ne_zero := fun h hz => by
      have h1 := sdeg_comp h.toContinuousMap h.symm.toContinuousMap
      have e : h.toContinuousMap.comp h.symm.toContinuousMap = ContinuousMap.id _ := by
        ext x; simp
      rw [e, sdeg_id, hz, zero_mul] at h1
      exact one_ne_zero h1 }

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Brouwer degree of the identity is `1`. -/
theorem brouwerDegree_id : (brouwerDegree F).deg (ContinuousMap.id (Sph F)) = 1 := by
  letI : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact sdeg_id

/-- The Brouwer degree is multiplicative. -/
theorem brouwerDegree_comp (f g : C(Sph F, Sph F)) :
    (brouwerDegree F).deg (f.comp g) = (brouwerDegree F).deg f * (brouwerDegree F).deg g := by
  letI : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact sdeg_comp f g

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.brouwerDegree,
      ``ExtendibilityPaper.Degree.brouwerDegree_id,
      ``ExtendibilityPaper.Degree.brouwerDegree_comp] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
