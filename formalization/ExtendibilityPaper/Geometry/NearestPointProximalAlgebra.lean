import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-!
# Proximal inequalities from a distance-preserving normal ray

The distance identity along the full open ray is an explicit hypothesis.
The proof compares each ray point with any point of the set and then passes
to the endpoint of the ray. No reach or ray-prolongation assertion is
assumed or proved in this algebraic bridge.
-/

noncomputable section
open Set Metric Topology
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nearest-distance comparison at a single positive ray parameter
gives its corresponding proximal inequality. -/
theorem two_mul_parameter_inner_le_of_ray_infDist {S : Set E} {p u q : E} {s : ℝ}
    (hu : ‖u‖ = 1) (hs : 0 ≤ s)
    (hRay : infDist (p+s • u) S = s) (hq : q ∈ S) :
    2*s*⟪u,q-p⟫_ℝ ≤ ‖q-p‖ ^ 2 := by
  have hdist := infDist_le_dist_of_mem (x := p+s • u) hq
  rw [hRay,dist_eq_norm] at hdist
  have hvector : p+s • u-q = s • u-(q-p) := by abel
  rw [hvector] at hdist
  have hsq : s ^ 2 ≤ ‖s • u-(q-p)‖ ^ 2 := by
    nlinarith [norm_nonneg (s • u-(q-p))]
  have hnorm : ‖s • u‖ = s := by
    simp [norm_smul,hu,abs_of_nonneg hs]
  rw [norm_sub_sq_real,hnorm,real_inner_smul_left] at hsq
  nlinarith

/-- Passing to the endpoint retains the full radius `R`, although the
ray-distance hypothesis only holds for parameters strictly below `R`. -/
theorem two_mul_radius_inner_le_of_ray_infDist {S : Set E} {p u q : E} {R : ℝ}
    (hR : 0 < R) (hu : ‖u‖ = 1)
    (hRay : ∀ s ∈ Ioo 0 R, infDist (p+s • u) S = s) (hq : q ∈ S) :
    2*R*⟪u,q-p⟫_ℝ ≤ ‖q-p‖ ^ 2 := by
  have hclosed : IsClosed {s : ℝ | 2*s*⟪u,q-p⟫_ℝ ≤ ‖q-p‖ ^ 2} :=
    isClosed_le ((continuous_const.mul continuous_id).mul continuous_const) continuous_const
  have hsub : Ioo 0 R ⊆ {s : ℝ | 2*s*⟪u,q-p⟫_ℝ ≤ ‖q-p‖ ^ 2} := by
    intro s hs
    exact two_mul_parameter_inner_le_of_ray_infDist hu hs.1.le (hRay s hs) hq
  have hmem : R ∈ closure (Ioo (0 : ℝ) R) := by
    rw [closure_Ioo (ne_of_lt hR)]
    exact ⟨hR.le,le_rfl⟩
  exact closure_minimal hsub hclosed hmem

/-- Divided form of the full-radius proximal inequality. -/
theorem inner_le_of_ray_infDist {S : Set E} {p u q : E} {R : ℝ}
    (hR : 0 < R) (hu : ‖u‖ = 1)
    (hRay : ∀ s ∈ Ioo 0 R, infDist (p+s • u) S = s) (hq : q ∈ S) :
    ⟪u,q-p⟫_ℝ ≤ ‖q-p‖ ^ 2 / (2*R) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*R)).mpr
  nlinarith [two_mul_radius_inner_le_of_ray_infDist hR hu hRay hq]

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.two_mul_parameter_inner_le_of_ray_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.two_mul_radius_inner_le_of_ray_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.inner_le_of_ray_infDist] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
