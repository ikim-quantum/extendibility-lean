import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform first-order Taylor error near a compact set

Continuous derivatives on an open neighborhood give a uniformly small
linear remainder at every base point of a compact set. The radius is
derived by compactness, rather than supplied as an additional certificate.
-/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ExtendibilityPaper.Geometry

theorem exists_uniform_taylor_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ∀ x∈U, DifferentiableAt ℝ f x)
    (hD : ContinuousOn (fderiv ℝ f) U) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ q∈K, ∀ z, dist z q<δ → z∈U ∧
      ‖f z-f q-fderiv ℝ f q (z-q)‖ ≤ ε*‖z-q‖ := by
  obtain ⟨a,ha,haU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hDuni := (hK.cthickening (r := a)).uniformContinuousOn_of_continuous (hD.mono haU)
  obtain ⟨b,hb,hbD⟩ := Metric.uniformContinuousOn_iff.mp hDuni ε hε
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro q hq z hz
  have hzA : dist z q<a := hz.trans_le (min_le_left _ _)
  have hzB : dist z q<b := hz.trans_le (min_le_right _ _)
  have hnear {y : E} (hy : y∈segment ℝ q z) : y∈cthickening a K := by
    apply mem_cthickening_of_dist_le y q a K hq
    rw [dist_eq_norm]
    exact (norm_sub_le_of_mem_segment hy).trans (by simpa only [dist_eq_norm] using hzA.le)
  have hqA : q∈cthickening a K := self_subset_cthickening K hq
  have hder (y : E) (hy : y∈segment ℝ q z) :
      HasFDerivWithinAt (fun x => f x-fderiv ℝ f q x)
        (fderiv ℝ f y-fderiv ℝ f q) (segment ℝ q z) y :=
    ((hf y (haU (hnear hy))).hasFDerivAt.sub
      (fderiv ℝ f q).hasFDerivAt).hasFDerivWithinAt
  have hbound (y : E) (hy : y∈segment ℝ q z) : ‖fderiv ℝ f y-fderiv ℝ f q‖≤ε := by
    have hyB : dist y q<b := by
      rw [dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hy).trans_lt (by simpa only [dist_eq_norm] using hzB)
    simpa only [dist_eq_norm] using (hbD y (hnear hy) q hqA hyB).le
  have ht := (convex_segment q z).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (left_mem_segment ℝ q z) (right_mem_segment ℝ q z)
  refine ⟨haU (hnear (right_mem_segment ℝ q z)),?_⟩
  convert ht using 1
  congr 1
  rw [map_sub]
  abel

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.exists_uniform_taylor_remainder
  unless (← getEnv).contains decl do
    throwError "Missing declaration: {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
