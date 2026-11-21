import ExtendibilityPaper.Geometry.OutwardNormalFamilyCollar
import ExtendibilityPaper.Geometry.TameParameterSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open ImmersedRegion.InnerNormalCollar OutwardNormalFamily
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- At each fixed source boundary point, the actual normal depends smoothly
on a jointly smooth immersion family; normal continuity is not a hypothesis. -/
theorem contDiff_normal_at_fixed_boundary (p : P → Point b R)
    (hF : ContMDiff ((𝓘(ℝ,P)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (p q.1).f.map q.2)) (x : N) :
    ContDiff ℝ ∞ (fun q => (p q).normal.map x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q₀
  let u := (p q₀).collar
  let A : P → (Ambient (d-1) × Ambient 1) ≃L[ℝ] Ambient d :=
    fun q => u.referenceDifferentialEquiv (p q₀).positive (p q).f x
  have hu : ContMDiffAt ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ u.chart (x,0) :=
    (u.smooth _ (u.boundary_mem_source (p q₀).positive x)).contMDiffAt
      (u.chart.open_source.mem_nhds (u.boundary_mem_source (p q₀).positive x))
  have hG : ContMDiffAt ((𝓘(ℝ,P)).prod ((𝓡 (d-1)).prod (𝓡∂ 1))) (𝓡 d) ∞
      (fun q : P × (N × EuclideanHalfSpace 1) => (p q.1).f.map (u.chart q.2)) (q₀,(x,0)) :=
    hF.contMDiffAt.comp _ (contMDiffAt_fst.prodMk (hu.comp (q₀,(x,0)) contMDiffAt_snd))
  have hd := hG.mfderiv (fun q z => (p q).f.map (u.chart z)) (fun _ : P => (x,0))
    contMDiffAt_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hA : ContDiffAt ℝ ∞ (fun q => (A q).toContinuousLinearMap) q₀ := by
    rw [contMDiffAt_iff_contDiffAt] at hd
    convert hd using 1
    funext q
    apply ContinuousLinearMap.ext
    intro v
    rw [inTangentCoordinates_eq _ _ _ (x₀ := q₀) (x := q)
      (by exact mem_chart_source _ _) (by exact Set.mem_univ _)]
    rw [tangentBundleCore_coordChange_model_space]
    change A q v = (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun z => (p q).f.map (u.chart z)) (x,0))
      (tangentCoordChange ((𝓡 (d-1)).prod (𝓡∂ 1)) (x,0) (x,0) (x,0) v)
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
    exact u.referenceDifferentialEquiv_apply (p q₀).positive (p q).f x v
  have he : (fun q => (p q).normal.map x) = fun q =>
      -(‖dualConormal (A q) (depthCovector d)‖⁻¹ • dualConormal (A q) (depthCovector d)) := by
    funext q
    exact u.normal_eq_referenceFormula (p q₀).positive
      ((p q₀).boundary_eq.trans (p q).boundary_eq.symm) (p q).collar (p q).positive x
  rw [he]
  have hc := contDiffAt_dualConormal A (depthCovector d) hA
  have hz := dualConormal_ne_zero (A q₀) (depthCovector d) (v₀ := inwardVector d) (by rfl)
  exact (((hc.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul hc).neg

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.contDiff_normal_at_fixed_boundary] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
