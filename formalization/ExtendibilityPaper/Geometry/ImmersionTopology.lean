import ExtendibilityPaper.Geometry.SmoothRegion
import ExtendibilityPaper.Quantum.AmbientSystem
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Differential injectivity implies local injectivity up to the boundary

On the convex half-space chart, the derivative of the remainder after
subtracting the invertible linear differential has arbitrarily small local
Lipschitz constant. The resulting inverse estimate proves injectivity on a
relative neighborhood, which pulls back to a source neighborhood. No open
image assertion is used at a boundary point. Smoothness in the preferred
charts suffices, so no additional manifold compatibility assumption is needed.
-/

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

/-- The relative inverse estimate on a convex domain also works at its boundary. -/
theorem exists_injOn_nhdsWithin_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {s : Set E} {x : E}
    (hg : ContDiffWithinAt ℝ 1 g s x) (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (e : E ≃L[ℝ] E) (he : fderivWithin ℝ g s x = e.toContinuousLinearMap) :
    ∃ t ∈ 𝓝[s] x, Set.InjOn g t := by
  rcases e.subsingleton_or_nnnorm_symm_pos with hE | hpos
  · let := hE
    exact ⟨univ, Filter.univ_mem, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  let c : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr hpos)
  have hder : ∀ᶠ y in 𝓝[s] x,
      HasFDerivWithinAt (fun z => g z - e z)
        (fderivWithin ℝ g s y - e.toContinuousLinearMap) s y := by
    have hh := hg.eventually (by norm_num : (1 : WithTop ℕ∞) ≠ ∞)
    rw [insert_eq_of_mem hx] at hh
    filter_upwards [hh] with y hy
    exact (hy.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.sub
      e.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  have hcont : ContinuousWithinAt
      (fun y => fderivWithin ℝ g s y - e.toContinuousLinearMap) s x :=
    (hg.continuousWithinAt_fderivWithin hu one_ne_zero hx).sub continuousWithinAt_const
  obtain ⟨t, ht, hLip⟩ := hs.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
    hder hcont c (by simpa [he] using hc)
  refine ⟨t, ht, hLip.approximatesLinearOn.injOn (Or.inr ?_)⟩
  exact NNReal.half_lt_self (ne_of_gt (inv_pos.mpr hpos))

namespace ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- Injective differential gives local injectivity, including source boundary
points. The proof uses a relative estimate on the convex half-space, not an
open-image inverse function theorem at the boundary. -/
theorem isLocallyInjective (f : ImmersedRegion d M N) : IsLocallyInjective f.map := by
  rw [isLocallyInjective_iff_nhds]
  intro x
  let g := writtenInExtChartAt (𝓡∂ d) (𝓡 d) x f.map
  let z := extChartAt (𝓡∂ d) x x
  let A := fderivWithin ℝ g (range (𝓡∂ d)) z
  have hd := (f.map.contMDiff x).mdifferentiableAt (by simp)
  have hA : Function.Injective A := by
    intro v w hvw
    apply (tangentSpaceCastModel (𝓡∂ d) x).symm.injective
    apply f.differential_injective x
    rw [hd.mfderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (tangentSpaceCastModel (𝓡 d) (f.map x)).symm hvw
  let e : Ambient d ≃L[ℝ] Ambient d :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv
  have he : A = e.toContinuousLinearMap := by ext v; rfl
  have hg : ContDiffWithinAt ℝ 1 g (range (𝓡∂ d)) z :=
    ((contMDiffAt_iff.mp (f.map.contMDiff x)).2).of_le (by simp)
  have hz : z ∈ range (𝓡∂ d) := by
    exact ⟨(chartAt (EuclideanHalfSpace d) x) x, rfl⟩
  obtain ⟨t, ht, hi⟩ := exists_injOn_nhdsWithin_of_contDiff hg
    (𝓡∂ d).convex_range (𝓡∂ d).uniqueDiffOn hz e he
  refine ⟨(extChartAt (𝓡∂ d) x) ⁻¹' t ∩ (extChartAt (𝓡∂ d) x).source,
    inter_mem (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) ht)
      (extChartAt_source_mem_nhds x), ?_⟩
  intro y hy q hq hyq
  apply (extChartAt (𝓡∂ d) x).injOn hy.2 hq.2
  apply hi hy.1 hq.1
  simp only [g, writtenInExtChartAt, Function.comp_apply,
    (extChartAt (𝓡∂ d) x).left_inv hy.2, (extChartAt (𝓡∂ d) x).left_inv hq.2, hyq]

/-- Every compact immersed source carries only finitely many spin occurrences. -/
theorem finite_occurrences [CompactSpace M] (f : ImmersedRegion d M N)
    (H : AmbientSpinSystem (Ambient d)) : Finite (H.Occurrence f.map) :=
  H.finite_occurrences f.map.contMDiff.continuous f.isLocallyInjective

end ImmersedRegion

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.exists_injOn_nhdsWithin_of_contDiff,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.isLocallyInjective,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.finite_occurrences] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
