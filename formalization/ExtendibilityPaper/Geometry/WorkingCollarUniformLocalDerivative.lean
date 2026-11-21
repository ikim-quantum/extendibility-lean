import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalSupport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

/-- Actual tangent evaluation remains jointly continuous after composition
with a fixed smooth coordinate map, including a one-sided domain. -/
theorem continuousWithinAt_composed_tangent
    {P V E E' H M : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (D : P → ∀ y : M, TangentSpace I y →L[ℝ] E')
    (hD : Continuous (fun qv : P × TangentBundle I M => D qv.1 qv.2.1 qv.2.2))
    {s : Set V} (h : V → M) (hh : ContMDiffOn 𝓘(ℝ, V) I ∞ h s)
    (hs : UniqueDiffOn ℝ s) (p : P) {x : V} (hx : x ∈ s) :
    ContinuousWithinAt (fun qy : P × V => (D qy.1 (h qy.2)).comp
      (show V →L[ℝ] TangentSpace I (h qy.2) from
        mfderivWithin 𝓘(ℝ, V) I h s qy.2)) (univ ×ˢ s) (p, x) := by
  apply continuousWithinAt_clm_apply.mpr
  intro v
  let j : V → TangentBundle 𝓘(ℝ, V) V := fun y => ⟨y, v⟩
  have hj : Continuous j :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have ht := hh.continuousOn_tangentMapWithin (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    hs.uniqueMDiffOn
  have hv : ContinuousWithinAt (fun y : V =>
      (⟨h y, mfderivWithin 𝓘(ℝ, V) I h s y v⟩ : TangentBundle I M)) s x := by
    exact (ht (j x) hx).comp hj.continuousWithinAt (fun _ hy => hy)
  have hpair : ContinuousWithinAt (fun qy : P × V =>
      (qy.1, (⟨h qy.2, mfderivWithin 𝓘(ℝ, V) I h s qy.2 v⟩ : TangentBundle I M)))
      (univ ×ˢ s) (p, x) :=
    by
      have hsnd : ContinuousWithinAt (Prod.snd : P × V → V) (univ ×ˢ s) (p, x) :=
        continuous_snd.continuousAt.continuousWithinAt
      exact continuousWithinAt_fst.prodMk
        (hv.comp hsnd (fun (qy : P × V) (hy : qy ∈ univ ×ˢ s) => hy.2))
  exact hD.continuousAt.comp_continuousWithinAt hpair

namespace TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The normal's actual first derivative is jointly continuous in the
same genuine C¹ topology as the immersion differential. -/
theorem continuous_normalDifferential_eval :
    Continuous (fun qv : Point b R × TangentBundle (𝓡 (d - 1)) N =>
      qv.1.normal.derivative qv.2.1 qv.2.2) := by
  let : LocallyCompactSpace (TangentBundle (𝓡 (d - 1)) N) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 (d - 1)).tangent
  have ht : Continuous (fun qv : Point b R × TangentBundle (𝓡 (d - 1)) N =>
      qv.1.normalTangentContinuous qv.2) :=
    (continuous_normalTangentContinuous.comp continuous_fst).eval continuous_snd
  exact (tangentBundleModelSpaceHomeomorph (𝓡 d)).continuous.snd.comp ht

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry
