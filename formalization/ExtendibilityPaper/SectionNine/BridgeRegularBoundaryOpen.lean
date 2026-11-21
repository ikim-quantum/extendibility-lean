import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryRelabel

/-! Openness of a regular map between boundary manifolds of the same dimension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry

theorem regular_boundary_map_isOpen {k : ℕ} {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (Ambient k) X]
    [TopologicalSpace Y] [ChartedSpace (Ambient k) Y]
    {f : X → Y} (smooth : ContMDiff (𝓡 k) (𝓡 k) ∞ f)
    (regular : ∀ x, Injective (mfderiv (𝓡 k) (𝓡 k) f x)) : IsOpenMap f := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  let a := extChartAt (𝓡 k) x
  let b := extChartAt (𝓡 k) (f x)
  let z := a x
  let F := writtenInExtChartAt (𝓡 k) (𝓡 k) x f
  have sc : ContDiffAt ℝ ∞ F z := by
    simpa only [F, z, a, writtenInExtChartAt, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (smooth x)).2
  have inj := regular x
  rw [(smooth.mdifferentiableAt (x:=x) (by simp)).mfderiv_abuse,
    ModelWithCorners.range_eq_univ, fderivWithin_univ] at inj
  let D := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F z).toLinearMap inj).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt F (D : _ →L[ℝ] _) z := sc.hasStrictFDerivAt (by simp)
  have hx : map a.symm (𝓝 z) = 𝓝 x := by
    simpa only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] using
      map_extChartAt_symm_nhdsWithin_range (I:=𝓡 k) x
  have hy : map b.symm (𝓝 (b (f x))) = 𝓝 (f x) := by
    simpa only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] using
      map_extChartAt_symm_nhdsWithin_range (I:=𝓡 k) (f x)
  have value : F z = b (f x) := by
    change b (f (a.symm (a x))) = _
    rw [a.left_inv (mem_extChartAt_source x)]
  have ev : ∀ᶠ t in 𝓝 z, f (a.symm t) ∈ b.source := by
    have h := smooth.continuous.continuousAt (extChartAt_source_mem_nhds (I:=𝓡 k) (f x))
    change f ⁻¹' b.source ∈ map a.symm (𝓝 z)
    rwa [hx]
  have eq : (b.symm ∘ F) =ᶠ[𝓝 z] f ∘ a.symm := by
    filter_upwards [ev] with t ht
    exact b.left_inv ht
  have h := strict.map_nhds_eq_of_equiv
  rw [value] at h
  rw [← hy, ← h, ← hx, map_map, map_map, Filter.map_congr eq]
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.regular_boundary_map_isOpen
