import ExtendibilityPaper.Geometry.WorkingCollarNearbyEmbeddingSupport
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the genuine C¹ parameter topology, one source neighborhood is
injective for every sufficiently nearby immersion, including at the boundary. -/
theorem exists_uniform_local_injective (p : Point b R) (x : M) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn q.f.map U := by
  let c := extChartAt (𝓡∂ d) x
  let z := c x
  let e := trivializationAt (Ambient d) (TangentSpace (𝓡∂ d)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hcx : c.symm z = x := c.left_inv (mem_extChartAt_source x)
  let G : Point b R → Ambient d → Ambient d := fun q => q.f.map ∘ c.symm
  let D : Point b R × Ambient d → Ambient d →L[ℝ] Ambient d :=
    fun qy => (qy.1.differential (c.symm qy.2)).comp (e.symmL ℝ (c.symm qy.2))
  have hD : ContinuousAt D (p, z) := by
    apply continuousAt_clm_apply.mpr
    intro v
    have hv : ContinuousAt (fun y =>
        (⟨y, e.symmL ℝ y v⟩ : TangentBundle (𝓡∂ d) M)) x := by
      apply (e.continuousAt_symm_prodMk_left (v := v) hx).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      rw [e.symmL_apply hy, e.mk_symm hy]
    have hc : ContinuousAt c.symm z := continuousAt_extChartAt_symm x
    have hvc : ContinuousAt (fun y : Ambient d =>
        (⟨c.symm y, e.symmL ℝ (c.symm y) v⟩ : TangentBundle (𝓡∂ d) M)) z :=
      by
        have hv' : ContinuousAt (fun y =>
            (⟨y, e.symmL ℝ y v⟩ : TangentBundle (𝓡∂ d) M)) (c.symm z) := by
          rw [hcx]
          exact hv
        exact hv'.comp hc
    have hpair : ContinuousAt (fun qy : Point b R × Ambient d =>
        (qy.1, (⟨c.symm qy.2, e.symmL ℝ (c.symm qy.2) v⟩ :
          TangentBundle (𝓡∂ d) M))) (p, z) :=
      by
        exact continuous_fst.continuousAt.prodMk
          (hvc.comp (continuous_snd.continuousAt (x := (p, z))))
    change ContinuousAt (fun qy : Point b R × Ambient d =>
      qy.1.differential (c.symm qy.2) (e.symmL ℝ (c.symm qy.2) v)) (p, z)
    exact (continuous_differential_eval (b := b) (R := R)).continuousAt.comp hpair
  have hder : ∀ᶠ qy in 𝓝[univ ×ˢ range (𝓡∂ d)] (p, z),
      HasFDerivWithinAt (G qy.1) (D qy) (range (𝓡∂ d)) qy.2 := by
    have htarget : ∀ᶠ qy : Point b R × Ambient d in
        𝓝[univ ×ˢ range (𝓡∂ d)] (p, z), qy.2 ∈ c.target := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.tendsto_snd.eventually (extChartAt_target_mem_nhdsWithin x)
    filter_upwards [htarget] with qy hy
    have hyc : c.symm qy.2 ∈ (chartAt (EuclideanHalfSpace d) x).source :=
      by simpa only [c, extChartAt_source] using c.map_target hy
    have heq : e.symmL ℝ (c.symm qy.2) =
        mfderivWithin (𝓡 d) (𝓡∂ d) c.symm (range (𝓡∂ d)) qy.2 := by
      rw [TangentBundle.symmL_trivializationAt hyc]
      rw [c.right_inv hy]
    have hg := ((qy.1.f.map.contMDiff (c.symm qy.2)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hh := hg.comp_hasMFDerivWithinAt qy.2
      (mdifferentiableWithinAt_extChartAt_symm hy).hasMFDerivWithinAt
    simpa only [G, D, heq] using! hh.hasFDerivWithinAt
  have hiD : Function.Injective (D (p, z)) := by
    intro v w hvw
    have hh : e.symmL ℝ (c.symm z) v = e.symmL ℝ (c.symm z) w :=
      p.f.differential_injective (c.symm z) hvw
    rw [hcx] at hh
    have hh' := congrArg (e.continuousLinearMapAt ℝ x) hh
    simpa only [e.continuousLinearMapAt_symmL hx] using hh'
  let A : Ambient d ≃L[ℝ] Ambient d :=
    (LinearEquiv.ofInjectiveEndo (D (p, z)).toLinearMap hiD).toContinuousLinearEquiv
  have hA : D (p, z) = A.toContinuousLinearMap := by ext v; rfl
  obtain ⟨t, ht, hit⟩ := exists_uniform_injOn_of_derivative G D (𝓡∂ d).convex_range
    (show z ∈ range (𝓡∂ d) from mem_range_self _) hD.continuousWithinAt hder A hA
  have hpre : c ⁻¹' t ∩ c.source ∈ 𝓝 x :=
    inter_mem (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) ht)
      (extChartAt_source_mem_nhds x)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hpre
  refine ⟨U, hU, hxU, ?_⟩
  filter_upwards [hit] with q hq
  intro y hy w hw hyw
  have hy' := hUsub hy
  have hw' := hUsub hw
  apply c.injOn hy'.2 hw'.2
  apply hq hy'.1 hw'.1
  simp only [G, Function.comp_apply, c.left_inv hy'.2, c.left_inv hw'.2, hyw]

end ExtendibilityPaper.Geometry.TameParameterSpace.Point
