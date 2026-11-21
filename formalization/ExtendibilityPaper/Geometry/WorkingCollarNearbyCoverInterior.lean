import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverSupport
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
/-- Every source neighborhood of a genuine interior point covers one fixed
physical ball for all sufficiently nearby tame immersion parameters. -/
theorem exists_uniform_interior_surjOn (p : Point b R) (x : M)
    (hxint : x ∉ range b.inclusion) (U : Set M) (hU : U ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in 𝓝 p,
      SurjOn q.f.map U (Metric.ball (p.f.map x) ε) := by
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
  have hzint : z ∈ interior (range (𝓡∂ d)) := by
    have hxnb : ¬ (𝓡∂ d).IsBoundaryPoint x := by
      simpa only [b.range_eq, ModelWithCorners.boundary, mem_ofPred_eq] using hxint
    exact ((𝓡∂ d).isInteriorPoint_or_isBoundaryPoint x).resolve_right hxnb
  let s := range (𝓡∂ d) ∩ c.symm ⁻¹' U
  have hs : s ∈ 𝓝 z := inter_mem
    (mem_interior_iff_mem_nhds.mp hzint)
    ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [hcx]))
  have hG : ContinuousAt (fun q => G q z) p := by
    exact (continuous_mapContinuous (b := b) (R := R)).eval_const (c.symm z) |>.continuousAt
  have hC : 0 < ‖A.symm.toContinuousLinearMap‖₊⁻¹ / 2 := by
    exact half_pos (inv_pos.mpr A.nnnorm_symm_pos)
  obtain ⟨r,hr,hL⟩ := exists_uniform_lipschitz_remainder G D (𝓡∂ d).convex_range
    hD.continuousWithinAt hder A.toContinuousLinearMap hA _ hC
  have hLs : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith (‖A.symm.toContinuousLinearMap‖₊⁻¹ / 2)
        (fun z => G q z - A z) (s ∩ Metric.ball z r) := by
    refine ⟨r,hr,?_⟩
    filter_upwards [hL] with q hq
    exact hq.mono (fun y hy => ⟨hy.1.1,hy.2⟩)
  obtain ⟨r',hr',hball,ε,hε,hsurj⟩ :=
    exists_uniform_surjOn_ball_of_remainder G hs A hG hLs
  refine ⟨ε,hε,?_⟩
  filter_upwards [hsurj] with q hq
  intro y hy
  have hcenter : G p z = p.f.map x := by simp only [G,Function.comp_apply,hcx]
  obtain ⟨v,hv,hvy⟩ := hq (by rwa [hcenter])
  exact ⟨c.symm v,(hball hv).2,hvy⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_uniform_interior_surjOn do
    unless allowed.contains ax do
      throwError "exists_uniform_interior_surjOn depends on forbidden axiom {ax}"
