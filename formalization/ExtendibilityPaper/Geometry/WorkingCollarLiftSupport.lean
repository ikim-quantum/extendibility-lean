import ExtendibilityPaper.Geometry.WorkingCollarLocal
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

/-- A continuous local right inverse through a locally injective point gives
an actual open physical chart. Openness is a conclusion of the construction. -/
theorem exists_openPartialHomeomorph_of_local_section
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Y} (hF : Continuous F) {x : X}
    (hi : ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn F U)
    {s : Set Y} (hs : IsOpen s) (hxs : F x ∈ s)
    (g : Y → X) (hg : ContinuousOn g s)
    (hfg : ∀ y ∈ s, F (g y) = y) (hgx : g (F x) = x) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ (F : X → Y) = e := by
  obtain ⟨U, hU, hxU, hUi⟩ := hi
  let t := s ∩ g ⁻¹' U
  have ht : IsOpen t := hg.isOpen_inter_preimage hs hU
  have hxt : F x ∈ t := ⟨hxs, by simpa [hgx] using hxU⟩
  let e : OpenPartialHomeomorph X Y :=
    { toFun := F
      invFun := g
      source := U ∩ F ⁻¹' t
      target := t
      map_source' := fun _ h => h.2
      map_target' := fun y hy => ⟨hy.2, by simpa [hfg y hy.1] using hy⟩
      left_inv' := fun z hz => hUi hz.2.2 hz.1 (hfg (F z) hz.2.1)
      right_inv' := fun y hy => hfg y hy.1
      open_source := hU.inter (ht.preimage hF)
      open_target := ht
      continuousOn_toFun := hF.continuousOn
      continuousOn_invFun := hg.mono inter_subset_left }
  exact ⟨e, ⟨hxU, hxt⟩, rfl⟩

/-- An open physical chart can be shrunk to an exact metric ball, while
keeping its source inside any prescribed open source neighborhood. -/
theorem OpenPartialHomeomorph.exists_ball_restriction
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : OpenPartialHomeomorph X Y,
      x ∈ q.source ∧ (q : X → Y) = e ∧
      q.target = Metric.ball (e x) r ∧ q.source ⊆ U := by
  let p := e.restrOpen U hU
  have hxp : x ∈ p.source := ⟨hx, hxU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp p.open_target (p x) (p.map_source hxp)
  let q := p.trans (OpenPartialHomeomorph.ofSet (Metric.ball (e x) r) Metric.isOpen_ball)
  refine ⟨r, hr, q, ⟨hxp, Metric.mem_ball_self hr⟩, rfl, ?_, ?_⟩
  · change Metric.ball (e x) r ∩ p.target = Metric.ball (e x) r
    exact inter_eq_left.mpr hball
  · exact fun _ h => h.1.2

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- At an interior source point the ordinary inverse function theorem
produces a continuous local inverse of the actual immersion. -/
theorem exists_local_section_of_interior (f : ImmersedRegion d M N) (x : M)
    (hx : x ∉ range f.boundary.inclusion) :
    ∃ (s : Set (Ambient d)) (g : Ambient d → M),
      IsOpen s ∧ f.map x ∈ s ∧ ContinuousOn g s ∧
      (∀ y ∈ s, f.map (g y) = y) ∧ g (f.map x) = x := by
  let c := extChartAt (𝓡∂ d) x
  let G := writtenInExtChartAt (𝓡∂ d) (𝓡 d) x f.map
  let z := c x
  let A := fderivWithin ℝ G (range (𝓡∂ d)) z
  have hxint : (𝓡∂ d).IsInteriorPoint x := by
    apply ((𝓡∂ d).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    simpa only [f.boundary.range_eq, ModelWithCorners.boundary, mem_ofPred_eq] using hx
  have hzint : z ∈ interior (range (𝓡∂ d)) := hxint
  have hztarget : z ∈ interior c.target :=
    (ModelWithCorners.isInteriorPoint_iff).mp hxint
  have hd := (f.map.contMDiff x).mdifferentiableAt (by simp)
  have hA : Function.Injective A := by
    intro v w hvw
    apply (tangentSpaceCastModel (𝓡∂ d) x).symm.injective
    apply f.differential_injective x
    rw [hd.mfderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (tangentSpaceCastModel (𝓡 d) (f.map x)).symm hvw
  have hGwithin : ContDiffWithinAt ℝ ∞ G (range (𝓡∂ d)) z :=
    (contMDiffAt_iff.mp (f.map.contMDiff x)).2
  have hG : ContDiffAt ℝ ∞ G z :=
    hGwithin.contDiffAt (mem_interior_iff_mem_nhds.mp hzint)
  have hD : HasFDerivAt G A z :=
    (hGwithin.differentiableWithinAt (by simp)).hasFDerivWithinAt.hasFDerivAt
      (mem_interior_iff_mem_nhds.mp hzint)
  let L : Ambient d ≃L[ℝ] Ambient d :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv
  have hL : HasFDerivAt G L.toContinuousLinearMap z := by
    convert hD using 1
    ext v
    rfl
  let e := hG.toOpenPartialHomeomorph G hL (by simp)
  have hze : z ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hGz : G z = f.map x := by
    change f.map (c.symm (c x)) = f.map x
    rw [c.left_inv (mem_extChartAt_source x)]
  let s := e.target ∩ e.symm ⁻¹' interior c.target
  have hs : IsOpen s :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_interior
  have hxs : f.map x ∈ s := by
    rw [← hGz]
    refine ⟨e.map_source hze, ?_⟩
    change e.symm (e z) ∈ interior c.target
    simpa only [e.left_inv hze] using hztarget
  refine ⟨s, c.symm ∘ e.symm, hs, hxs, ?_, ?_, ?_⟩
  · exact (continuousOn_extChartAt_symm x).comp
      (e.continuousOn_symm.mono inter_subset_left)
      (fun _ hy => interior_subset hy.2)
  · intro y hy
    have he := e.right_inv hy.1
    exact he
  · change c.symm (e.symm (f.map x)) = x
    rw [← hGz]
    change c.symm (e.symm (e z)) = x
    rw [e.left_inv hze]
    exact c.left_inv (mem_extChartAt_source x)

end ImmersedRegion
end ExtendibilityPaper.Geometry
