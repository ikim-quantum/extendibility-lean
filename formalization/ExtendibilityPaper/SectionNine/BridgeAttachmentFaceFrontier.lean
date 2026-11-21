import ExtendibilityPaper.SectionNine.BridgeCapRimArcPush

/-! A smooth change of coordinates on a closed attaching disk preserves
its rim, even when the two ambient sheets cease to coincide just beyond it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
variable {E L V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ L]

/-- A material end chart maps its rim to the rim of any physical
parametrization of the same disk. Agreement beyond the face is unnecessary. -/
theorem chart_rim_subset_parametrized_rim (e : OpenPartialHomeomorph (ℝ × E) V)
    (smooth : ContDiffOn ℝ ∞ e e.source) (inv : ContDiffOn ℝ ∞ e.symm e.target)
    (dom : {0} ×ˢ closedBall (0:E) 1 ⊆ e.source)
    (k : L → V) (sk : ContDiff ℝ ∞ k) (dk : ∀ x, Injective (fderiv ℝ k x))
    (rank : Module.finrank ℝ L=Module.finrank ℝ E)
    (face : (fun x => e (0,x)) '' closedBall 0 1=k '' closedBall 0 1) :
    (fun x => e (0,x)) '' sphere 0 1 ⊆ k '' sphere 0 1 := by
  rintro _ ⟨x,hx,rfl⟩
  have cx := sphere_subset_closedBall hx
  have src := dom (show ((0:ℝ),x)∈{0} ×ˢ closedBall 0 1 from ⟨rfl,cx⟩)
  obtain ⟨y,hy,eq⟩ := face ▸ mem_image_of_mem (fun t => e (0,t)) cx
  refine ⟨y,?_,eq⟩
  by_contra h
  have openY : y∈ball (0:L) 1 := lt_of_le_of_ne hy h
  let g (z : L) := (e.symm (k z)).2
  have val : g y=x := by dsimp [g]; rw [eq,e.left_inv src]
  have tgt : k y∈e.target := eq ▸ e.map_source src
  have sg : ContDiffAt ℝ ∞ g y :=
    contDiffAt_snd.comp y ((inv.contDiffAt (e.open_target.mem_nhds tgt)).comp y sk.contDiffAt)
  have localEq : ∀ᶠ z in 𝓝 y, e (0,g z)=k z ∧ g z∈closedBall (0:E) 1 := by
    filter_upwards [isOpen_ball.mem_nhds openY] with z hz
    obtain ⟨x',hx',he⟩ := face.symm ▸ mem_image_of_mem k (ball_subset_closedBall hz)
    have ins := dom (show ((0:ℝ),x')∈{0} ×ˢ closedBall 0 1 from ⟨rfl,hx'⟩)
    have gg : g z=x' := by dsimp [g]; rw [←he,e.left_inv ins]
    exact ⟨gg ▸ he,gg.symm ▸ hx'⟩
  let b (p : E) := e (0,p)
  have sb : ContDiffAt ℝ ∞ b (g y) := by
    rw [val]
    exact (smooth.contDiffAt (e.open_source.mem_nhds src)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have df : fderiv ℝ k y=(fderiv ℝ b (g y)).comp (fderiv ℝ g y) := by
    rw [←fderiv_comp y (sb.differentiableAt (by simp)) (sg.differentiableAt (by simp))]
    exact Filter.EventuallyEq.fderiv_eq (localEq.mono fun _ hz => hz.1.symm)
  have inj : Injective (fderiv ℝ g y) := by
    intro u v same
    apply dk y
    rw [df]
    exact congrArg (fderiv ℝ b (g y)) same
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(fderiv ℝ g y).toLinearMap) rank).mp inj
  have mapped := (sg.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
  have nb : closedBall (0:E) 1 ∈ 𝓝 (g y) := mapped ▸ (show closedBall (0:E) 1 ∈ Filter.map g (𝓝 y) from localEq.mono fun _ hz => hz.2)
  have inBall := mem_interior_iff_mem_nhds.mpr nb
  rw [val,interior_closedBall _ one_ne_zero] at inBall
  exact (not_lt_of_ge (show dist x 0=1 from hx).ge) (show dist x 0 < 1 from inBall)
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.chart_rim_subset_parametrized_rim
