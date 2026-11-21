import ExtendibilityPaper.SectionNine.BridgeFrameEndNormalMatch
import ExtendibilityPaper.SectionNine.BridgeFrameDistanceShellEnd
import ExtendibilityPaper.Geometry.ImmersionTopology
import ExtendibilityPaper.Geometry.WorkingCollarChart
import Mathlib.Topology.SeparatedMap

/-! Actual source occurrences agree across the join between a shortened
endpoint and a short normal readout, including on a self-overlapping host. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

theorem outer_face_in_source_interior (a b : MarkedAnnularEnd f) {T : Set M} (closed : IsClosed T)
    (apart : Disjoint a.source b.source) (cover : ∀ x, x∈a.source ∨ x∈b.source ∨ x∈T)
    (seam : ∀ x∈a.source∩T, ∃ n, x=a.mark (n,0)) (n : RoundBall.Boundary d) :
    a.mark (n,1)∈interior a.source := by
  let x := a.mark (n,1)
  have hs : x∈a.source := mem_range_self _
  have hb : x∉b.source := disjoint_left.mp apart hs
  have ht : x∉T := by
    intro hit
    obtain ⟨n',eq⟩ := seam x ⟨hs,hit⟩
    have he := congrArg f.map eq
    change f.map (a.mark (n,1))=f.map (a.mark (n',0)) at he
    rw [a.physical,a.physical] at he
    exact one_ne_zero (congrArg Prod.snd (a.embedded he))
  have sub : b.sourceᶜ∩Tᶜ⊆a.source := fun y hy => (cover y).resolve_right (fun v => v.elim hy.1 hy.2)
  exact interior_maximal sub (b.compact_source.isClosed.isOpen_compl.inter closed.isOpen_compl) ⟨hb,ht⟩

theorem inward_germ_of_source_neighborhood (a : MarkedAnnularEnd f) (j : RoundBall.Boundary d → N)
    (near : ∀ n, f.boundary.inclusion (j n)∈interior a.source)
    (v : f.UnitNormal) {R : ℝ} (hR : 0<R) (c : f.InnerNormalCollar v R) (n : RoundBall.Boundary d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (j n)-s • v.map (j n)∈a.outer.image := by
  let γ (s : ℝ) := (j n,WorkingCollar.inwardHalf s)
  have cγ : Continuous γ := continuous_const.prodMk WorkingCollar.continuous_inwardHalf
  have at0 : γ 0=(j n,0) := Prod.ext rfl (WorkingCollar.inwardHalf_eq_zero le_rfl)
  have ins : γ 0∈c.chart.source := at0 ▸ c.boundary_mem_source hR _
  have fixed : c.chart (γ 0)=f.boundary.inclusion (j n) := at0 ▸ c.boundary_eq _
  have lift : ContinuousAt (c.chart ∘ γ) 0 := (c.chart.continuousAt ins).comp cγ.continuousAt
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), c.chart (γ s)∈a.source :=
    lift ((mem_interior_iff_mem_nhds.mp (fixed.symm ▸ near n)) : a.source∈𝓝 (c.chart (γ 0)))
  have evSource : ∀ᶠ s in 𝓝 (0:ℝ), γ s∈c.chart.source := cγ.continuousAt (c.chart.open_source.mem_nhds ins)
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds,evSource.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with s hs hp pos
  obtain ⟨z,hz⟩ := hs
  have eq := c.normal_formula (γ s) hp
  change f.map (c.chart (γ s))=f.boundaryMap (j n)-max 0 s • v.map (j n) at eq
  rw [max_eq_right pos.le,←hz,a.physical] at eq
  exact a.contained ⟨z,eq⟩

theorem match_anchored_material_readout (a : MarkedAnnularEnd f)
    (B : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d))
    (inj : Injective B.map) (mark : C(RoundAnnulus.Source d,M))
    (physical : ∀ z, f.map (mark z)=B.map z) (same : range B.map=range a.annulus.map)
    (anchored : ∀ n, mark (n,1)∈a.source) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞,
      (∀ z, B.map z=a.annulus.map (E z)) ∧ (∀ z, mark z=a.mark (E z)) ∧ range mark=a.source := by
  obtain ⟨E,he,_⟩ := diffeomorph_of_matching_sheets B a.annulus (fun _ : Unit => univ) (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => isClosed_univ) (fun _ => ⟨(),mem_univ _⟩) (fun _ => ⟨(),mem_univ _⟩)
    (fun _ => inj.injOn) (fun _ => a.embedded.injOn) (fun _ _ => by simpa using same)
  have lift (n : RoundBall.Boundary d) : (fun s : unitInterval => mark (n,s))=fun s => a.mark (E (n,s)) := by
    refine (T2Space.isSeparatedMap f.map).eq_of_comp_eq f.isLocallyInjective
      (mark.continuous.comp (continuous_const.prodMk continuous_id))
      (a.mark.continuous.comp (E.continuous.comp (continuous_const.prodMk continuous_id))) ?_ (1:unitInterval) ?_
    · funext s
      exact (physical _).trans ((he _).symm.trans (a.physical _).symm)
    · obtain ⟨z,hz⟩ := anchored n
      rw [←hz]
      apply congrArg a.mark
      apply a.embedded
      exact (a.physical z).symm.trans ((congrArg f.map hz).trans ((physical _).trans (he _).symm))
  have eq (z : RoundAnnulus.Source d) := congrFun (lift z.1) z.2
  refine ⟨E,fun z => (he z).symm,eq,?_⟩
  change range mark=range a.mark
  rw [show (mark : RoundAnnulus.Source d → M)=a.mark ∘ E from funext eq]
  exact E.surjective.range_comp _
end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.match_anchored_material_readout
