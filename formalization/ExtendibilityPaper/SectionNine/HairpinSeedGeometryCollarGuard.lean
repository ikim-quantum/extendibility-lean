import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! A fixed positive material collar inherits a uniform scalar coordinate
margin over its compact boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry
variable {d : ℕ} [NeZero d] {R : ℝ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable [TopologicalSpace N] [ChartedSpace (Geometry.Ambient (d-1)) N] [CompactSpace N]
variable {f : ImmersedRegion d M N} {ν : f.UnitNormal}

theorem uniform_collar_coordinate (u : f.InnerNormalCollar ν R) (hR : 0<R)
    (c : M→ℝ) (hc : Continuous c) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε : ℝ, 0<ε ∧ ε≤R ∧ ∀ p : N×EuclideanHalfSpace 1, ImmersedRegion.collarParameter p<ε →
      |c (u.chart p)-c (f.boundary.inclusion p.1)|<δ := by
  let O := u.chart.source ∩ {p | |c (u.chart p)-c (f.boundary.inclusion p.1)|<δ}
  have ho : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have h : ContinuousAt (fun q : N×EuclideanHalfSpace 1 => |c (u.chart q)-c (f.boundary.inclusion q.1)|) p :=
      ((hc.continuousAt.comp (u.chart.continuousAt hp.1)).sub
        (hc.comp (f.boundary.inclusion.contMDiff.continuous.comp continuous_fst)).continuousAt).abs
    exact inter_mem (u.chart.open_source.mem_nhds hp.1) (h.eventually_lt_const hp.2)
  have hbase : (univ : Set N) ×ˢ ({0}:Set (EuclideanHalfSpace 1)) ⊆ O := by
    rintro ⟨n,t⟩ ⟨_,ht⟩
    obtain rfl := mem_singleton_iff.mp ht
    exact ⟨by rw [u.source_eq]; exact hR,by simpa [u.boundary_eq] using hδ⟩
  obtain ⟨B,T,_,hT,hB,hzero,hBT⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho hbase
  let half (t : Ici (0:ℝ)) : EuclideanHalfSpace 1 := ⟨WithLp.toLp 2 (fun _ => t.val),t.property⟩
  have hhalf : Continuous half := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi (fun _ => continuous_subtype_val)
  have hz : half ⟨0,by simp⟩=0 := by rfl
  have hn := (hT.preimage hhalf).mem_nhds (x:=(⟨0,by simp⟩:Ici (0:ℝ))) (by
    change half ⟨0,by simp⟩∈T; rw [hz]; exact hzero (mem_singleton _))
  obtain ⟨ε,hε,hεT⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min ε R,lt_min hε hR,min_le_right _ _,?_⟩
  intro p hp
  let t : Ici (0:ℝ) := ⟨ImmersedRegion.collarParameter p,ImmersedRegion.collarParameter_nonneg p⟩
  have ht : t∈ball (⟨0,by simp⟩:Ici (0:ℝ)) ε := by
    change dist (ImmersedRegion.collarParameter p) 0<ε
    rw [Real.dist_0_eq_abs,abs_of_nonneg (ImmersedRegion.collarParameter_nonneg p)]
    exact hp.trans_le (min_le_left _ _)
  have he : half t=p.2 := by
    apply Subtype.ext; ext i
    have e : i=0 := Subsingleton.elim _ _; subst i; rfl
  exact (hBT ⟨hB (mem_univ _),he ▸ (hεT ht : half t∈T)⟩).2

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.uniform_collar_coordinate do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
