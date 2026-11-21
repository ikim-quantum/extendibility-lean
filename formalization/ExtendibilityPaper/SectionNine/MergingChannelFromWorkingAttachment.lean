import ExtendibilityPaper.SectionNine.MergingPhysicalCommonSheet
import ExtendibilityPaper.SectionNine.MergingWorkingBothReadouts

/-! The standard merging channel from a physical gluing output. Both
uniqueness comparisons are proved on one section of the working source.
The outer shell belongs to the old parent because it misses every point
of the bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open Set Metric Topology Function _root_.ExtendibilityPaper.Geometry ImmersedConstraints
open SectionEight SectionEight.BoundaryQuantum FiniteEmbeddedWitness MarkovTensor FiniteSystem
open LocalPurifiabilityEntropy MaterialCollar WorkingExterior
universe u p q w

/-- The ball and annulus readouts avoid the removed band in the domain of
the retained section. This uses the definitions of the four regions. -/
theorem physical_readouts_avoid_band {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    {a : ℝ} (ha : 0 < a) {Y : Set (Ambient d)} (inside : (configuration F i a).support ⊆ Y) :
    let q := configuration F i a
    (q.B ∪ q.C) ∪ (Y \ q.support) ⊆ Y \ thickening (a/2) (F.boundaryMap '' band i) := by
  intro q
  have inc := thickening_mono (by linarith : a/2 ≤ a) (F.boundaryMap '' band i)
  have bandIn : thickening a (F.boundaryMap '' band i) ⊆ q.support := by
    intro x hx
    by_cases near : x ∈ thickening a (capPair F i)
    · exact Or.inr ⟨near,hx⟩
    · exact Or.inl (Or.inr ⟨hx,near⟩)
  rintro x ((hB|hC)|ext)
  · exact ⟨inside (Or.inl (Or.inl (Or.inl hB))),fun h => hB.2 (inc h)⟩
  · exact ⟨inside (Or.inl (Or.inl (Or.inr hC))),fun h => hC.2 (Or.inr (inc h))⟩
  · exact ⟨ext.1,fun h => ext.2 (bandIn (inc h))⟩

/-- From the selected gluing placement and its output, one channel merges
the actual global BCDE marginal for every purifying system. The only
section-specific input is that the section is visible and selects the
bridge over C. The ball and annulus comparisons and the joint agreement
on the exterior shell are conclusions of the proof. -/
theorem merging_channel_from_working_attachment {d : ℕ} [NeZero d]
    (F : SmoothDiskEmbedding d) (i : Fin d) {rad a r R' micro : ℝ} (fam : Family F i rad)
    (dim : 2 ≤ d) (ha : 0 < a) (small : a ≤ ratio d*rad) (hr : 0 < r) (hR' : 0 < R')
    (fit : 16384000*R' ≤ a) (scale : r ≤ (MainScales.constants d).macroscopic*R')
    (hm : 0 < micro) (hμ : micro ≤ (MainScales.constants d).microscopic*r) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L →
      let Y := closedBall c L
      let cfg := configuration F i a
      ∃ inY : cfg.support ⊆ Y,
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis)
        (_ : MicroExtendible H σ micro r)
        {P : Type p} {Q : Type q} {X : Type w} [TopologicalSpace P] [TopologicalSpace Q]
        [TopologicalSpace X] [CompactSpace P] [CompactSpace Q] [CompactSpace X]
        {sL : Source H P} {sR : Source H Q} {s : Source H X}
        {VL WL : Set P} {VR WR : Set Q} {V W : Set X}
        (g : Placement sL sR s VL WL VR WR V W r)
        (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))
        (hW : InjOn sL.map WL) (hWY : sL.map '' WL ⊆ Y)
        (f : C(↥(Y \ thickening (a/2) (F.boundaryMap '' band i)),X))
        (_ : ∀ x,s.map (f x)=x.val) (_ : range f ⊆ V)
        (_ : ∀ x, x.val ∈ cfg.C → f x ∈ g.eR.map '' VR)
        (_ : s.map '' (g.eR.map '' VR) ⊆ cfg.support) (_ : s.map '' g.B ⊆ cfg.input)
        {R : ℝ} (hR : r ≤ R),
        let Z := H.RegionBasis Y isBounded_closedBall
        let ψ := (σ.state (H.regionSites Y isBounded_closedBall)).purification
        let old := g.leftVisibleWith Z (((toSource sL hW isBounded_closedBall hWY).ancilla Z).mapState ψ)
        ∀ (Φ : QChannel (s.RegionBasis g.B) (s.RegionBasis g.B × s.RegionBasis g.C ×
              s.RegionBasis ((g.eR.map '' VR) \ g.C)))
          (τ : QState (Z × s.RegionBasis V)),
          τ ∈ (constraints s (BallDataOn.ofGlobalState (U:=univ) σ) W r hR).informationConvexWithAncilla Z
            (s.regionSites_mono g.visible_subset_witness) →
          ((s.restriction g.leftCore_subset).ancilla Z).mapState τ = old →
          relabel (g.visibleCoordinatesWith noSeam Z) τ =
            (Φ.ancilla (Z × s.RegionBasis ((g.eL.map '' VL) \ g.B))).mapState
              (relabel (g.leftCoordinatesWith Z) old) →
          let regs := cfg.ambientConfiguration H (isBounded_closedBall.subset inY)
          ∃ T : QChannel (Basis H.siteBasis regs.B × Basis H.siteBasis regs.E)
              (Basis H.siteBasis regs.B × Basis H.siteBasis regs.C),
            Merges ((QChannel.reindex (regs.supportCoordinates H.siteBasis)).mapState (σ.state regs.support)) T := by
  obtain ⟨L₁,pos,compare⟩ := both_marginals_on_working_section F i fam dim ha small hr hR' fit
    scale hm hμ c
  obtain ⟨L₂,cover⟩ := exists_support_subset_closedBall F i ha c
  refine ⟨max L₁ (L₂+R'+1),lt_max_of_lt_left pos,?_⟩
  intro L hL Y cfg
  obtain ⟨inY,read⟩ := compare L ((le_max_left _ _).trans hL)
  refine ⟨inY,?_⟩
  intro H σ ext P Q X _ _ _ _ _ _ sL sR s VL WL VR WR V W g noSeam hW hWY f right visible
    core bridge seam R hR Z ψ old Φ τ member protect formula regs
  obtain ⟨img,embed⟩ := section_range_physical s f right
  have inHost : s.map '' range f ⊆ Y := by
    rw [img]
    exact sdiff_subset
  have inject : InjOn s.map (range f) := fun x hx y hy eq =>
    congrArg Subtype.val (embed.injective (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) eq)
  have oldI := host_core_injOn g hW
  have oldY := host_core_subset g hWY
  have shell : sectionOccurrences f (outerShell c L R') ⊆ g.eL.map '' VL := by
    rintro _ ⟨x,hx,rfl⟩
    have seen := visible (mem_range_self x)
    rw [←g.visible] at seen
    rcases seen with left|other
    · exact left
    · have h := mem_closedBall.mp (cover L₂ le_rfl (bridge ⟨_,other,right x⟩))
      have low := hx.1
      have bound := (le_max_right L₁ (L₂+R'+1)).trans hL
      linarith
  have marginal : (QChannel.traceLeft Z _).mapState ψ = σ.state (H.regionSites Y isBounded_closedBall) :=
    QState.ext (canonicalPurification_marginal _)
  have avoid := physical_readouts_avoid_band F i ha inY
  have bc : cfg.B ∪ cfg.C ⊆ s.map '' range f := by
    rw [img]
    exact subset_union_left.trans avoid
  have exterior : cfg.B ∪ (Y \ cfg.support) ⊆ s.map '' range f := by
    rw [img]
    exact union_subset (subset_union_left.trans (subset_union_left.trans avoid)) (subset_union_right.trans avoid)
  have onRight : ∀ x ∈ range f, s.map x ∈ cfg.C → x ∈ g.eR.map '' VR := by
    rintro _ ⟨x,rfl⟩ hx
    exact core x ((right x) ▸ hx)
  apply physical_merging_on_common_sheet g noSeam cfg isBounded_closedBall inY σ visible inHost inject hW hWY
    (BallDataOn.ofGlobalState (U:=univ) σ) hR bc exterior onRight bridge seam Φ ⟨τ,member,protect,formula⟩
  · intro γ con
    obtain ⟨ball,_⟩ := read H σ ext s f right g.visible_subset_witness visible g.leftCore_subset
      oldI oldY shell hR Z ψ marginal γ con
    exact ball.choose_spec.choose_spec
  · intro γ con agrees
    obtain ⟨_,ann⟩ := read H σ ext s f right g.visible_subset_witness visible g.leftCore_subset
      oldI oldY shell hR Z ψ marginal γ con
    apply ann agrees inter_subset_left _ _ _ _
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2.elim Or.inr Or.inl

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_channel_from_working_attachment
