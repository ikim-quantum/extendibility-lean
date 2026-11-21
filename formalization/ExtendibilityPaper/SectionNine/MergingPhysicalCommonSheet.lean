import ExtendibilityPaper.SectionNine.MergingCommonSheetRegisters
import ExtendibilityPaper.Quantum.FiniteConfigurationCoordinates

/-! # Merging the marginal of the global state

Choose the purification of the physical enclosing ball and restrict a
single embedded section to B ∪ C and to B together with the exterior of
the configuration. Locations of the seam, the core, and the bridge in
ambient space determine every register of the channel.
-/
noncomputable section
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open SectionEight SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor FiniteSystem FiniteEmbeddedWitness Matrix
open LocalPurifiabilityEntropy
open scoped ComplexOrder

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r : ℝ}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "A₀" => s.regionSites (CL \ g.B)
local notation "D₀" => s.regionSites (CR \ g.C)
local notation "Bₛ" => s.regionSites g.B
local notation "Cₛ" => s.regionSites g.C
local notation "Loc" => (s.localBasis)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))



variable (q : Geometry.MicroRecipe.Configuration E) {Y : Set E} (hY : Bornology.IsBounded Y)
    (inY : q.support ⊆ Y) (σ : GlobalState H.siteBasis)
local notation "p₀" => q.ambientConfiguration H (hY.subset inY)
local notation "Z₀" => H.RegionBasis Y hY
local notation "σY" => σ.state (H.regionSites Y hY)
local notation "ψY" => (σY).purification
variable {K : Set X} (kV : K ⊆ V) (kY : s.map '' K ⊆ Y) (emb : InjOn s.map K)
local notation "ballPart" => (K ∩ s.map ⁻¹' (q.B ∪ q.C))
local notation "annPart" => (K ∩ s.map ⁻¹' (q.B ∪ (Y \ q.support)))
local notation "ballV" => (inter_subset_left.trans kV : ballPart ⊆ V)
local notation "annV" => (inter_subset_left.trans kV : annPart ⊆ V)
local notation "ballY" => ((image_mono inter_subset_left).trans kY : s.map '' ballPart ⊆ Y)
local notation "annY" => ((image_mono inter_subset_left).trans kY : s.map '' annPart ⊆ Y)

/-- The physical placements and the ball/annulus comparisons suffice for
one channel on the actual global BCDE marginal. Its purifying register
can subsequently be any finite system. -/
theorem physical_merging_on_common_sheet
    (hW : InjOn sL.map WL) (hWY : sL.map '' WL ⊆ Y)
    {U : Set E} {R : ℝ} (data : BallDataOn H U R) (hrR : r ≤ R)
    (coverBC : q.B ∪ q.C ⊆ s.map '' K)
    (coverExt : q.B ∪ (Y \ q.support) ⊆ s.map '' K)
    (coreOnBridge : ∀ x ∈ K, s.map x ∈ q.C → x ∈ CR)
    (bridgeInSupport : s.map '' CR ⊆ q.support) (seamInInput : s.map '' g.B ⊆ q.input)
    (Φ : QChannel (Basis Loc Bₛ) (Basis Loc Bₛ × Basis Loc Cₛ × Basis Loc D₀))
    (output : ∃ τ : QState (Z₀ × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z₀
        (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction g.leftCore_subset).ancilla Z₀).mapState τ =
        g.leftVisibleWith Z₀ (((toSource sL hW hY hWY).ancilla Z₀).mapState ψY) ∧
      relabel (g.visibleCoordinatesWith noSeam Z₀) τ =
        (Φ.ancilla (Z₀ × Basis Loc A₀)).mapState (relabel (g.leftCoordinatesWith Z₀)
          (g.leftVisibleWith Z₀ (((toSource sL hW hY hWY).ancilla Z₀).mapState ψY))))
    (ballMarg : ∀ τ : QState (Z₀ × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z₀
        (s.regionSites_mono g.visible_subset_witness) →
        (s.restriction ballV).mapState ((QChannel.traceLeft Z₀ _).mapState τ) =
          (toSource s (emb.mono inter_subset_left) hY ballY).mapState σY)
    (annMarg : ∀ τ : QState (Z₀ × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z₀
        (s.regionSites_mono g.visible_subset_witness) →
      ((s.restriction g.leftCore_subset).ancilla Z₀).mapState τ =
        ((toSource s (host_core_injOn g hW) hY (host_core_subset g hWY)).ancilla Z₀).mapState ψY →
      ((s.restriction annV).ancilla Z₀).mapState τ =
        ((toSource s (emb.mono inter_subset_left) hY annY).ancilla Z₀).mapState ψY) :
    ∃ T : QChannel (Basis H.siteBasis (p₀).B × Basis H.siteBasis (p₀).E)
        (Basis H.siteBasis (p₀).B × Basis H.siteBasis (p₀).C),
      Merges ((QChannel.reindex ((p₀).supportCoordinates H.siteBasis)).mapState (σ.state (p₀).support)) T := by
  have hB : Disjoint (p₀).B ((p₀).C ∪ ((p₀).D ∪ (p₀).E)) :=
    Finset.disjoint_union_right.mpr ⟨(p₀).disjoint_BC,
      Finset.disjoint_union_right.mpr ⟨(p₀).disjoint_BD,(p₀).disjoint_BE⟩⟩
  have hC : Disjoint (p₀).C ((p₀).D ∪ (p₀).E) :=
    Finset.disjoint_union_right.mpr ⟨(p₀).disjoint_CD,(p₀).disjoint_CE⟩
  have sites : (p₀).support ⊆ H.regionSites Y hY := by
    rw [q.ambientConfiguration_support]
    exact H.regionSites_mono _ _ inY
  have core : ∀ k ∈ s.regionSites ballPart, siteOf s k ∈ (p₀).C → k ∈ s.regionSites CR := by
    intro k hk inC
    apply (s.mem_regionSites _ _).mpr
    apply coreOnBridge _ ((s.mem_regionSites _ _).mp hk).1
    rw [k.property]
    exact (q.mem_ambientConfiguration_C H _ _).mp inC
  have inside : (s.regionSites CR).image (siteOf s) ⊆ (p₀).support := by
    rw [q.ambientConfiguration_support]
    rintro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    apply (H.mem_regionSites ..).mpr
    exact bridgeInSupport ⟨_,(s.mem_regionSites _ _).mp hk,k.property⟩
  have seam : (Bₛ).image (siteOf s) ⊆ (p₀).B ∪ (p₀).E := by
    rintro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    have loc := seamInInput ⟨_,(s.mem_regionSites _ _).mp hk,k.property⟩
    simpa only [Finset.mem_union,q.mem_ambientConfiguration_B,q.mem_ambientConfiguration_E,Geometry.MicroRecipe.Configuration.input,Set.mem_union] using loc
  have pure : IsPure ψY := ⟨purificationVector ((σY).positive.isHermitian.cfc Real.sqrt),rfl⟩
  have marg : (QChannel.traceLeft Z₀ _).mapState ψY = σY := QState.ext (canonicalPurification_marginal σY)
  obtain ⟨ball,ann⟩ := physical_readout_registers (s := s) q K hY inY coverBC coverExt
  obtain ⟨T,merge⟩ := merging_channel_on_common_sheet g noSeam hY hW hWY data hrR hB hC
    (p₀).disjoint_DE sites Z₀ ψY pure Φ output kV kY emb
    (inter_subset_left : ballPart ⊆ K) (inter_subset_left : annPart ⊆ K)
    ball ann core inside seam (fun τ consistent => by rw [marg]; exact ballMarg τ consistent) annMarg
  refine ⟨T,?_⟩
  unfold hostReference at merge
  rw [marg] at merge
  have reduced : (restriction (H := H.siteBasis) sites).mapState σY = σ.state (p₀).support :=
    σ.consistent sites
  rw [reduced] at merge
  exact merge

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.physical_merging_on_common_sheet
