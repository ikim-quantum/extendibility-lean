import ExtendibilityPaper.SectionNine.SelectedBridgeAttachmentGlobalCollars
import ExtendibilityPaper.SectionNine.MergingPhysicalCommonSheet
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedRestriction

/-! # Host inputs of the selected attachment

The old parent enters the selected attachment through a state on its selected
witness only. When that witness is embedded in physical space with image in a
bounded set `Y`, the pullback of the marginal of the global state on `Y`,
together with any spectator correlated with `Y`, is such an input: it passes
every admitted ball test of the global reference data, and its readout on any
part of the witness is the global marginal there. No state outside the
selected witness is used.

For this input the selected attachment returns exactly the gluing output
required by `physical_merging_on_common_sheet` on the selected placement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3000000
open Set Metric Topology

namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open ImmersedConstraints FiniteSystem FiniteEmbeddedWitness

section Source
universe u v w uA
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (s : Source H P) {W D : Set P}
variable (hW : InjOn s.map W) {Y : Set E} (hY : Bornology.IsBounded Y) (hWY : s.map '' W ⊆ Y)
variable (σ : GlobalState H.siteBasis) {R r : ℝ}

/-- The pullback of a global marginal to an embedded witness satisfies every
admitted ball test of the global reference data. -/
theorem toSource_global_isConsistent (hr : r ≤ R) :
    IsConsistentOn s (BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ) W r hr
      ((toSource s hW hY hWY).mapState (σ.state (H.regionSites Y hY))) := by
  apply (isConsistentOn_iff_reference_equations s _ W hr _).mpr
  intro q
  have he : q.branch.toPhysical.mapState ((s.restriction q.patch_subset).mapState
      ((toSource s hW hY hWY).mapState (σ.state (H.regionSites Y hY)))) =
      (H.restriction isBounded_ball (hY.subset hWY)
        (branch_ball_subset s q.branch q.patch_subset)).mapState
          ((toPhysical s hW (hY.subset hWY)).mapState
            ((toSource s hW hY hWY).mapState (σ.state (H.regionSites Y hY)))) := by
    apply QState.ext
    exact branch_readout s hW (hY.subset hWY) q.branch q.patch_subset _
  rw [he,toPhysical_toSource,H.restriction_trans,GlobalSeed.ofGlobalState_reference]
  exact σ.consistent (H.regionSites_mono isBounded_ball hY
    ((branch_ball_subset s q.branch q.patch_subset).trans hWY))

/-- The same with an arbitrary spectator correlated with the physical set. -/
theorem toSource_global_isConsistent_ancilla (hr : r ≤ R)
    (Z : Type uA) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Y hY))
    (hψ : (QChannel.traceLeft Z _).mapState ψ = σ.state (H.regionSites Y hY)) :
    IsConsistentOn s (BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ) W r hr
      (Source.ptQ Z (((toSource s hW hY hWY).ancilla Z).mapState ψ)) := by
  rw [Source.ptQ_ancilla,show Source.ptQ Z ψ = _ from hψ]
  exact toSource_global_isConsistent s hW hY hWY σ hr

/-- On any part of the witness the spectator-free readout of the pullback
is the global marginal on the physical image of that part. -/
theorem toSource_global_readout (hD : D ⊆ W) (hd : InjOn s.map D)
    (hb : Bornology.IsBounded (s.map '' D))
    (Z : Type uA) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Y hY))
    (hψ : (QChannel.traceLeft Z _).mapState ψ = σ.state (H.regionSites Y hY)) :
    (toPhysical s hd hb).mapState ((s.restriction hD).mapState
      (Source.ptQ Z (((toSource s hW hY hWY).ancilla Z).mapState ψ))) =
        σ.state (H.regionSites (s.map '' D) hb) := by
  rw [Source.ptQ_ancilla,show Source.ptQ Z ψ = _ from hψ,restriction_toSource s hW hY hWY hD]
  exact (toPhysical_toSource s (hW.mono hD) hY ((image_mono hD).trans hWY) _).trans
    (σ.consistent (H.regionSites_mono hb hY ((image_mono hD).trans hWY)))

end Source
end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open SectionEight SectionEight.BoundaryQuantum
open _root_.ExtendibilityPaper.Geometry Geometry.ImmersedRegion Geometry.WorkingCollar
  SectionEight.ExtensionSide ImmersedConstraints MarkovTensor FiniteSystem FiniteEmbeddedWitness Matrix
open LocalPurifiabilityEntropy BridgeAttachment MarkovGluing
open Geometry.TameParameterSpace Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily
open scoped Manifold ContDiff ComplexOrder

section Attachment
universe q
variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
variable (hr : 0 < r) (hra : 2*r < a)
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem.{0,q} (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
variable (KL : Set S) (KR : Set S') (hKL : ∀ z, j z ∉ KL) (hKR : ∀ z, j' z ∉ KR)
local notation "F₀" =>
  {z : SectionEight.ExtensionPair.Faces j j' | Sum.elim (fun s => s.val ∈ KL) (fun s => s.val ∈ KR) z}
local notation "SR" => selectedWitnessRegion g.boundary a KR (2*r)
local notation "SG" => selectedWitnessRegion B₀ a F₀ (2*r)
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H hra
local notation "pSel" =>
  actualSelectedBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H KL KR hra hKL hKR
local notation "qActual" => BoundaryQuantum.Placement.swap pActual
local notation "qSel" => BoundaryQuantum.Placement.swap pSel
local notation "nS" => actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H hra hseam
local notation "VL" => visibleRegion f.boundary a
local notation "VG" => visibleRegion B₀ a
local notation "gLeft" => (qActual).eL.map '' visibleRegion g.boundary a
local notation "extM" => (sG).RegionBasis (gLeft \ (qActual).B)
variable (σ : GlobalState H.siteBasis)
local notation "globalData" => BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ

/-- **The gluing output for a physical host input, with both cores.** If
the selected witness of the old parent is embedded with image in `Y`, the
selected attachment applied to the pullback of any state on `Z × Y` whose
`Y`-marginal is the global one returns a state of the glued region with
spectator `Z` that lies in the information convex set relative to the
selected glued witness, restricts on the old-parent core to the visible
input and on the bridge core to the bridge state, and is the channel applied
to the visible input. -/
theorem selected_attachment_output_cores.{z}
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (bridgeState : (sL).RegionState VL) (hrR : r ≤ R)
    (Φ : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).B) ((sG).RegionBasis (qActual).B × (sG).RegionBasis (qActual).C ×
        (sG).RegionBasis (((eL).map '' VL) \ (qActual).C)))
    (hsel : SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
      KL KR hKL hKR globalData A₁ A₂ hann hA σ bridgeState hrR Φ)
    (hW : InjOn (sR).map SR) {Y : Set (Ambient d)} (hY : Bornology.IsBounded Y)
    (hWY : (sR).map '' SR ⊆ Y)
    (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Y hY))
    (hψ : (QChannel.traceLeft Z _).mapState ψ = σ.state (H.regionSites Y hY)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ τ : QState (Z × (sG).RegionBasis VG), τ ∈
        (constraints sG globalData SG r hrR).informationConvexWithAncilla Z
          ((sG).regionSites_mono (qSel).visible_subset_witness) ∧
      (((sG).restriction (qSel).leftCore_subset).ancilla Z).mapState τ =
        (qSel).leftVisibleWith Z (((toSource sR hW hY hWY).ancilla Z).mapState ψ) ∧
      ((sG).restriction (qSel).rightCore_subset).mapState (Source.ptQ Z τ) =
        ((eL).toTarget VL).mapState bridgeState ∧
      relabel ((qSel).visibleCoordinatesWith (nS).symm Z) τ =
        (Φ.ancilla (Z × extM)).mapState (relabel ((qSel).leftCoordinatesWith Z)
          ((qSel).leftVisibleWith Z (((toSource sR hW hY hWY).ancilla Z).mapState ψ))) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  unfold SelectedBridgeAttachmentWith at hsel
  obtain ⟨τ,hτ,_,hl,hb,hform⟩ := hsel Z (((toSource sR hW hY hWY).ancilla Z).mapState ψ)
    (toSource_global_isConsistent_ancilla sR hW hY hWY σ hrR Z ψ hψ)
    (toSource_global_readout sR hW hY hWY σ _ _ _ Z ψ hψ) gLeft Subset.rfl
  exact ⟨τ,hτ,hl,hb,hform⟩

/-- **The gluing output for a physical host input**, in the form taken by
`physical_merging_on_common_sheet`. -/
theorem selected_attachment_output.{z}
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (bridgeState : (sL).RegionState VL) (hrR : r ≤ R)
    (Φ : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).B) ((sG).RegionBasis (qActual).B × (sG).RegionBasis (qActual).C ×
        (sG).RegionBasis (((eL).map '' VL) \ (qActual).C)))
    (hsel : SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
      KL KR hKL hKR globalData A₁ A₂ hann hA σ bridgeState hrR Φ)
    (hW : InjOn (sR).map SR) {Y : Set (Ambient d)} (hY : Bornology.IsBounded Y)
    (hWY : (sR).map '' SR ⊆ Y)
    (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Y hY))
    (hψ : (QChannel.traceLeft Z _).mapState ψ = σ.state (H.regionSites Y hY)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ τ : QState (Z × (sG).RegionBasis VG), τ ∈
        (constraints sG globalData SG r hrR).informationConvexWithAncilla Z
          ((sG).regionSites_mono (qSel).visible_subset_witness) ∧
      (((sG).restriction (qSel).leftCore_subset).ancilla Z).mapState τ =
        (qSel).leftVisibleWith Z (((toSource sR hW hY hWY).ancilla Z).mapState ψ) ∧
      relabel ((qSel).visibleCoordinatesWith (nS).symm Z) τ =
        (Φ.ancilla (Z × extM)).mapState (relabel ((qSel).leftCoordinatesWith Z)
          ((qSel).leftVisibleWith Z (((toSource sR hW hY hWY).ancilla Z).mapState ψ))) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨τ,hτ,hl,_,hform⟩ := selected_attachment_output_cores u v hc hc' j j' hj hj' ha haR agree opposite
    hr hra H hseam KL KR hKL hKR σ A₁ A₂ hann hA bridgeState hrR Φ hsel hW hY hWY Z ψ hψ
  exact ⟨τ,hτ,hl,hform⟩

/-- **Theorem 9.16 from the selected attachment.** The selected attachment
supplies the gluing output of `physical_merging_on_common_sheet` on the
selected placement, for the canonical purification of the marginal of the
global state on `Y`. The remaining inputs are the common sheet `K` and its
two readouts, on the selected glued witness. -/
theorem selected_merging_of_attachment
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (bridgeState : (sL).RegionState VL) (hrR : r ≤ R)
    (Φ : letI := (A).chartedSpace
      letI := (A).isManifold
      QChannel ((sG).RegionBasis (qActual).B) ((sG).RegionBasis (qActual).B × (sG).RegionBasis (qActual).C ×
        (sG).RegionBasis (((eL).map '' VL) \ (qActual).C)))
    {Y : Set (Ambient d)} (hY : Bornology.IsBounded Y)
    (hsel : SelectedBridgeAttachmentWith.{_,_,_,_,_,q,q} u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
      KL KR hKL hKR globalData A₁ A₂ hann hA σ bridgeState hrR Φ)
    (hW : InjOn (sR).map SR) (hWY : (sR).map '' SR ⊆ Y)
    (cfg : Geometry.MicroRecipe.Configuration (Ambient d)) (inY : cfg.support ⊆ Y) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∀ {K : Set (Completion B₀ a)} (kV : K ⊆ VG) (kY : (sG).map '' K ⊆ Y) (emb : InjOn (sG).map K)
      (_ : cfg.B ∪ cfg.C ⊆ (sG).map '' K) (_ : cfg.B ∪ (Y \ cfg.support) ⊆ (sG).map '' K)
      (_ : ∀ x ∈ K, (sG).map x ∈ cfg.C → x ∈ (eL).map '' VL)
      (_ : (sG).map '' ((eL).map '' VL) ⊆ cfg.support) (_ : (sG).map '' (qActual).B ⊆ cfg.input)
      (_ : ∀ τ : QState (H.RegionBasis Y hY × (sG).RegionBasis VG),
        τ ∈ (constraints sG globalData SG r hrR).informationConvexWithAncilla (H.RegionBasis Y hY)
          ((sG).regionSites_mono (qSel).visible_subset_witness) →
        ((sG).restriction (inter_subset_left.trans kV :
            K ∩ (sG).map ⁻¹' (cfg.B ∪ cfg.C) ⊆ VG)).mapState
          ((QChannel.traceLeft (H.RegionBasis Y hY) _).mapState τ) =
          (toSource sG (emb.mono inter_subset_left) hY
            ((image_mono inter_subset_left).trans kY)).mapState (σ.state (H.regionSites Y hY)))
      (_ : ∀ τ : QState (H.RegionBasis Y hY × (sG).RegionBasis VG),
        τ ∈ (constraints sG globalData SG r hrR).informationConvexWithAncilla (H.RegionBasis Y hY)
          ((sG).regionSites_mono (qSel).visible_subset_witness) →
        (((sG).restriction (qSel).leftCore_subset).ancilla (H.RegionBasis Y hY)).mapState τ =
          ((toSource sG (host_core_injOn qSel hW) hY (host_core_subset qSel hWY)).ancilla
            (H.RegionBasis Y hY)).mapState (σ.state (H.regionSites Y hY)).purification →
        (((sG).restriction (inter_subset_left.trans kV :
            K ∩ (sG).map ⁻¹' (cfg.B ∪ (Y \ cfg.support)) ⊆ VG)).ancilla (H.RegionBasis Y hY)).mapState τ =
          ((toSource sG (emb.mono inter_subset_left) hY
            ((image_mono inter_subset_left).trans kY)).ancilla (H.RegionBasis Y hY)).mapState
              (σ.state (H.regionSites Y hY)).purification),
      ∃ T : QChannel
          (Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).B ×
            Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).E)
          (Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).B ×
            Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).C),
        Merges ((QChannel.reindex ((cfg.ambientConfiguration H (hY.subset inY)).supportCoordinates
          H.siteBasis)).mapState (σ.state (cfg.ambientConfiguration H (hY.subset inY)).support)) T := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro K kV kY emb coverBC coverExt coreOnBridge bridgeInSupport seamInInput ballMarg annMarg
  exact physical_merging_on_common_sheet qSel (nS).symm cfg hY inY σ kV kY emb hW hWY globalData hrR
    coverBC coverExt coreOnBridge bridgeInSupport seamInInput Φ
    (selected_attachment_output u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam KL KR hKL hKR σ
      A₁ A₂ hann hA bridgeState hrR Φ hsel hW hY hWY (H.RegionBasis Y hY)
      (σ.state (H.regionSites Y hY)).purification
      (QState.ext (canonicalPurification_marginal (σ.state (H.regionSites Y hY)))))
    ballMarg annMarg

end Attachment
end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.toSource_global_isConsistent_ancilla,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.toSource_global_readout,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.selected_attachment_output_cores,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.selected_attachment_output,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.selected_merging_of_attachment] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
