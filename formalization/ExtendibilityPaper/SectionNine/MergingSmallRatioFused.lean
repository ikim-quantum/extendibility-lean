import ExtendibilityPaper.SectionNine.MergingSmallRatioRetained
import ExtendibilityPaper.SectionNine.MergingSmallRatioTransport
import ExtendibilityPaper.SectionNine.MergingSmallRatioBall
import ExtendibilityPaper.SectionNine.MergingPhysicalCommonSheet

/-! # Theorem 9.16: one channel from an attachment and one embedded sheet

`merging_on_embedded_sheet` is stated for an arbitrary Section 8 placement
whose left parent is the host. It joins

* the `B`, `C` readout at small ratio (`ball_sheet`) on an embedded sheet `K`
  of the glued source, after tracing the spectator
  (`traceLeft_mem_informationConvexOn`);
* the registers and the channel of `physical_merging_on_common_sheet`.

Its inputs are the output of the attachment for the canonical purification
of the reference on a bounded region `Y`, the sheet, the locations of the
core, the bridge and the seam half, and the exterior annulus comparison. It
applies to the placement with the outer collar retained and to the
placement on selected witnesses alike.

`merging_of_bridge_sector` is the case of the actual gluing of Section 8
with the bridge as left parent `f` and the host as right parent `g`, the
placement `qActual` with the host enlarged to its selected witness, and the
attachment `attach_pullback_retaining_outer_collar`. The purification is
the canonical one of `σ` on `Y`; nothing is assumed about states outside
`Y`.

Inputs that remain in `merging_of_bridge_sector`, each on the actual objects:

* the bridge state in the joint sector of Theorem 9.11 (`hsector`), with the
  scale and reference hypotheses of Theorem 9.15;
* injectivity of the completed map of the host on its witness region and
  its image in `Y` (`hW`, `hWY`);
* the embedded sheet `K` in the enlarged visible region, over the open
  `2 th`-neighbourhood of the filled sphere outside the open
  `th/2`-neighbourhood of the middle band, and over `B` and `Y` outside
  `BCDE`;
* the locations of the core, the bridge and the seam half;
* the exterior annulus comparison on the part of `K` over `B` and `Y`
  outside `BCDE`. -/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

section Generic
open SectionEight SectionEight.BoundaryQuantum
open Set Metric Topology ImmersedConstraints MarkovTensor FiniteSystem FiniteEmbeddedWitness Matrix
open LocalPurifiabilityEntropy _root_.ExtendibilityPaper.Geometry
open scoped ComplexOrder
universe uG
variable {d : ℕ} [NeZero d] {H : AmbientSpinSystem.{0,uG} (Ambient d)}
variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r : ℝ}
  (g : Placement sL sR s VL WL VR WR V W r)
  (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))

/-- **Theorem 9.16 from an attachment and one embedded sheet.** The left
parent of the placement is the host. The thickness is `th`, the reference
radius `r`, and `R` the tame radius of the readout disk and of the data. -/
theorem merging_on_embedded_sheet
    (F : SmoothDiskEmbedding d) (i : Fin d) {s₀ th R micro : ℝ} (fam : Family F i s₀)
    (dim : 2 ≤ d) (hth : 0 < th) (small : th ≤ ratio d * s₀) (hRth : 524288*R ≤ th)
    (hr : 0 < r) (hμ : 0 < micro)
    (hmicro : micro ≤ (MainScales.constants d).microscopic*r)
    (hsR : r ≤ (MainScales.constants d).macroscopic*R)
    {Y : Set (Ambient d)} (hY : Bornology.IsBounded Y)
    (inY : (configuration F i th).support ⊆ Y) (collar : thickening (2*th) F.image ⊆ Y)
    (σ : GlobalState H.siteBasis)
    (admit : MicroRecipe.Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    (hW : InjOn sL.map WL) (hWY : sL.map '' WL ⊆ Y)
    {K : Set X} (kV : K ⊆ V) (kY : s.map '' K ⊆ Y)
    (sheet : IsEmbedding (fun z : ↥K => s.map z.val))
    (cover : thickening (2*th) F.image \ thickening (th/2) (F.boundaryMap '' band i) ⊆
      s.map '' K)
    (coverExt : (configuration F i th).B ∪ (Y \ (configuration F i th).support) ⊆ s.map '' K)
    (coreOnBridge : ∀ x ∈ K, s.map x ∈ (configuration F i th).C → x ∈ g.eR.map '' VR)
    (bridgeInSupport : s.map '' (g.eR.map '' VR) ⊆ (configuration F i th).support)
    (seamInInput : s.map '' g.B ⊆ (configuration F i th).input)
    (Φ : QChannel (Basis s.localBasis (s.regionSites g.B))
      (Basis s.localBasis (s.regionSites g.B) × Basis s.localBasis (s.regionSites g.C) ×
        Basis s.localBasis (s.regionSites (g.eR.map '' VR \ g.C))))
    (output : ∃ τ : QState (H.RegionBasis Y hY × s.RegionBasis V),
      τ ∈ (constraints s (BallDataOn.ofFiniteState (R := R) hY (σ.state (H.regionSites Y hY)))
        W r (MainScales.constants_reference_le_data hr hsR)).informationConvexWithAncilla
        (H.RegionBasis Y hY) (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction g.leftCore_subset).ancilla (H.RegionBasis Y hY)).mapState τ =
        g.leftVisibleWith (H.RegionBasis Y hY)
          (((toSource sL hW hY hWY).ancilla (H.RegionBasis Y hY)).mapState
            (σ.state (H.regionSites Y hY)).purification) ∧
      relabel (g.visibleCoordinatesWith noSeam (H.RegionBasis Y hY)) τ =
        (Φ.ancilla (H.RegionBasis Y hY ×
          Basis s.localBasis (s.regionSites (g.eL.map '' VL \ g.B)))).mapState
          (relabel (g.leftCoordinatesWith (H.RegionBasis Y hY))
            (g.leftVisibleWith (H.RegionBasis Y hY)
              (((toSource sL hW hY hWY).ancilla (H.RegionBasis Y hY)).mapState
                (σ.state (H.regionSites Y hY)).purification))))
    (annMarg : ∀ τ : QState (H.RegionBasis Y hY × s.RegionBasis V),
      τ ∈ (constraints s (BallDataOn.ofFiniteState (R := R) hY (σ.state (H.regionSites Y hY)))
        W r (MainScales.constants_reference_le_data hr hsR)).informationConvexWithAncilla
        (H.RegionBasis Y hY) (s.regionSites_mono g.visible_subset_witness) →
      ((s.restriction g.leftCore_subset).ancilla (H.RegionBasis Y hY)).mapState τ =
        ((toSource s (host_core_injOn g hW) hY (host_core_subset g hWY)).ancilla
          (H.RegionBasis Y hY)).mapState (σ.state (H.regionSites Y hY)).purification →
      ((s.restriction (inter_subset_left.trans kV :
          K ∩ s.map ⁻¹' ((configuration F i th).B ∪ (Y \ (configuration F i th).support)) ⊆
            V)).ancilla (H.RegionBasis Y hY)).mapState τ =
        ((toSource s
          ((show InjOn s.map K from fun x hx y hy h =>
            congrArg Subtype.val (sheet.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)).mono
              inter_subset_left) hY
          ((image_mono inter_subset_left).trans kY)).ancilla (H.RegionBasis Y hY)).mapState
            (σ.state (H.regionSites Y hY)).purification) :
    ∃ T : QChannel
        (Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).B) ×
          Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).E))
        (Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).B) ×
          Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).C)),
      Merges ((QChannel.reindex
        (((configuration F i th).ambientConfiguration H (hY.subset inY)).supportCoordinates
          H.siteBasis)).mapState
        (σ.state ((configuration F i th).ambientConfiguration H (hY.subset inY)).support)) T := by
  have hR : 0 < R := by linarith [MainScales.constants_working_width_lt hr hsR]
  have embK : InjOn s.map K := fun x hx y hy h =>
    congrArg Subtype.val (sheet.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  obtain ⟨X₀,-,hB,hC,room,ballSheet⟩ := ball_sheet F i fam dim hth small hR hRth H σ hr hμ hmicro
    hsR admit hY collar
  have coverK : thickening (2*th) F.image \ thickening (th/2) (F.boundaryMap '' band i) ⊆
      s.map '' (K ∩ V) := cover.trans (image_mono (subset_inter Subset.rfl kV))
  have diskK : X₀.image ⊆ s.map '' K :=
    ((self_subset_thickening (by linarith : (0:ℝ) < 2*r) _).trans room).trans cover
  refine physical_merging_on_common_sheet g noSeam (configuration F i th) hY inY σ kV kY embK hW
    hWY (BallDataOn.ofFiniteState (R := R) hY (σ.state (H.regionSites Y hY)))
    (MainScales.constants_reference_le_data hr hsR)
    ((union_subset hB hC).trans diskK) coverExt coreOnBridge bridgeInSupport seamInInput Φ
    output ?_ annMarg
  intro τ member
  obtain ⟨_,_,eq⟩ := ballSheet s g.visible_subset_witness sheet coverK _
    (traceLeft_mem_informationConvexOn s _ g.visible_subset_witness _ _ τ member)
    (J := K ∩ s.map ⁻¹' ((configuration F i th).B ∪ (configuration F i th).C))
    inter_subset_left (inter_subset_left.trans kV)
    (by
      rintro _ ⟨x,hx,rfl⟩
      exact (union_subset hB hC) hx.2)
  exact eq

end Generic

open SectionEight
open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.ImmersedRegion
  _root_.ExtendibilityPaper.Geometry.WorkingCollar ExtensionSide ExtensionPair
  ImmersedConstraints Set Metric Topology
open scoped Manifold ContDiff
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
local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "B₀" => ImmersedRegion.boundary G₀
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "Lp" => ExtensionPair.left ha j j' c
local notation "Tp" => ExtensionPair.right ha j j' c
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary Lp
local notation "ιR" => embedding (B := B₀) g.boundary Tp

variable (hr : 0 < r) (hra : 2*r < a)

open _root_.ExtendibilityPaper.Geometry.TameParameterSpace
  _root_.ExtendibilityPaper.Geometry.TameGrowth _root_.ExtendibilityPaper.Geometry.MicroRecipe
  TameStateFamily
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
universe uH
variable (H : AmbientSpinSystem.{0,uH} (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)

open BridgeAttachment MarkovGluing MarkovTensor FiniteSystem LocalPurifiabilityEntropy
open scoped ComplexOrder
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H hra
local notation "qActual" => BoundaryQuantum.Placement.swap pActual
local notation "WL" => witnessRegion f.boundary a (2*r)
local notation "WR" => witnessRegion g.boundary a (2*r)
local notation "VL" => visibleRegion f.boundary a
local notation "VR" => visibleRegion g.boundary a
local notation "WG" => witnessRegion B₀ a (2*r)
local notation "D₊" => shellPlacement v ha '' (range j' ×ˢ Ioc 0 r)
local notation "hostSeen" => selectedWitnessRegion g.boundary a (range j') (2*r)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)

local notation "gRet" => BoundaryQuantum.Placement.retainLeft qActual
  (visibleRegion_subset_selectedWitnessRegion g.boundary a (range j') (2*r))
  (hostSeen_subset_cut (g := g) (j' := j') (a := a) (r := r))
local notation "nR" => retained_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam
local notation "Vret" => ((eR).map '' hostSeen ∪ (eL).map '' VL)

variable {micro : ℝ} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))

include hscale hμ hmax hseam in
/-- **Theorem 9.16 from the bridge sector and one embedded sheet.** The
thickness of the configuration is `th`, the working collar width is `a`,
and `R` is the common tame radius of the bridge and the host. -/
theorem merging_of_bridge_sector
    (F : SmoothDiskEmbedding d) (i : Fin d) {s th : ℝ} (fam : Family F i s) (dim : 2 ≤ d)
    (hth : 0 < th) (small : th ≤ ratio d * s) (hRth : 524288*R ≤ th)
    (hmicro : micro ≤ (MainScales.constants d).microscopic*r)
    (hsR : r ≤ (MainScales.constants d).macroscopic*R)
    {Y : Set (Ambient d)} (hY : Bornology.IsBounded Y)
    (inY : (configuration F i th).support ⊆ Y) (collar : thickening (2*th) F.image ⊆ Y)
    (σ : GlobalState H.siteBasis)
    (admit : MicroRecipe.Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (MicroRecipe.standardScheduledConfigurations d micro r))
    -- the host
    (hW : InjOn (sR).map WR) (hWY : (sR).map '' WR ⊆ Y)
    -- Theorem 9.15 on the window `Y`
    (refY : Admission.IsReferenceExtendible
      (BallDataOn.ofFiniteState (R := R) hY (σ.state (H.regionSites Y hY)))
      (standardScheduledConfigurations d micro r))
    (bfY : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer Y a)
    (bgY : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer Y a)
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL
      (BallDataOn.ofFiniteState (R := R) hY (σ.state (H.regionSites Y hY)))
      VL WL (A₁∪A₂) hAV (visibleRegion_subset_witnessRegion f.boundary a (by positivity))
      (physicalJointAnchor sL _ hA σ) r (by linarith)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∀ {K : Set (Completion B₀ a)} (kV : K ⊆ Vret) (kY : (sG).map '' K ⊆ Y)
      (sheet : IsEmbedding (fun z : ↥K => (sG).map z.val))
      (_ : thickening (2*th) F.image \ thickening (th/2) (F.boundaryMap '' band i) ⊆
        (sG).map '' K)
      (_ : (configuration F i th).B ∪ (Y \ (configuration F i th).support) ⊆ (sG).map '' K)
      (_ : ∀ x ∈ K, (sG).map x ∈ (configuration F i th).C → x ∈ (eL).map '' VL)
      (_ : (sG).map '' ((eL).map '' VL) ⊆ (configuration F i th).support)
      (_ : (sG).map '' (gRet).B ⊆ (configuration F i th).input)
      (_ : ∀ τ : QState (H.RegionBasis Y hY × (sG).RegionBasis Vret),
        τ ∈ (constraints sG
          (BallDataOn.ofFiniteState (R := R) hY (σ.state (H.regionSites Y hY)))
          WG r (by linarith)).informationConvexWithAncilla (H.RegionBasis Y hY)
          ((sG).regionSites_mono (gRet).visible_subset_witness) →
        (((sG).restriction (gRet).leftCore_subset).ancilla (H.RegionBasis Y hY)).mapState τ =
          ((FiniteEmbeddedWitness.toSource sG (host_core_injOn (gRet) hW) hY
            (host_core_subset (gRet) hWY)).ancilla (H.RegionBasis Y hY)).mapState
              (σ.state (H.regionSites Y hY)).purification →
        (((sG).restriction (inter_subset_left.trans kV :
            K ∩ (sG).map ⁻¹' ((configuration F i th).B ∪
              (Y \ (configuration F i th).support)) ⊆ Vret)).ancilla
              (H.RegionBasis Y hY)).mapState τ =
          ((FiniteEmbeddedWitness.toSource sG
            ((show InjOn (sG).map K from fun x hx y hy h =>
              congrArg Subtype.val (sheet.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)).mono
                inter_subset_left) hY
            ((image_mono inter_subset_left).trans kY)).ancilla (H.RegionBasis Y hY)).mapState
              (σ.state (H.regionSites Y hY)).purification),
      ∃ T : QChannel
          (Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).B) ×
            Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).E))
          (Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).B) ×
            Basis H.siteBasis (((configuration F i th).ambientConfiguration H (hY.subset inY)).C)),
        Merges ((QChannel.reindex
          (((configuration F i th).ambientConfiguration H (hY.subset inY)).supportCoordinates
            H.siteBasis)).mapState
          (σ.state ((configuration F i th).ambientConfiguration H (hY.subset inY)).support)) T := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro K kV kY sheet cover coverExt coreOnBridge bridgeInSupport seamInInput annMarg
  obtain ⟨Φ,attach⟩ := attach_pullback_retaining_outer_collar u v hc hc' j j' hj hj' ha haR agree
    opposite hr hra H hseam hscale hμ hmax hY hW hWY σ refY bfY bgY A₁ A₂ hAV hann hA bridgeState
    hsector
  have marg : (QChannel.traceLeft (H.RegionBasis Y hY) _).mapState
      (σ.state (H.regionSites Y hY)).purification = σ.state (H.regionSites Y hY) :=
    QState.ext (canonicalPurification_marginal _)
  exact merging_on_embedded_sheet gRet nR F i fam dim hth small hRth hr hμ hmicro hsR hY inY
    collar σ admit hW hWY kV kY sheet cover coverExt coreOnBridge bridgeInSupport seamInInput Φ
    (attach _ _ marg) annMarg

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_on_embedded_sheet,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_of_bridge_sector] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_of_bridge_sector
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_on_embedded_sheet
