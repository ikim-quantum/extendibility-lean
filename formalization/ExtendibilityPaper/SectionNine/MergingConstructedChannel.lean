import ExtendibilityPaper.SectionNine.MergingChannelFromWorkingAttachment
import ExtendibilityPaper.SectionNine.MergingActualSelectedAttachment

/-! # The merging channel on the placed selected attachment

`WorkingAttachmentChannelAt` is the statement of
`merging_channel_from_working_attachment` at one radius `L` of the host
ball; `exists_workingAttachmentChannelAt` records that it holds for all
large `L`.

`placed_merging_channel` applies it on its actual common source: the glued
working source of the bridge and the old host at the placed ends, with the
selected gluing placement that has the old host on the left. The gluing
output is the one of the selected attachment for the canonical purification
of the marginal of the global state on the host ball. The remaining inputs
are the section of the glued working source over the retained region and
the locations of the seam register and of the bridge; they are the
conclusions of `PuncturedOldHost.retained_working_section`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000
set_option quotPrecheck false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

section Statement
open _root_.ExtendibilityPaper.Geometry ImmersedConstraints
open SectionEight SectionEight.BoundaryQuantum FiniteEmbeddedWitness MarkovTensor FiniteSystem
open LocalPurifiabilityEntropy MaterialCollar WorkingExterior
universe u p q w

/-- The conclusion of `merging_channel_from_working_attachment` at the host
ball of radius `L`. -/
def WorkingAttachmentChannelAt {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (a r micro : ℝ) (c : Ambient d) (L : ℝ) : Prop :=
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
            Merges ((QChannel.reindex (regs.supportCoordinates H.siteBasis)).mapState (σ.state regs.support)) T

/-- It holds at every sufficiently large radius. -/
theorem exists_workingAttachmentChannelAt {d : ℕ} [NeZero d]
    (F : SmoothDiskEmbedding d) (i : Fin d) {rad a r R' micro : ℝ} (fam : Family F i rad)
    (dim : 2 ≤ d) (ha : 0 < a) (small : a ≤ ratio d*rad) (hr : 0 < r) (hR' : 0 < R')
    (fit : 16384000*R' ≤ a) (scale : r ≤ (MainScales.constants d).macroscopic*R')
    (hm : 0 < micro) (hμ : micro ≤ (MainScales.constants d).microscopic*r) (c : Ambient d) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L → WorkingAttachmentChannelAt.{u,p,q,w} F i a r micro c L :=
  merging_channel_from_working_attachment.{u,p,q,w} F i fam dim ha small hr hR' fit scale hm hμ c

end Statement

open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace
  GeometricCollar ImmersedConstraints BridgeSpine PuncturedOldHost SectionEight
  WorkingCollar ImmersedRegion TameStateFamily SectionEight.ExtensionSide BridgeAttachment
  ImmersedHalfSpaceAtlas
open FiniteSystem FiniteEmbeddedWitness MarkovTensor LocalPurifiabilityEntropy
universe q

section Placed
variable {d : ℕ} {M N M' N' : Type}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace N] [T2Space N]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (d+2)) M']
  [IsManifold (𝓡∂ (d+2)) ∞ M'] [CompactSpace M'] [T2Space M'] [TopologicalSpace N']
  [ChartedSpace (Ambient ((d+2)-1)) N'] [IsManifold (𝓡 ((d+2)-1)) ∞ N'] [CompactSpace N'] [T2Space N']
  {f : ImmersedRegion (d+2) M N} {g : ImmersedRegion (d+2) M' N'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {a s L R micro r : ℝ}
variable (u : f.InnerNormalCollar n (a/2048000)) (v : g.InnerNormalCollar n' (a/2048000))
  (hc : f.CurvatureBound n (a/2048000)) (hc' : g.CurvatureBound n' (a/2048000))
  {O : Bool → SmoothDiskEmbedding (d+2)} {center : (Ambient (d+2))}
  (P : Placement O center L (a/512) (s/2)) (E : EndLabels f O)
variable (j' : (Bool × RoundBall.Boundary (d+2)) ↪ N') (hj' : IsOpenEmbedding j')
  (agree : ∀ x, f.boundaryMap ((E.seamMark P) x) = g.boundaryMap (j' x))
  (opposite : ∀ x, n'.map (j' x) = -n.map ((E.seamMark P) x))
  (H : AmbientSpinSystem.{0,q} (Ambient (d+2))) (σ : GlobalState H.siteBasis)
  (KR : Set N') (hKR : ∀ x, j' x ∉ KR)
  (hr : 0 < r) (scale : 256*r ≤ a/2048000)

set_option quotPrecheck false
local notation "pos8" => (show (0:ℝ) < 8*r by positivity)
local notation "hwidth" => (show 8*r < a/2048000 by linarith only [scale,hr])
local notation "hτ" => (show (0:ℝ) < a/2048000 by linarith only [scale,hr])
local notation "hrτ" => (show r ≤ a/2048000 by linarith only [scale,hr])
local notation "p" => pointOfCollar u hc hτ
local notation "src" => workingSource H p (8*r) (pos8).le hwidth
local notation "marks" => fun j : Bool => occurrence p (8*r) (range (E.lab j))
local notation "gA" => immersedGluedAtlas u v hc hc' (E.seamMark P) j'
  (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite
local notation "globalData" => BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=(a/2048000)) σ
local notation "h28" => (show 2*r < 8*r by linarith only [hr])
local notation "sHost" => workingSource H (pointOfCollar v hc' hτ) (8*r) (pos8).le hwidth
local notation "SRp" => selectedWitnessRegion g.boundary (8*r) KR (2*r)
local notation "B₀" => ImmersedRegion.boundary (parametrizedGluedRegion u v hc hc' (E.seamMark P) j'
  (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite)
local notation "sGp" => gluedWorkingSource u v hc hc' (E.seamMark P) j'
  (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite H
local notation "eLp" => leftWorkingEmbedding u v hc hc' (E.seamMark P) j'
  (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite H
local notation "pAct" => actualBoundaryPlacement u v hc hc' (E.seamMark P) j'
  (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite hr H h28
local notation "qSelp" => BoundaryQuantum.Placement.swap
  (actualSelectedBoundaryPlacement u v hc hc' (E.seamMark P) j' (E.seamMark_isOpenEmbedding P) hj'
    pos8 hwidth agree opposite hr H ∅ KR h28 (fun _ => Set.notMem_empty _) hKR)
local notation "SGp" => selectedWitnessRegion B₀ (8*r)
  {z : SectionEight.ExtensionPair.Faces (E.seamMark P) j' |
    Sum.elim (fun x => x.val ∈ (∅ : Set N)) (fun x => x.val ∈ KR) z} (2*r)
local notation "VGp" => visibleRegion B₀ (8*r)
local notation "VLp" => visibleRegion f.boundary (8*r)

/-- **The merging channel at the placed ends.** From the channel statement
at radius `L`, the selected attachment at the placed ends, the embedding of
the selected witness of the old host in the host ball, and a section of the
glued working source over the retained region that is visible, uses the
bridge over `C`, and for which the bridge lies in the support and the seam
register in the input. -/
theorem placed_merging_channel (F : SmoothDiskEmbedding (d+2)) (i : Fin (d+2))
    (chan : WorkingAttachmentChannelAt.{q,0,0,0} F i a r micro center L)
    (ext : MicroExtendible H σ micro r)
    (att : SelectedPlacedAttachment.{q,q} u v hc hc' P E j' hj' agree opposite H σ KR hKR hr scale)
    (hW : InjOn (sHost).map SRp) (hWY : (sHost).map '' SRp ⊆ closedBall center L) :
    letI := (gA).chartedSpace
    letI := (gA).isManifold
    ∀ (fsec : C(↥(closedBall center L \ thickening (a/2) (F.boundaryMap '' band i)),
        Completion B₀ (8*r)))
      (_ : ∀ x, (sGp).map (fsec x)=x.val) (_ : range fsec ⊆ VGp)
      (_ : ∀ x, x.val ∈ (configuration F i a).C → fsec x ∈ (qSelp).eR.map '' VLp)
      (_ : (sGp).map '' ((qSelp).eR.map '' VLp) ⊆ (configuration F i a).support)
      (_ : (sGp).map '' (qSelp).B ⊆ (configuration F i a).input),
      ∃ inY : (configuration F i a).support ⊆ closedBall center L,
        let regs := (configuration F i a).ambientConfiguration H (isBounded_closedBall.subset inY)
        ∃ T : QChannel (Basis H.siteBasis regs.B × Basis H.siteBasis regs.E)
            (Basis H.siteBasis regs.B × Basis H.siteBasis regs.C),
          Merges ((QChannel.reindex (regs.supportCoordinates H.siteBasis)).mapState
            (σ.state regs.support)) T := by
  letI := (gA).chartedSpace
  letI := (gA).isManifold
  intro fsec right visible core bridge seam
  obtain ⟨inY,all⟩ := chan
  obtain ⟨hf,hi,state,_,Φ,_,hsel⟩ := att
  obtain ⟨τ,member,protect,formula⟩ := selected_attachment_output u v hc hc' (E.seamMark P) j'
    (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite hr h28 H hf ∅ KR
    (fun _ => Set.notMem_empty _) hKR σ ((marks) false) ((marks) true) _ hi state hrτ Φ hsel hW
    isBounded_closedBall hWY (H.RegionBasis (closedBall center L) isBounded_closedBall)
    (σ.state (H.regionSites (closedBall center L) isBounded_closedBall)).purification
    (QState.ext (canonicalPurification_marginal _))
  exact ⟨inY,all H σ ext qSelp
    (actual_noSeam u v hc hc' (E.seamMark P) j' (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth
      agree opposite hr H h28 hf).symm hW hWY fsec right visible core bridge seam hrτ Φ τ member
    protect formula⟩

end Placed
end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exists_workingAttachmentChannelAt,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.placed_merging_channel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
