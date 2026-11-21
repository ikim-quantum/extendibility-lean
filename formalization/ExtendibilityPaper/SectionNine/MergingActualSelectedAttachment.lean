import ExtendibilityPaper.SectionNine.MergingPlacedAttachmentChannel
import ExtendibilityPaper.SectionNine.MergingActualSelectedAttachmentInput
import ExtendibilityPaper.SectionNine.MergingOldWitness

/-! # The selected attachment on the placed ends of the bridge

The attachment channel of 9.15 with the vacuum of 9.11 on the prescribed
seams, for an old parent with fixed boundary labels `KR` off the seam. The
joint state of the bridge and the channel are those of the ordinary
statement: one channel serves old-parent states on the full witness and
old-parent states given only on the selected witness. The bridge has no
fixed labels.

For the punctured old host the fixed labels are its outer sphere. Its
selected witness is then embedded in physical space with image in the closed
host ball, so the marginal of the global state on that ball pulls back to an
input of the selected attachment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace
  GeometricCollar ImmersedConstraints BridgeSpine PuncturedOldHost SectionEight
  WorkingCollar ImmersedRegion TameStateFamily SectionEight.ExtensionSide BridgeAttachment
  ImmersedHalfSpaceAtlas
open FiniteSystem FiniteEmbeddedWitness MarkovTensor LocalPurifiabilityEntropy
universe q z

/-- The reference scale of the attachment at the constructed radius. -/
theorem placed_scale (d : ℕ) {a r R : ℝ} (hr : 0 < r)
    (hMacro : r ≤ (MainScales.constants (d+2)).macroscopic*R) (thick : 16384000*R ≤ a) :
    256*r ≤ a/2048000 := by
  linarith [MainScales.constants_annulus_scale hr hMacro]

section Placed
variable {d : ℕ} {M N M' N' : Type*}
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

omit [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  [CompactSpace N] [T2Space N] in
/-- Every seam label is one of the two labeled ends. -/
theorem seamMark_marked (x : Bool × RoundBall.Boundary (d+2)) :
    (E.seamMark P) x ∈ range (E.lab false) ∪ range (E.lab true) := by
  obtain ⟨j,x⟩ := x
  cases j
  · exact Set.mem_union_left _ (Set.mem_range_self x)
  · exact Set.mem_union_right _ (Set.mem_range_self x)

/-- **The selected attachment at the placed ends.** One joint state of the
bridge in the vacuum sector of its labeled half-collars and one channel such
that the conclusion of 9.15 holds both for old-parent states on the full
witness and for old-parent states given on the selected witness, with an
arbitrary spectator. -/
def SelectedPlacedAttachment : Prop :=
  ∃ (hf : ∀ x k, f.boundaryMap ((E.seamMark P) x) ≠ H.position k)
    (hi : InjOn (src).map ((marks) false ∪ (marks) true))
    (state : (src).RegionState (visibleRegion f.boundary (8*r))),
    state ∈ globalJointSector σ p (pos8).le hwidth hr hrτ (fun j => range (E.lab j)) hi ∧
    letI := (gA).chartedSpace
    letI := (gA).isManifold
    ∃ Φ, BridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' (E.seamMark P) j'
        (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite hr
        (show 2*r < 8*r by linarith only [hr]) H hf globalData ((marks) false) ((marks) true)
        (seam_in_labeled_half_collars u hc (E.seamMark P) pos8 hwidth hr scale
          (fun j => range (E.lab j)) (seamMark_marked P E)) hi σ state hrτ Φ ∧
      SelectedBridgeAttachmentWith.{_,_,_,_,_,z,_} u v hc hc' (E.seamMark P) j'
        (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite hr
        (show 2*r < 8*r by linarith only [hr]) H hf ∅ KR (fun _ => Set.notMem_empty _) hKR globalData
        ((marks) false) ((marks) true)
        (seam_in_labeled_half_collars u hc (E.seamMark P) pos8 hwidth hr scale
          (fun j => range (E.lab j)) (seamMark_marked P E)) hi σ state hrτ Φ

/-- Apply both bridge theorems on one source with the same labeled faces
and collar choices, with fixed labels on the old parent. A spin-free
physical frontier suffices. -/
theorem selected_attachment_on_placed_ends (model : PuncturedPresentation (d+2) M N)
    (ha : 0 < a) (small : a ≤ ratio (d+2)*s)
    (hMacro : r ≤ (MainScales.constants (d+2)).macroscopic*R)
    (thick : 16384000*R ≤ a) (hm : 0 < micro) (ext : MicroExtendible H σ micro r)
    (microBound : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (step : micro ≤ r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    (free : ∀ j, Disjoint (frontier (O j).image) (range H.position)) :
    SelectedPlacedAttachment.{q,z} u v hc hc' P E j' hj' agree opposite H σ KR hKR hr scale := by
  have hf (x : Bool × RoundBall.Boundary (d+2)) (k : H.Site) :
      f.boundaryMap ((E.seamMark P) x) ≠ H.position k := by
    rw [EndLabels.seamMark_apply,E.mark]
    intro eq
    apply Set.disjoint_left.mp (free x.1) _ ⟨k,eq.symm⟩
    rw [←(O x.1).boundaryMap_range_eq_frontier]
    exact mem_range_self _
  have joint := joint_vacuum_at_placed_ends p O P E model ha small hr hMacro thick hm H σ ext
    microBound step D dim
  have budget : micro ≤ r/(294912*(packingBound (d+2) 32 : ℝ)^2) := by
    simpa only [MainScales.constants,MainScales.microscopic,MainScales.colors,one_div,
      div_eq_mul_inv,one_mul,mul_comm] using microBound
  obtain ⟨hi,state,member,attach⟩ := attach_global_half_collars_selected.{_,_,_,_,_,z,_} u v hc hc'
    (E.seamMark P) j' (E.seamMark_isOpenEmbedding P) hj' pos8 hwidth agree opposite hr
    (by linarith only [hr]) H hf ∅ KR (fun _ => Set.notMem_empty _) hKR scale hm budget σ ext
    (fun j => range (E.lab j)) (seamMark_marked P E) joint
  exact ⟨hf,hi,state,member,attach⟩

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

/- [Fable coordinator, 19 Nov 2026] The definition `SelectedPlacedMerging` and
the theorem `selected_merging_on_placed_ends` are disabled, not deleted.
Elaborating the definition alone exhausts memory: it passed 11 GB in under two
minutes and never finished, and the pinned `lake build` of this module was
killed by the system after 18 minutes. Nothing else in the project uses either
declaration. `placed_merging_channel` in `MergingConstructedChannel` obtains the
same conclusion from `SelectedPlacedAttachment` and
`selected_attachment_output`. The original text follows, with each line
prefixed by `-- `. -/
-- /-- **Theorem 9.16 at the placed ends, given the common sheet.** The merging
-- conclusion for the global state, for every embedded sheet `K` of the glued
-- source over `Y` with its ball and exterior readouts on the selected glued
-- witness. The old parent enters only through its selected witness. -/
-- def SelectedPlacedMerging (hW : InjOn (sHost).map SRp) {Y : Set (Ambient (d+2))}
--     (hY : Bornology.IsBounded Y) (hWY : (sHost).map '' SRp ⊆ Y)
--     (cfg : MicroRecipe.Configuration (Ambient (d+2))) (inY : cfg.support ⊆ Y) : Prop :=
--   letI := (gA).chartedSpace
--   letI := (gA).isManifold
--   ∀ {K : Set (Completion B₀ (8*r))} (kV : K ⊆ VGp) (kY : (sGp).map '' K ⊆ Y) (emb : InjOn (sGp).map K)
--     (_ : cfg.B ∪ cfg.C ⊆ (sGp).map '' K) (_ : cfg.B ∪ (Y \ cfg.support) ⊆ (sGp).map '' K)
--     (_ : ∀ x ∈ K, (sGp).map x ∈ cfg.C → x ∈ (eLp).map '' VLp)
--     (_ : (sGp).map '' ((eLp).map '' VLp) ⊆ cfg.support)
--     (_ : (sGp).map '' (BoundaryQuantum.Placement.swap pAct).B ⊆ cfg.input)
--     (_ : ∀ τ : QState (H.RegionBasis Y hY × (sGp).RegionBasis VGp),
--       τ ∈ (constraints sGp globalData SGp r hrτ).informationConvexWithAncilla (H.RegionBasis Y hY)
--         ((sGp).regionSites_mono (qSelp).visible_subset_witness) →
--       ((sGp).restriction (inter_subset_left.trans kV :
--           K ∩ (sGp).map ⁻¹' (cfg.B ∪ cfg.C) ⊆ VGp)).mapState
--         ((QChannel.traceLeft (H.RegionBasis Y hY) _).mapState τ) =
--         (toSource sGp (emb.mono inter_subset_left) hY
--           ((image_mono inter_subset_left).trans kY)).mapState (σ.state (H.regionSites Y hY)))
--     (_ : ∀ τ : QState (H.RegionBasis Y hY × (sGp).RegionBasis VGp),
--       τ ∈ (constraints sGp globalData SGp r hrτ).informationConvexWithAncilla (H.RegionBasis Y hY)
--         ((sGp).regionSites_mono (qSelp).visible_subset_witness) →
--       (((sGp).restriction (qSelp).leftCore_subset).ancilla (H.RegionBasis Y hY)).mapState τ =
--         ((toSource sGp (host_core_injOn qSelp hW) hY (host_core_subset qSelp hWY)).ancilla
--           (H.RegionBasis Y hY)).mapState (σ.state (H.regionSites Y hY)).purification →
--       (((sGp).restriction (inter_subset_left.trans kV :
--           K ∩ (sGp).map ⁻¹' (cfg.B ∪ (Y \ cfg.support)) ⊆ VGp)).ancilla (H.RegionBasis Y hY)).mapState τ =
--         ((toSource sGp (emb.mono inter_subset_left) hY
--           ((image_mono inter_subset_left).trans kY)).ancilla (H.RegionBasis Y hY)).mapState
--             (σ.state (H.regionSites Y hY)).purification),
--     ∃ T : QChannel
--         (Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).B ×
--           Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).E)
--         (Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).B ×
--           Basis H.siteBasis (cfg.ambientConfiguration H (hY.subset inY)).C),
--       Merges ((QChannel.reindex ((cfg.ambientConfiguration H (hY.subset inY)).supportCoordinates
--         H.siteBasis)).mapState (σ.state (cfg.ambientConfiguration H (hY.subset inY)).support)) T
--
-- /-- The selected attachment at the placed ends gives the gluing output of
-- `physical_merging_on_common_sheet` for the canonical purification of the
-- marginal of the global state on `Y`, whenever the selected witness of the old
-- parent is embedded with image in `Y`. -/
-- theorem selected_merging_on_placed_ends
--     (att : SelectedPlacedAttachment.{q,q} u v hc hc' P E j' hj' agree opposite H σ KR hKR hr scale)
--     (hW : InjOn (sHost).map SRp) {Y : Set (Ambient (d+2))}
--     (hY : Bornology.IsBounded Y) (hWY : (sHost).map '' SRp ⊆ Y)
--     (cfg : MicroRecipe.Configuration (Ambient (d+2))) (inY : cfg.support ⊆ Y) :
--     SelectedPlacedMerging u v hc hc' P E j' hj' agree opposite H σ KR hKR hr scale hW hY hWY cfg inY := by
--   obtain ⟨hf,hi,state,_,Φ,_,hsel⟩ := att
--   exact selected_merging_of_attachment u v hc hc' (E.seamMark P) j' (E.seamMark_isOpenEmbedding P) hj'
--     pos8 hwidth agree opposite hr h28 H hf ∅ KR (fun _ => Set.notMem_empty _) hKR σ
--     ((marks) false) ((marks) true) _ hi state hrτ Φ hY hsel hW hWY cfg inY

end Placed
end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.selected_attachment_on_placed_ends] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
