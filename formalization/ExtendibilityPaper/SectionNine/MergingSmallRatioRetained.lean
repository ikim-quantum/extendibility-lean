import ExtendibilityPaper.SectionNine.BridgeAttachmentTheorem
import ExtendibilityPaper.SectionEight.GluedOuterWitnessReadout
import ExtendibilityPaper.SectionNine.MergingSmallRatioAttachment

/-! # Theorem 9.15 with the outer collar of the host retained

In `AdmitsBridgeAttachment` the bridge is the left parent `f` and the host is
the right parent `g`; the attachment is stated for the interchanged placement
`qActual`, whose left parent is the host. Its output is a state on the glued
material only, so the outer working collar of the host is traced out.

For Theorem 9.16 the host is a surrounding region with one boundary
component that is not glued, and the purification is taken on a region that
contains the working collar of the host. The collar outside the unglued
boundary must then stay in the output, beside the purifier. Here the visible
region of the host in `qActual` is enlarged to its selected witness
`hostSeen`: the host and its exterior strips over the boundary labels off
the seam. The witness placement, the seam registers and the shell contexts
are unchanged, so the seam agreement of Theorem 9.15 applies verbatim.

* `attach_retaining_outer_collar`: for a bridge state in the joint sector,
  one channel `Φ` on the seam half, chosen before the spectator and the state
  of the host, and for every consistent host state with the vacuum on the
  half collar a glued state on the enlarged visible region with the three
  properties used by `merging_identities_of_gluing_output`.
* `attach_pullback_retaining_outer_collar`: the same for the host state that
  is the pullback of a state `ψ` of a spectator and a physical region `Dreg`
  containing the embedded witness region of the host, whose `Dreg` marginal
  is the reference. Consistency of the pullback and the vacuum test on the
  half collar are derived. Nothing is assumed about `ψ` outside `Dreg`. -/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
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
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
variable (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)

open BridgeAttachment MarkovGluing MarkovTensor FiniteSystem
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

/-- The host with its exterior strips off the seam lies in its cut. -/
theorem hostSeen_subset_cut : hostSeen ⊆ Wr := by
  intro x hx
  obtain ⟨p,rfl⟩ := (parentPoint_bijective g.boundary j' a).2 x
  refine ⟨p,?_,rfl⟩
  rcases p with y | (⟨s,t⟩ | ⟨z,t⟩)
  · trivial
  · exact ((outer_mem_selectedWitnessRegion_iff ..).mp hx).resolve_left t.property.2.ne |>.2
  · exact (((outer_mem_selectedWitnessRegion_iff ..).mp hx).resolve_left t.property.2.ne).1
      (mem_range_self z) |>.elim

/-- The exterior strips of the host meet no original occurrence of the bridge. -/
theorem hostSeen_overlap :
    letI := (A).chartedSpace
    (ιR '' hostSeen) ∩ (ιL '' VL) ⊆ (ιR '' VR) ∩ (ιL '' VL) := by
  letI := (A).chartedSpace
  rintro z ⟨⟨p,hp,rfl⟩,hleft⟩
  refine ⟨⟨p,?_,rfl⟩,hleft⟩
  obtain ⟨x,rfl⟩ := (parentPoint_bijective g.boundary j' a).2 p
  rcases x with y | (⟨s,t⟩ | ⟨z,t⟩)
  · exact mem_range_self y
  · obtain ⟨_,⟨q,rfl⟩,eq⟩ := hleft
    change embedding (B := B₀) f.boundary Lp (parentPoint f.boundary j a (.inl q)) = _ at eq
    rw [embedding_parentPoint (B := B₀) g.boundary Tp,
      embedding_parentPoint (B := B₀) f.boundary Lp] at eq
    exact t.property.2.ne ((original_eq_outer_iff B₀ a _ _).mp eq).2 |>.elim
  · exact (((outer_mem_selectedWitnessRegion_iff ..).mp hp).resolve_left t.property.2.ne).1
      (mem_range_self z) |>.elim

local notation "gRet" => BoundaryQuantum.Placement.retainLeft qActual
  (visibleRegion_subset_selectedWitnessRegion g.boundary a (range j') (2*r))
  (hostSeen_subset_cut (g := g) (j' := j') (a := a) (r := r))

variable {micro : ℝ} {U : Set (Ambient d)} (hscale : 256*r ≤ R) (hμ : 0 < micro)
  (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
  (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
  (bf : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
  (bg : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)

include hseam hr hra in
/-- No spin lies on two occurrences of the enlarged host and the bridge. -/
theorem retained_noSeam :
    letI := (A).chartedSpace
    letI := (A).isManifold
    Disjoint ((sG).regionSites ((eR).map '' hostSeen)) ((sG).regionSites ((eL).map '' VL)) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  have old := (actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H hra hseam).symm
  have overlap := hostSeen_overlap (r := r) u v hc hc' j j' hj hj' ha haR agree opposite
  apply Finset.disjoint_left.mpr
  intro i hi hjl
  have both := overlap ⟨((sG).mem_regionSites _ _).mp hi,((sG).mem_regionSites _ _).mp hjl⟩
  exact Finset.disjoint_left.mp old ((sG).mem_regionSites _ _ |>.mpr both.1) hjl

local notation "nR" => retained_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam

private theorem seam_reverse {E P : Type*} [MetricSpace E] {H₀ : AmbientSpinSystem E}
    [TopologicalSpace P] [CompactSpace P] {s : Source H₀ P} {X Y : Set P}
    (ρ : s.RegionState X) (σ : s.RegionState Y) (hm : s.SeamAgree X Y ρ σ) :
    s.SeamAgree Y X σ ρ := by
  have ho : Y ∩ X ⊆ X ∩ Y := (inter_comm Y X).subset
  have hh := congrArg (s.restriction ho).mapState hm
  unfold Source.SeamAgree
  simpa only [s.restriction_trans] using hh.symm

include hscale hμ hmax ref bf bg in
/-- Corollary 8.7 for the placement with the enlarged host: one recovery
channel on the seam, uniform in the spectator and in both parent states. -/
theorem retained_uniform_gluing.{z} :
    letI := (A).chartedSpace
    letI := (A).isManifold
    BoundaryQuantum.UniformRelativeGluing.{_,_,_,_,z,_} gRet nR data (by linarith) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φl,hΦl⟩ := leftShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr
    hra H hseam hscale hμ hmax data ref bf
  obtain ⟨Ψr,hΨr⟩ := rightShellContext_recovers u v hc hc' j j' hj hj' ha haR agree opposite hr
    hra H hscale hμ hmax data ref bg
  apply BoundaryQuantum.uniform_relative_gluing gRet nR data _
    (rightShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr hra H)
    (leftShellContext u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hseam) Ψr Φl
  · intro Z _ _
    exact hΨr _
  · exact hΦl _

include hscale hμ hmax ref bf bg in
/-- **Theorem 9.15 with the outer collar of the host in the output.** -/
theorem attach_retaining_outer_collar.{z}
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL data VL WL (A₁∪A₂) hAV
      (visibleRegion_subset_witnessRegion f.boundary a (by positivity))
      (physicalJointAnchor sL _ hA σ) r (by linarith)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let hDA := manuscript_half_in_annuli u v hc hc' j j' hj hj' ha haR agree opposite hr hra A₁ A₂ hann
    let hd := embedded_subreadout eL eR hDA hA
    let hD := manuscript_half_in_witness v j' ha hr hra
    ∃ Φ : QChannel ((sG).RegionBasis (gRet).B) ((sG).RegionBasis (gRet).B ×
        (sG).RegionBasis (gRet).C × (sG).RegionBasis (((eL).map '' VL) \ (gRet).C)),
    ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ρ : QState (Z × (sR).RegionBasis WR)),
      IsConsistentOn sR data WR r (by linarith) (Source.ptQ Z ρ) →
      (FiniteEmbeddedWitness.toPhysical sR hd (image_bounded sR D₊)).mapState
        (((sR).restriction hD).mapState (Source.ptQ Z ρ)) =
          σ.state (H.regionSites ((sR).map '' D₊) (image_bounded sR D₊)) →
      ∃ τ : QState (Z × (sG).RegionBasis ((eR).map '' hostSeen ∪ (eL).map '' VL)),
        τ ∈ (constraints sG data WG r (by linarith)).informationConvexWithAncilla Z
          ((sG).regionSites_mono (gRet).visible_subset_witness) ∧
        (((sG).restriction (gRet).leftCore_subset).ancilla Z).mapState τ =
          (gRet).leftVisibleWith Z ρ ∧
        relabel ((gRet).visibleCoordinatesWith nR Z) τ =
          (Φ.ancilla (Z × (sG).RegionBasis (((eR).map '' hostSeen) \ (gRet).B))).mapState
            (relabel ((gRet).leftCoordinatesWith Z) ((gRet).leftVisibleWith Z ρ)) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro hDA hd hD
  obtain ⟨bridgeWitness,hb,hvis⟩ := hsector.1
  obtain ⟨G,hG⟩ := retained_uniform_gluing u v hc hc' j j' hj hj' ha haR agree
    opposite hr hra H hseam hscale hμ hmax data ref bf bg
  refine ⟨fromVisibleRight G (relabel (gRet).rightCoordinates ((gRet).rightVisible bridgeWitness)),?_⟩
  intro Z _ _ ρ hρ vac
  have half := bridge_half_vacuum_agreement u v hc hc' j j' hj hj' ha haR agree opposite hr hra H
    hseam A₁ A₂ hAV hann hA σ data (by linarith) bridgeState bridgeWitness (Source.ptQ Z ρ)
    _ hvis hsector vac
  have hg := bridge_extension_match u v hc hc' j j' hj hj' ha haR agree opposite hr hra H hμ hscale
    hmax hseam data ref bf bridgeWitness (Source.ptQ Z ρ) hb hρ (half _ _)
  have hs := seam_reverse _ _ hg
  have swapWitness : Source.ptQ Z ((gRet).leftWitnessWith Z ρ) =
      (pActual).rightWitness (Source.ptQ Z ρ) := by
    unfold BoundaryQuantum.Placement.leftWitnessWith
    rw [Source.ptQ_ancilla,Source.ptQ_ancilla]
    rfl
  obtain ⟨τ,hτ,-,hl,-,hform⟩ := hG Z ρ bridgeWitness hρ hb (swapWitness ▸ hs)
    (fixed := (eR).map '' hostSeen) Subset.rfl
  exact ⟨τ,hτ,hl,hform⟩

include hscale hμ hmax in
/-- **The attachment for the pullback of a purification.** `Dreg` is a
bounded region containing the embedded witness region of the host, in
particular its outer working collar. The reference data are the ball
marginals of the global state inside `Dreg`. For every state `ψ` of a
spectator and `Dreg` whose `Dreg` marginal is the reference, the host state
is the pullback of `ψ`. -/
theorem attach_pullback_retaining_outer_collar.{z}
    {Dreg : Set (Ambient d)} (bounded : Bornology.IsBounded Dreg)
    (hW : InjOn (sR).map WR) (hWD : (sR).map '' WR ⊆ Dreg) (σ : GlobalState H.siteBasis)
    (refD : Admission.IsReferenceExtendible
      (BallDataOn.ofFiniteState (R := R) bounded (σ.state (H.regionSites Dreg bounded)))
      (standardScheduledConfigurations d micro r))
    (bfD : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer Dreg a)
    (bgD : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer Dreg a)
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁ ∪ A₂ ⊆ VL)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t)) ∈ A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (bridgeState : (sL).RegionState VL)
    (hsector : bridgeState ∈ Sigma11 sL
      (BallDataOn.ofFiniteState (R := R) bounded (σ.state (H.regionSites Dreg bounded)))
      VL WL (A₁∪A₂) hAV (visibleRegion_subset_witnessRegion f.boundary a (by positivity))
      (physicalJointAnchor sL _ hA σ) r (by linarith)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ Φ : QChannel ((sG).RegionBasis (gRet).B) ((sG).RegionBasis (gRet).B ×
        (sG).RegionBasis (gRet).C × (sG).RegionBasis (((eL).map '' VL) \ (gRet).C)),
    ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Dreg bounded)),
      (QChannel.traceLeft Z _).mapState ψ = σ.state (H.regionSites Dreg bounded) →
      ∃ τ : QState (Z × (sG).RegionBasis ((eR).map '' hostSeen ∪ (eL).map '' VL)),
        τ ∈ (constraints sG
          (BallDataOn.ofFiniteState (R := R) bounded (σ.state (H.regionSites Dreg bounded)))
          WG r (by linarith)).informationConvexWithAncilla Z
          ((sG).regionSites_mono (gRet).visible_subset_witness) ∧
        (((sG).restriction (gRet).leftCore_subset).ancilla Z).mapState τ =
          (gRet).leftVisibleWith Z
            (((FiniteEmbeddedWitness.toSource sR hW bounded hWD).ancilla Z).mapState ψ) ∧
        relabel ((gRet).visibleCoordinatesWith nR Z) τ =
          (Φ.ancilla (Z × (sG).RegionBasis (((eR).map '' hostSeen) \ (gRet).B))).mapState
            (relabel ((gRet).leftCoordinatesWith Z) ((gRet).leftVisibleWith Z
              (((FiniteEmbeddedWitness.toSource sR hW bounded hWD).ancilla Z).mapState ψ))) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  obtain ⟨Φ,hΦ⟩ := attach_retaining_outer_collar u v hc hc' j j' hj hj' ha haR agree opposite hr
    hra H hseam hscale hμ hmax
    (BallDataOn.ofFiniteState (R := R) bounded (σ.state (H.regionSites Dreg bounded))) refD bfD
    bgD A₁ A₂ hAV hann hA σ bridgeState hsector
  refine ⟨Φ,fun Z _ _ ψ marginal => ?_⟩
  have traced : Source.ptQ Z
      (((FiniteEmbeddedWitness.toSource sR hW bounded hWD).ancilla Z).mapState ψ) =
      (FiniteEmbeddedWitness.toSource sR hW bounded hWD).mapState
        (σ.state (H.regionSites Dreg bounded)) := by
    rw [Source.ptQ_ancilla]
    exact congrArg _ marginal
  refine hΦ Z _ ?_ ?_
  · rw [traced]
    exact FiniteEmbeddedWitness.toSource_isConsistent sR hW bounded hWD _ _
  · rw [traced,FiniteEmbeddedWitness.restriction_toSource,
      FiniteEmbeddedWitness.toPhysical_toSource]
    exact σ.consistent (H.regionSites_mono _ _
      ((image_mono (manuscript_half_in_witness v j' ha hr hra)).trans hWD))

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.hostSeen_subset_cut,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.hostSeen_overlap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.retained_noSeam,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.retained_uniform_gluing,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.attach_retaining_outer_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.attach_pullback_retaining_outer_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.attach_retaining_outer_collar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.attach_pullback_retaining_outer_collar
