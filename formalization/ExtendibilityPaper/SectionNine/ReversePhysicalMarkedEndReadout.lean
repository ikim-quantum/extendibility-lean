import ExtendibilityPaper.SectionNine.ReversePhysicalCapMarginal
import ExtendibilityPaper.SectionNine.ReversePhysicalVacuumStrip
import ExtendibilityPaper.SectionNine.ReversePhysicalVisibleMark
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference
import ExtendibilityPaper.Quantum.TameCoreReadout

/-! A finite source, an original positive bridge witness, and an actual
marked cut produce the single-end channel and its protected annular
readout simultaneously. -/
noncomputable section
set_option Elab.async false

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
set_option quotPrecheck false
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.SectionEight Set Metric Topology ExtendibilityPaper.Geometry
open ImmersedRegion WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
open MicroRecipe MarkovTensor MarkovGluing SectionEight.BoundaryQuantum
open TameParameterSpace TameRelative TameStateFamily TameCoreReadout
open scoped Manifold ContDiff
section Predicate
variable {E X L B : Type*} [MetricSpace E] [ProperSpace E] {G : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace L] [CompactSpace L]
  [TopologicalSpace B] [CompactSpace B] {sL : Source G L} {sB : Source G B} {t : Source G X}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (p : Placement sL sB t VL WL VB WB V W r)

def MarkedEndOutput (hs : Disjoint (t.regionSites (p.eL.map '' VL)) (t.regionSites (p.eR.map '' VB)))
    (K : Set X) {D : Set E} (hD : Bornology.IsBounded D)
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P × G.RegionBasis D hD))
    (hW : InjOn sL.map WL) (hWD : sL.map '' WL⊆D) (inState : sB.RegionState WB)
    (Φ : QChannel (t.RegionBasis p.B) (t.RegionBasis p.B × t.RegionBasis p.C)) : Prop :=
  let cap := ((FiniteEmbeddedWitness.toSource sL hW hD hWD).ancilla P).mapState ψ
  let out := fromVisibleLeft Φ (relabel (p.leftCoordinatesWith P) (p.leftVisibleWith P cap))
  ∃ (γ : QState (P × t.RegionBasis V)) (hKV : K⊆V) (hi : InjOn t.map K) (hd : t.map '' K⊆D),
    ((t.restriction hKV).ancilla P).mapState γ=((FiniteEmbeddedWitness.toSource t hi hD hd).ancilla P).mapState ψ ∧
    groupLeft (groupLeft (relabel (p.visibleCoordinatesWith hs P) γ)) =
      (amplifyLeft (C:=t.RegionBasis ((p.eR.map '' VB) \ p.C)) out).mapState (relabel p.rightCoordinates (p.rightVisible inState))
/-- The channel on just the chosen retained bridge input reproduces
the purification, in canonically split host coordinates. -/
theorem MarkedEndOutput.retained
    (hs : Disjoint (t.regionSites (p.eL.map '' VL)) (t.regionSites (p.eR.map '' VB)))
    {ret : Set X} (hC : p.C⊆ret) (hR : ret⊆p.eR.map '' VB)
    {D : Set E} (hD : Bornology.IsBounded D)
    (P : Type*) [Fintype P] [DecidableEq P] (ψ : QState (P × G.RegionBasis D hD))
    (hW : InjOn sL.map WL) (hWD : sL.map '' WL⊆D) (inState : sB.RegionState WB)
    (Φ : QChannel (t.RegionBasis p.B) (t.RegionBasis p.B × t.RegionBasis p.C))
    (hp : MarkedEndOutput p hs (p.eL.map '' VL ∪ ret) hD P ψ hW hWD inState Φ) :
    let K := p.eL.map '' VL ∪ ret
    let cap := ((FiniteEmbeddedWitness.toSource sL hW hD hWD).ancilla P).mapState ψ
    let out := fromVisibleLeft Φ (relabel (p.leftCoordinatesWith P) (p.leftVisibleWith P cap))
    let input := relabel p.rightCoordinates (p.rightVisible inState)
    ∃ (hi : InjOn t.map K) (hd : t.map '' K⊆D),
      (amplifyLeft out).mapState (((FiniteSystem.restriction (H:=t.localBasis)
        (t.regionSites_mono (Set.sdiff_subset_sdiff_left hR))).ancilla (t.RegionBasis p.C)).mapState input) =
      groupLeft (groupLeft (relabel ((retained_parts p hs hC hR).withSpectator t.localBasis P)
        (((FiniteEmbeddedWitness.toSource t hi hD hd).ancilla P).mapState ψ))) := by
  obtain ⟨γ,kv,hi,hd,eq,hform⟩ := hp
  let cap := ((FiniteEmbeddedWitness.toSource sL hW hD hWD).ancilla P).mapState ψ
  let out := fromVisibleLeft Φ (relabel (p.leftCoordinatesWith P) (p.leftVisibleWith P cap))
  have hh := retained_channel p hs hC hR kv P γ out (relabel p.rightCoordinates (p.rightVisible inState)) hform
  rw [eq] at hh
  exact ⟨hi,hd,hh.symm⟩
end Predicate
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
  {n : f.UnitNormal} {n' : g.UnitNormal} {R r a : ℝ}
variable (hr : 0 < r) (hsmall : r≤(MainScales.constants d).macroscopic*R)
variable (ha : 0 < a) (haR : a < R) (h₂ : 2*r < a) (haeq : a=8*r)
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']

local notation "pG" => gluedWorkingPoint u v hc hc' j j' hj hj' ha haR agree opposite
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR

local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H

local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H



variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace d) P]
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Ambient (d-1)) Z]
variable [IsManifold (𝓡∂ d) ∞ P] [IsManifold (𝓡 (d-1)) ∞ Z] [CompactSpace P] [T2Space P]
variable {b : SmoothBoundary d P Z} {fixed : Set Z}
local notation "V₀" => visibleRegion B₀ a
local notation "W₀" => witnessRegion B₀ a (2*r)
local notation "CL" => (eL).map '' visibleRegion f.boundary a
local notation "w" => (selectedWitnessRegion b a fixed (2*r))
local notation "pActual" => actualBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂
variable (siteFree : ∀z i,f.boundaryMap (j z) ≠ H.position i)
local notation "hfree" => actual_noSeam u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂ siteFree
local notation "CR" => (eR).map '' visibleRegion g.boundary a
local notation "trim" => (witnessRegion g.boundary a (2*r))
local notation "capW" => (witnessRegion f.boundary a (2*r))
local notation "D₀" => (sG).RegionBasis (CR \ (pActual).C)

variable {O : Type*} [TopologicalSpace O] [CompactSpace O] [T2Space O] (old : Source H O)
variable {U D : Set (Ambient d)} (hU : Bornology.IsBounded U) (hD : Bornology.IsBounded D)
variable (hDU : D⊆U) (σ : H.RegionState U hU)
local notation "data" => BallDataOn.ofFiniteState (R:=R) hU σ
local notation "hrR" => MainScales.constants_reference_le_data hr hsmall

/-- For the concrete Section 8 placement the channel is fixed before
the bridge density and the purification. Its output has exactly their
specified marginal on all cap and retained bridge occurrences. -/
theorem marked_end_attachment.{z} (aeq : a=8*r)
    (ref : Reference b R fixed)
    (cutBody hole : SmoothDiskEmbedding d) (center : Ambient d) (L₀ : ℝ)
    (cap : range f.map=closedBall center L₀ \ interior cutBody.image)
    (cut : range (f.map ∘ (l))=range cutBody.boundaryMap) (ret : Set M') (hret : IsCompact ret)
    (hmat : g.map '' ret=cutBody.image \ interior hole.image) (hrmark : range (k)⊆ret)
    (hf : Function.Injective f.map) (hg : InjOn g.map ret)
    (hp : range ref.base.f.map=closedBall center L₀ \ interior hole.image) (hHD : hole.image⊆cutBody.image)
    (hround : ∀z∈fixed,dist (ref.base.f.boundaryMap z) center=L₀)
    (hdeep : cutBody.image⊆ball center (L₀-R))
    (e : SourceEmbedding sR old) (he : IsEmbedding e.map) {OW OA : Set O}
    (hbW : e.map '' trim⊆OW) (hOA : OA⊆OW) (hO : InjOn old.map OA) (hOU : old.map '' OA⊆U)
    (hAcompact : IsCompact OA) (hmark : ∀z,e.map (original g.boundary a (k z))∈OA)
    (hcover : ∀z : N, ∀t∈Icc (-r) r, g.boundaryMap (j' z)-t • n'.map (j' z)∈old.map '' OA)
    (hLW : InjOn (sL).map capW) (hLD : (sL).map '' capW⊆D)
    (hW : InjOn (workingSource H ref.base a ha.le haR).map w)
    (hWD : (workingSource H ref.base a ha.le haR).map '' w⊆D)
    {hR : 0<R} {hL₀ : 4*R≤L₀} (path : RoundTerminalPath ref center L₀ hR hL₀)
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
    (bufferR : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let K := CL ∪ (eR).map '' (original g.boundary a '' ret)
    ∃ Φ,
      ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis D hD)),
      Source.ptQ Z ψ=(H.restriction hD hU hDU).mapState σ →
      ∀ η : old.RegionState OW, IsConsistentOn old data OW r hrR η →
        (old.restriction hOA).mapState η=(FiniteEmbeddedWitness.toSource old hO hU hOU).mapState σ →
      MarkedEndOutput pActual hfree K hD Z ψ hLW hLD ((e.pullback hbW).mapState η) Φ := by
  let := (A).chartedSpace
  let := (A).isManifold
  have hscale := MainScales.reconstruction_bound hr (MainScales.constants_transport_bound hr hsmall)
  obtain ⟨Φ,hΦ⟩ := purified_cap_gluing_from_reference.{_,_,_,_,_,z,_} (d:=d) (r:=r) (R:=R) (a:=a) (micro:=micro) (U:=U)
    u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂ siteFree (by linarith only [hscale,hr])
    hμ (MainScales.microscopic_bound (d:=d) (r:=r) (micro:=micro) hmicro) data (hσ.ofFiniteState R) bufferL bufferR
  refine ⟨Φ,?_⟩
  intro Z _ _ ψ hm η hη hv
  obtain ⟨J,hy,hx,hfixed,hrange⟩ := exists_exact_marked_cut_readout u v hc hc' j j' hj hj' ha haR agree opposite hr H
    ref.base (Region.collar ref (Region.basePoint ref)) cutBody hole center L₀ cap cut ret hret hmat hrmark hf hg hp hHD hround hdeep
  have hband := signed_cut_in_original_annulus (v:=v) (j':=j') (hc':=hc') (ha:=ha) (haR:=haR)
    (H:=H) (old:=old) e hAcompact hO he hmark hcover hr (by linarith only [hr,h₂]) hj'
  have hseam : e.map '' bridgeOverlap pActual ⊆ OA := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : z∈Wr ∩ (ιR) ⁻¹' ((ιL) '' Wl) := hz
    rw [right_cut_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)] at hz'
    obtain ⟨p,hp,rfl⟩ := hz'
    exact hband p hp.1 hp.2
  have hfree₀ := hfree
  subst a
  exact exists_end_readout ref hr hsmall _ _ hD hU hDU hLW hLD σ Z ψ hm
    hfree₀ Φ hΦ e he hbW hOA hO hOU hseam η hη hv J hW hy hx hfixed path
    hμ hmicro hguard hσ hWD hrange

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.marked_end_attachment,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.MarkedEndOutput.retained] do
   for ax in ←Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
