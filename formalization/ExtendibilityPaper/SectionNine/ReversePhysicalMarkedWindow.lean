import ExtendibilityPaper.SectionNine.ReversePhysicalEntireWindowEnd
import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedEndReadout
import ExtendibilityPaper.SectionNine.ReversePhysicalOuterWindow

/-! A marked cut with round surviving outer face produces the complete
single-cap channel and the entire finite-window purification readout. -/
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

theorem marked_cap_entire_window.{z} (aeq : a=8*r)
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
    (hWD : (workingSource H ref.base a ha.le haR).map '' w⊆closedBall center L₀)
    (hWindow : D=ball center (L₀+2*r)) (mk : RoundBall.Boundary d→S)
    (haway : ∀z,mk z∉range j)
    (hpt : ∀z,f.map (f.boundary.inclusion (mk z))=center+L₀ • z.val)
    (hnorm : ∀z,n.map (mk z)=z.val)
    (hVR : (sR).map '' visibleRegion g.boundary a⊆closedBall center L₀)
    {hR : 0<R} {hL₀ : 4*R≤L₀} (path : RoundTerminalPath ref center L₀ hR hL₀)
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (bufferL : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
    (bufferR : (pointOfCollar v hc' (ha.trans haR)).HasDataBuffer U a)
    (hguard : closedBall 0 path.guard.radius⊆U)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let J := outerWindowPoints f.boundary mk a (2*r)
    let VR := visibleRegion g.boundary a
    let VL := visibleRegion f.boundary a
    let O₀ := (eL).map '' J
    let K := (eL).map '' (VL∪J) ∪ (eR).map '' (original g.boundary a '' ret)
    ∃ (hJ : J⊆(pActual).cutL)
      (hfreeJ : Disjoint ((sG).regionSites O₀) ((sG).regionSites ((eR).map '' VR)))
      (Φ : QChannel ((sG).RegionBasis (pActual).B) ((sG).RegionBasis (pActual).B × (sG).RegionBasis (pActual).C)),
      ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis D hD)),
      Source.ptQ Z ψ=(H.restriction hD hU hDU).mapState σ →
      ∀ η : old.RegionState OW, IsConsistentOn old data OW r hrR η →
        (old.restriction hOA).mapState η=(FiniteEmbeddedWitness.toSource old hO hU hOU).mapState σ →
      MarkedEndOutput (enlargedCap pActual J hJ) (enlargedCap_free pActual hfree hfreeJ) K hD Z ψ hLW hLD
        ((e.pullback hbW).mapState η) Φ := by
  let := (A).chartedSpace
  let := (A).isManifold
  intro J VR VL O₀ K
  have hJ : J⊆(pActual).cutL := outerWindow_kept j mk haway _
  have hOimg : (sG).map '' O₀=D \ closedBall center L₀ := by
    change (sG).map '' ((eL).map '' J)=_
    rw [FiniteEmbeddedSourceNaturality.physical_image,hWindow]
    exact outerWindow_image (pointOfCollar u hc (ha.trans haR)) mk center L₀ (by linarith only [hL₀,hR]) h₂.le hpt hnorm
  have hfreeJ : Disjoint ((sG).regionSites O₀) ((sG).regionSites ((eR).map '' VR)) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂'
    have out := mem_image_of_mem (sG).map (((sG).mem_regionSites _ i).mp h₁)
    rw [hOimg] at out
    have inside := mem_image_of_mem (sG).map (((sG).mem_regionSites _ i).mp h₂')
    rw [FiniteEmbeddedSourceNaturality.physical_image] at inside
    exact out.2 (hVR inside)
  have hcore : closedBall center L₀⊆D := by
    rw [hWindow]
    exact closedBall_subset_ball (by linarith only [hr])
  have hscale := MainScales.reconstruction_bound hr (MainScales.constants_transport_bound hr hsmall)
  obtain ⟨Φ,hΦ⟩ := cap_gluing_retaining_outer_from_reference.{_,_,_,_,_,z,_} (d:=d) (r:=r) (R:=R) (a:=a) (micro:=micro) (U:=U)
    u v hc hc' j j' hj hj' ha haR agree opposite hr H h₂ siteFree (by linarith only [hscale,hr])
    hμ (MainScales.microscopic_bound (d:=d) (r:=r) (micro:=micro) hmicro) data (hσ.ofFiniteState R) bufferL bufferR
  refine ⟨hJ,hfreeJ,Φ,?_⟩
  intro Z _ _ ψ hm η hη hv
  obtain ⟨lift,hy,hx,hfixed,hrange⟩ := exists_exact_marked_cut_readout u v hc hc' j j' hj hj' ha haR agree opposite hr H
    ref.base (Region.collar ref (Region.basePoint ref)) cutBody hole center L₀ cap cut ret hret hmat hrmark hf hg hp hHD hround hdeep
  have hband := signed_cut_in_original_annulus (v:=v) (j':=j') (hc':=hc') (ha:=ha) (haR:=haR)
    (H:=H) (old:=old) e hAcompact hO he hmark hcover hr (by linarith only [hr,h₂]) hj'
  have hseam : e.map '' bridgeOverlap pActual ⊆ OA := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : z∈Wr ∩ (ιR) ⁻¹' ((ιL) '' Wl) := hz
    rw [right_cut_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)] at hz'
    obtain ⟨p,hp,rfl⟩ := hz'
    exact hband p hp.1 hp.2
  let placement := enlargedCap pActual J hJ
  have hCL : CL⊆(eL).map '' (VL∪J) := image_mono subset_union_left
  have hX : V₀⊆(eL).map '' (VL∪J)∪(eR).map '' VR := by
    rw [←(pActual).visible]
    exact union_subset_union hCL Subset.rfl
  have hleftO : O₀⊆(eL).map '' (VL∪J) := image_mono subset_union_right
  have hKeq : O₀∪(CL∪(eR).map '' (original g.boundary a '' ret))=K := by
    simp only [K,O₀,VL,image_union,Set.union_assoc,Set.union_comm,Set.union_left_comm]
  have hfree0 := enlargedCap_free pActual hfree hfreeJ
  have fixed := hΦ J hJ hfreeJ
  subst a
  rw [←hKeq]
  exact exists_entire_window_end_readout ref hr hsmall _ placement hD hU hDU hLW hLD σ Z ψ hm
    hfree0 Φ fixed e he hbW hOA hO hOU hseam η hη hv lift hW hy (hx.trans hX) (hfixed.trans hCL)
    path hμ hmicro hguard hσ isBounded_closedBall hcore hWD O₀ hleftO hOimg hrange
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.marked_cap_entire_window do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
     throwError "Unexpected axiom {ax}"
