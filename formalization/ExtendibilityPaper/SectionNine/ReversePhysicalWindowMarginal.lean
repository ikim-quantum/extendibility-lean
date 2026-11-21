import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedWindow
import ExtendibilityPaper.SectionNine.ReversePhysicalSeamMarginal
import ExtendibilityPaper.SectionNine.ReversePhysicalRetainedRay

/-! Restrict the actual glued host to the marked cut. Its image is the
full purification window with the chosen readout hole removed. -/
noncomputable section
set_option Elab.async false

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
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

include h₂ hj hj' agree opposite siteFree in
theorem marked_window_seam_marginal.{z} (aeq : a=8*r)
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
    {ann : Set O} (track : ∀p : Slab N a, -r≤p.2.val → p.2.val<r → e.map (rightCutPoint v j' p)∈ann)
    (positive : ∀z : N, ∀t∈Icc (0:ℝ) r, g.map (v.chart (j' z,inwardHalf t))∈g.map '' ret)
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
    ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis D hD)),
      Source.ptQ Z ψ=(H.restriction hD hU hDU).mapState σ →
      ∀ η : old.RegionState OW, IsConsistentOn old data OW r hrR η →
        (old.restriction hOA).mapState η=(FiniteEmbeddedWitness.toSource old hO hU hOU).mapState σ →
      SeamMarginal hD Z ψ old η (e.map '' (original g.boundary a '' ret)) (e.map '' visibleRegion g.boundary a)
        ann (D \ interior hole.image) := by
  let := (A).chartedSpace
  let := (A).isManifold
  let J := outerWindowPoints f.boundary mk a (2*r)
  let VR := visibleRegion g.boundary a
  let VL := visibleRegion f.boundary a
  let ret' := original g.boundary a '' ret
  let K := (eL).map '' (VL∪J) ∪ (eR).map '' ret'
  have whole := marked_cap_entire_window.{_,_,_,_,_,_,_,_,z,_} (d:=d) (M:=M) (S:=S) (M':=M') (S':=S') (N:=N)
    (f:=f) (g:=g) (n:=n) (n':=n') (R:=R) (r:=r) (a:=a) (P:=P) (Z:=Z) (b:=b) (fixed:=fixed)
    (O:=O) (U:=U) (D:=D) (OW:=OW) (OA:=OA) (micro:=micro) (hR:=hR) (hL₀:=hL₀) hr hsmall ha haR h₂
    u v hc hc' j j' hj hj' agree opposite H siteFree old hU hD hDU σ aeq ref cutBody hole center L₀ cap cut ret hret hmat hrmark hf hg hp hHD
    hround hdeep e he hbW hOA hO hOU hAcompact hmark hcover hLW hLD hW hWD hWindow mk haway hpt hnorm hVR
    path hμ hmicro bufferL bufferR hguard hσ
  dsimp only at whole
  rcases whole with ⟨hJ,hfreeJ,Φ,hΦ⟩
  let place := enlargedCap pActual J hJ
  have hfree' := enlargedCap_free pActual hfree hfreeJ
  have hPos : place.C⊆place.eR.map '' ret' := positive_half_in_retained u v hc hc' j j' hj hj' ha haR agree opposite
    hret hg hrmark (show r<R by linarith) positive
  have hband : e.map '' bridgeOverlap place⊆ann := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : z∈Wr ∩ (ιR) ⁻¹' ((ιL) '' Wl) := hz
    rw [right_cut_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith)] at hz'
    obtain ⟨p,hp,rfl⟩ := hz'
    exact track p hp.1 hp.2
  have imL : (sL).map '' VL=range f.map := by
    change _ '' (range (original f.boundary a))=_
    rw [←range_comp]
    exact congrArg range (funext ((pointOfCollar u hc (ha.trans haR)).completedMap_original a))
  have imR : (sR).map '' ret'=g.map '' ret := by
    change _ '' (original g.boundary a '' ret)=_
    rw [image_image]
    exact congrArg (fun h : M'→Ambient d => h '' ret) (funext ((pointOfCollar v hc' (ha.trans haR)).completedMap_original a))
  have imJ : (sL).map '' J=D \ closedBall center L₀ := by
    rw [hWindow]
    exact outerWindow_image (pointOfCollar u hc (ha.trans haR)) mk center L₀ (by linarith) h₂.le hpt hnorm
  have im : (sG).map '' K=D \ interior hole.image := by
    have core : closedBall center L₀⊆D := hWindow ▸ closedBall_subset_ball (by linarith)
    have inc : cutBody.image⊆closedBall center L₀ := hdeep.trans ((ball_subset_ball (by linarith : L₀-R≤L₀)).trans ball_subset_closedBall)
    have ic := interior_mono hHD
    change (sG).map '' ((eL).map '' (VL∪J) ∪ (eR).map '' ret')=_
    rw [image_union,FiniteEmbeddedSourceNaturality.physical_image,FiniteEmbeddedSourceNaturality.physical_image,
      image_union,imL,imR,imJ,cap,hmat]
    ext x
    have a₁ : x∈interior hole.image → x∈interior cutBody.image := fun hx => ic hx
    have a₂ : x∈interior cutBody.image → x∈cutBody.image := fun hx => interior_subset hx
    have a₃ : x∈cutBody.image → x∈closedBall center L₀ := fun hx => inc hx
    have a₄ : x∈closedBall center L₀ → x∈D := fun hx => core hx
    simp only [mem_union,mem_sdiff]
    tauto
  intro Z _ _ ψ hm η hη vac
  have res := hΦ Z ψ hm η hη vac
  rw [←im]
  exact MarkedEndOutput.seam_marginal place e ret' (original_image_subset_visible a ret) hPos
    hfree' hbW hband η hD Z ψ hLW hLD Φ res

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.marked_window_seam_marginal do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
