import ExtendibilityPaper.SectionNine.ReversePhysicalCutBody
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference
import ExtendibilityPaper.Quantum.TameCoreReadout

/-! The actual Section 8 gluing turns the marked bridge parent and cap into
the visible annulus and its strict microscopic witness, with the entire
fixed collar on the preserved cap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.SectionEight Set Metric Topology ExtendibilityPaper.Geometry
open ImmersedRegion WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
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
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a : ℝ}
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
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r) (hra : r < a)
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
local notation "vW" => visibleRegion_subset_selectedWitnessRegion b a fixed (2*r)

include hr in
/-- For a marked cut, the full annular witness and the cap-protected collar
are derived in the actual singly glued source rather than postulated on
abstract tensor labels. -/
theorem exists_marked_cut_readout (p : Point b R) (F : ClosedFixedNormalCollar p fixed)
    (D H₀ : SmoothDiskEmbedding d) (center : Ambient d) (L₀ : ℝ)
    (cap : range f.map=closedBall center L₀ \ interior D.image)
    (cut : range (f.map ∘ (l))=range D.boundaryMap) (ret : Set M') (hret : IsCompact ret)
    (hmat : g.map '' ret=D.image \ interior H₀.image) (hrmark : range (k)⊆ret)
    (hf : Function.Injective f.map) (hg : InjOn g.map ret)
    (hp : range p.f.map⊆closedBall center L₀ \ interior H₀.image)
    (hround : ∀z∈fixed,dist (p.f.boundaryMap z) center=L₀)
    (hdeep : D.image⊆ball center (L₀-R)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ J : SheetLift (workingSource H p a ha.le haR) sG (selectedWitnessRegion b a fixed (2*r)),
      range J.lift⊆W₀ ∧ range (J.restrict vW).lift⊆V₀ ∧
      range ((J.restrict vW).restrict (original_image_subset_visible a F.region)).lift⊆CL := by
  let := (A).chartedSpace
  let := (A).isManifold
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  let := Glued.hausdorff l k hl hk
  let capMap : C(M,Ambient d) := ⟨f.map,f.map.contMDiff.continuous⟩
  let bridgeMap : C(M',Ambient d) := ⟨g.map,g.map.contMDiff.continuous⟩
  let pMap : C(P,Ambient d) := ⟨p.f.map,p.f.map.contMDiff.continuous⟩
  obtain ⟨i,hi,hcan,_,_⟩ := exists_cut_body_mark l k capMap bridgeMap agree D H₀ cap cut ret hret
    hmat hrmark hf hg pMap hp
  have hphys (x : P) : (pG).f.map (i x)=p.f.map x := hi x
  obtain ⟨J,hW,hJ,hV⟩ := exists_selected_lift_of_mark p pG i hphys H ha.le haR
    (by linarith : 0<2*r) fixed
  refine ⟨J,hW,hV,?_⟩
  rintro _ ⟨⟨_,⟨x,hx,rfl⟩⟩,rfl⟩
  obtain ⟨y,hy⟩ := hcan x (fun h => (Set.disjoint_left.mp (fixed_collar_outside_cut p F center L₀
     hround D.image hdeep)) (mem_image_of_mem _ hx) (interior_subset h))
  refine ⟨original f.boundary a y,⟨y,rfl⟩,?_⟩
  exact (embedding_parentPoint (B := B₀) f.boundary L (.inl y)).trans
    ((congrArg (original B₀ a) hy).trans (hJ x).symm)
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_marked_cut_readout do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
