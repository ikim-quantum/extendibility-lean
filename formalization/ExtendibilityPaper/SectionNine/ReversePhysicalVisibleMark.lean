import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedCut
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference
import ExtendibilityPaper.Quantum.TameCoreReadout

/-! The native visible annulus occupies exactly the cap and the retained
bridge occurrences in the singly glued source. -/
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
private theorem exact_cut_range {M M' Z N : Type*} (l : N ↪ M) (k : N ↪ M')
    (f : M → Ambient d) (g : M' → Ambient d) (p : Z → Ambient d) (i : Z → Glued l k)
    (ret : Set M') (D H : SmoothDiskEmbedding d) {c : Ambient d} {R : ℝ}
    (cap : range f=closedBall c R \ interior D.image)
    (mat : g '' ret=D.image \ interior H.image)
    (readout : range p=closedBall c R \ interior H.image)
    (hHD : H.image⊆D.image) (hDB : D.image⊆closedBall c R)
    (left : ∀x y, f y=p x → i x=Glued.left l k y)
    (right : ∀x y, y∈ret → g y=p x → i x=Glued.right l k y) :
    range i = range (Glued.left l k) ∪ Glued.right l k '' ret := by
  have e : range p=range f ∪ g '' ret := by
    rw [cap,mat,readout]
    ext z
    constructor
    · intro h
      by_cases hD : z∈interior D.image
      · exact Or.inr ⟨interior_subset hD,h.2⟩
      · exact Or.inl ⟨h.1,hD⟩
    · rintro (h|h)
      · exact ⟨h.1,fun h' => h.2 (interior_mono hHD h')⟩
      · exact ⟨hDB h.1,h.2⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rcases e.subset (mem_range_self z) with ⟨y,hy⟩|⟨y,hy,he⟩
    · exact Or.inl ⟨y,(left z y hy).symm⟩
    · exact Or.inr ⟨y,hy,(right z y hy he).symm⟩
  · rintro (⟨y,rfl⟩|⟨y,hy,rfl⟩)
    · obtain ⟨z,hz⟩ := e.symm.subset (Or.inl (mem_range_self y))
      exact ⟨z,left z y hz.symm⟩
    · obtain ⟨z,hz⟩ := e.symm.subset (Or.inr (mem_image_of_mem g hy))
      exact ⟨z,right z y hy hz.symm⟩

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
theorem exists_exact_marked_cut_readout (p : Point b R) (F : ClosedFixedNormalCollar p fixed)
    (D H₀ : SmoothDiskEmbedding d) (center : Ambient d) (L₀ : ℝ)
    (cap : range f.map=closedBall center L₀ \ interior D.image)
    (cut : range (f.map ∘ (l))=range D.boundaryMap) (ret : Set M') (hret : IsCompact ret)
    (hmat : g.map '' ret=D.image \ interior H₀.image) (hrmark : range (k)⊆ret)
    (hf : Function.Injective f.map) (hg : InjOn g.map ret)
    (hp : range p.f.map=closedBall center L₀ \ interior H₀.image)
    (hHD : H₀.image⊆D.image)
    (hround : ∀z∈fixed,dist (p.f.boundaryMap z) center=L₀)
    (hdeep : D.image⊆ball center (L₀-R)) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    ∃ J : SheetLift (workingSource H p a ha.le haR) sG (selectedWitnessRegion b a fixed (2*r)),
      range J.lift⊆W₀ ∧ range (J.restrict vW).lift⊆V₀ ∧
      range ((J.restrict vW).restrict (original_image_subset_visible a F.region)).lift⊆CL ∧
      range (J.restrict vW).lift = CL ∪ (eR).map '' (original g.boundary a '' ret) := by
  let := (A).chartedSpace
  let := (A).isManifold
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  let := Glued.hausdorff l k hl hk
  let capMap : C(M,Ambient d) := ⟨f.map,f.map.contMDiff.continuous⟩
  let bridgeMap : C(M',Ambient d) := ⟨g.map,g.map.contMDiff.continuous⟩
  let pMap : C(P,Ambient d) := ⟨p.f.map,p.f.map.contMDiff.continuous⟩
  obtain ⟨i,hi,hcan,hleft,hright⟩ := exists_cut_body_mark l k capMap bridgeMap agree D H₀ cap cut ret hret
    hmat hrmark hf hg pMap hp.subset
  have hphys (x : P) : (pG).f.map (i x)=p.f.map x := hi x
  obtain ⟨J,hW,hJ,hV⟩ := exists_selected_lift_of_mark p pG i hphys H ha.le haR
    (by linarith : 0<2*r) fixed
  have hDB : D.image⊆closedBall center L₀ := fun z hz =>
    mem_closedBall.mpr (le_of_lt ((mem_ball.mp (hdeep hz)).trans (by linarith)))
  have hRange := exact_cut_range l k capMap bridgeMap pMap i ret D H₀ cap hmat hp hHD hDB hleft hright
  refine ⟨J,hW,hV,?_,?_⟩
  · rintro _ ⟨⟨_,⟨x,hx,rfl⟩⟩,rfl⟩
    obtain ⟨y,hy⟩ := hcan x (fun h => (Set.disjoint_left.mp (fixed_collar_outside_cut p F center L₀
       hround D.image hdeep)) (mem_image_of_mem _ hx) (interior_subset h))
    refine ⟨original f.boundary a y,⟨y,rfl⟩,?_⟩
    exact (embedding_parentPoint (B := B₀) f.boundary L (.inl y)).trans
      ((congrArg (original B₀ a) hy).trans (hJ x).symm)
  · have leftEq (y : M) : (eL).map (original f.boundary a y)=original B₀ a (Glued.left l k y) :=
      embedding_parentPoint (B:=B₀) f.boundary L (.inl y)
    have rightEq (y : M') : (eR).map (original g.boundary a y)=original B₀ a (Glued.right l k y) :=
      embedding_parentPoint (B:=B₀) g.boundary T (.inl y)
    ext z
    constructor
    · rintro ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩
      rcases hRange.subset (mem_range_self x) with ⟨y,hy⟩|⟨y,hy,he⟩
      · exact Or.inl ⟨_,⟨y,rfl⟩,(leftEq y).trans ((congrArg (original B₀ a) hy).trans (hJ x).symm)⟩
      · exact Or.inr ⟨_,⟨y,hy,rfl⟩,(rightEq y).trans ((congrArg (original B₀ a) he).trans (hJ x).symm)⟩
    · rintro (⟨_,⟨y,rfl⟩,rfl⟩|⟨_,⟨y,hy,rfl⟩,rfl⟩)
      · obtain ⟨x,hx⟩ := hRange.symm.subset (Or.inl (mem_range_self y))
        exact ⟨⟨_,⟨x,rfl⟩⟩,(hJ x).trans ((congrArg (original B₀ a) hx).trans (leftEq y).symm)⟩
      · obtain ⟨x,hx⟩ := hRange.symm.subset (Or.inr (mem_image_of_mem _ hy))
        exact ⟨⟨_,⟨x,rfl⟩⟩,(hJ x).trans ((congrArg (original B₀ a) hx).trans (rightEq y).symm)⟩
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_exact_marked_cut_readout do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
