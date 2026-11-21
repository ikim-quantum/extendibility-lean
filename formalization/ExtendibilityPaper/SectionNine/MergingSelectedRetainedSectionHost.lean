import ExtendibilityPaper.SectionNine.MergingSelectedRetainedSection
import ExtendibilityPaper.SectionNine.MergingOldWitnessQuotient

/-! # The retained working section of the physical bridge and the old host

In the physical merging recipe, the buffered retained region of the host
ball `closedBall o L \ thickening (a/2) Γ` has a continuous section of the
glued working source of the bridge quotient and the old host. The section
is the working section of the retained geometric section: it is an
embedding of the quotient, uses the tube sheet at every point of the tube,
and hence takes values in the visible bridge parent over `C` as soon as `C`
lies in the tube.

All section hypotheses of the channel assembly are stated on one placement:
the selected gluing placement with the old host on the left and the bridge
on the right. On that same placement the visible bridge parent maps into
the support, both seam registers map into the input, and the selected
witness of the old host with its outer sphere fixed is embedded in the
closed host ball. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ImmersedRegion WorkingCollar
  ImmersedConstraints TameParameterSpace TameStateFamily SectionEight InnerCap Geometry.RoundBall

variable {d : ℕ} [NeZero d] {o : Ambient d} {L R δ : ℝ}
  (F : SmoothDiskEmbedding d) (i : Fin d) (ν : F.toImmersedRegion.UnitNormal)
  {s b w a : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (O I : Bool → SmoothDiskEmbedding d) {Rm : Set (Ambient d)} {ρ : ℝ}
  (Q : Overlap (roundedTubeBody F i ν hs tube b w) (⋃ j,(O j).image \ interior (I j).image)
    (⋃ j,windowCore F i ν hs tube j b) (⋃ j,faceWindow F i ν hs tube j b) Rm ρ)
  (AQ : AtlasData Q.phys) (P : Placement O o L R δ)
  (A : AtlasData (Subtype.val : ↥(oldHost O o L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O o L)}) (H : AmbientSpinSystem (Ambient d))

set_option quotPrecheck false
local notation "opp[" e "," x0 "," x1 "," x3 "," x4 "]" =>
  opposite_marks P A edge e x0 (LT.lt.trans x3 x4) x1 (LT.lt.trans x3 x4)
local notation "At[" e "," x0 "," y0 "," x1 "," x2 "," x3 "," x4 "]" =>
  SectionEight.immersedGluedAtlas x0 x1 y0 x2 (EndLabels.seamMark e P) (hostMark P A edge)
    (EndLabels.seamMark_isOpenEmbedding e P) (hostMark_isOpenEmbedding P A edge) x3 x4
    (agree_marks P A edge e) opp[e,x0,x1,x3,x4]
local notation "Bd[" e "," x0 "," y0 "," x1 "," x2 "," x3 "," x4 "]" => ImmersedRegion.boundary
  (SectionEight.parametrizedGluedRegion x0 x1 y0 x2 (EndLabels.seamMark e P) (hostMark P A edge)
    (EndLabels.seamMark_isOpenEmbedding e P) (hostMark_isOpenEmbedding P A edge) x3 x4
    (agree_marks P A edge e) opp[e,x0,x1,x3,x4])
local notation "sG[" e "," x0 "," y0 "," x1 "," x2 "," x3 "," x4 "]" =>
  SectionEight.gluedWorkingSource x0 x1 y0 x2 (EndLabels.seamMark e P) (hostMark P A edge)
    (EndLabels.seamMark_isOpenEmbedding e P) (hostMark_isOpenEmbedding P A edge) x3 x4
    (agree_marks P A edge e) opp[e,x0,x1,x3,x4] H
local notation "ws[" e "," x0 "," y0 "," x1 "," x2 "," x3 "," x4 "]" =>
  SectionEight.workingSection x0 x1 y0 x2 (EndLabels.seamMark e P) (hostMark P A edge)
    (EndLabels.seamMark_isOpenEmbedding e P) (hostMark_isOpenEmbedding P A edge) x3 x4
    (agree_marks P A edge e) opp[e,x0,x1,x3,x4]

/-- **The retained working section on the swapped selected placement.**
Hypotheses: the buffered retained sheet of the bridge quotient `Q`, the
inclusion of `C` in the tube, a buffer `β ≥ r` of the two spheres `∂(O j)`
inside `input`, the bridge inside `support`, end labels on the annulus
sheet, and collars of both parents at one radius `τ ≤ R`. The fixed labels
`KL`, `KR` avoid the seam, and `KR` contains the outer sphere of the host.

Conclusion, with `place` the selected placement with the old host on the
left and the bridge on the right: a continuous section `sec` of the glued
quotient over `closedBall o L \ thickening (a/2) Γ` which is an embedding
and uses the tube sheet over the tube, whose working section

* is a right inverse of the spin-source map,
* has visible range,
* takes values in the visible bridge parent over `C`,

and on the same placement

* the visible bridge parent maps into `support`,
* both seam registers map into `input`,
* the selected witness of the old host is embedded with image in the
  closed host ball,

together with the `a/4`-buffer of `B`, `C` and the exterior inside the
domain of the section. -/
theorem retained_working_section (sheet : HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q)
    (hC : (configuration F i a).C ⊆ roundedTubeBody F i ν hs tube b w)
    {input support : Set (Ambient d)} {β : ℝ}
    (buffer : ∀ side, cthickening β (frontier (O side).image) ⊆ input)
    (inside : range Q.phys ⊆ support) :
    letI := AQ.chartedSpace
    letI := AQ.boundaryChartedSpace
    letI := AQ.isManifold
    letI := AQ.boundary_isManifold
    letI := AQ.compactSpace_boundary
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ (E : EndLabels AQ.immersedRegion O), (∀ j x, (E.lab j x).val ∈ range Q.annulusPoint) →
    ∀ {τ η r : ℝ} {n : AQ.immersedRegion.UnitNormal} (u : AQ.immersedRegion.InnerNormalCollar n τ)
      (hc : AQ.immersedRegion.CurvatureBound n τ) {n' : A.immersedRegion.UnitNormal}
      (v : A.immersedRegion.InnerNormalCollar n' τ) (hc' : A.immersedRegion.CurvatureBound n' τ)
      (hη : 0 < η) (hητ : η < τ) (hr : 0 < r) (h2 : 2*r < η), r ≤ β → τ ≤ R →
    ∀ (KL : Set AQ.Boundary) (KR : Set A.Boundary) (hL : ∀ z, E.seamMark P z ∉ KL)
      (hR : ∀ z, hostMark P A edge z ∉ KR), range (outerLabel P A edge) ⊆ KR →
      letI := (At[E,u,hc,v,hc',hη,hητ]).chartedSpace
      letI := (At[E,u,hc,v,hc',hη,hητ]).isManifold
      let source := sG[E,u,hc,v,hc',hη,hητ]
      let hostSource := workingSource H (pointOfCollar v hc' (hη.trans hητ)) η hη.le hητ
      let place := (actualSelectedBoundaryPlacement u v hc hc' (E.seamMark P) (hostMark P A edge)
        (E.seamMark_isOpenEmbedding P) (hostMark_isOpenEmbedding P A edge) hη hητ
        (agree_marks P A edge E) opp[E,u,v,hη,hητ] hr H KL KR h2 hL hR).swap
      ∃ sec : C(↥(closedBall o L \ thickening (a/2) (F.boundaryMap '' band i)),
          Glued (boundaryMark (f:=AQ.immersedRegion) (E.seamMark P))
            (boundaryMark (f:=A.immersedRegion) (hostMark P A edge))),
        IsEmbedding sec ∧
        (∀ (x : ↥(closedBall o L \ thickening (a/2) (F.boundaryMap '' band i)))
          (ht : x.val ∈ roundedTubeBody F i ν hs tube b w),
          sec x=Glued.left _ _ (Q.tubePoint ⟨x.val,ht⟩)) ∧
        (∀ x, source.map (ws[E,u,hc,v,hc',hη,hητ] sec x)=x.val) ∧
        range (ws[E,u,hc,v,hc',hη,hητ] sec) ⊆ visibleRegion Bd[E,u,hc,v,hc',hη,hητ] η ∧
        (∀ x : ↥(closedBall o L \ thickening (a/2) (F.boundaryMap '' band i)),
          x.val ∈ (configuration F i a).C → ws[E,u,hc,v,hc',hη,hητ] sec x ∈
            place.eR.map '' visibleRegion AQ.immersedRegion.boundary η) ∧
        source.map '' (place.eR.map '' visibleRegion AQ.immersedRegion.boundary η) ⊆ support ∧
        source.map '' place.B ⊆ input ∧ source.map '' place.C ⊆ input ∧
        InjOn hostSource.map (selectedWitnessRegion A.immersedRegion.boundary η KR (2*r)) ∧
        hostSource.map '' selectedWitnessRegion A.immersedRegion.boundary η KR (2*r) ⊆
          closedBall o L ∧
        closedBall o L ∩ cthickening (a/4) ((configuration F i a).B ∪ (configuration F i a).C ∪
          (closedBall o L \ (configuration F i a).support)) ⊆
            closedBall o L \ thickening (a/2) (F.boundaryMap '' band i) := by
  letI := AQ.chartedSpace
  letI := AQ.boundaryChartedSpace
  letI := AQ.isManifold
  letI := AQ.boundary_isManifold
  letI := AQ.compactSpace_boundary
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro E onSheet τ η r n u hc n' v hc' hη hητ hr h2 fit hτR KL KR hL hR hKR
  letI := (At[E,u,hc,v,hc',hη,hητ]).chartedSpace
  letI := (At[E,u,hc,v,hc',hη,hητ]).isManifold
  intro source hostSource place
  obtain ⟨g,emb,phys,pref,buf⟩ := retained_section_in_glued F i ν hs tube O I Q sheet AQ P A edge
    E onSheet
  have marked (x : Bool × RoundBall.Boundary d) :
      ∃ side, AQ.immersedRegion.boundaryMap (E.seamMark P x) ∈ frontier (O side).image := by
    refine ⟨x.1,?_⟩
    rw [EndLabels.seamMark_apply,E.mark]
    exact boundaryMap_mem_frontier (O x.1) x.2
  have onBridge (x : ↥(closedBall o L \ thickening (a/2) (F.boundaryMap '' band i)))
      (hx : x.val ∈ (configuration F i a).C) : g x ∈ range (Glued.left
        (boundaryMark (f:=AQ.immersedRegion) (E.seamMark P))
        (boundaryMark (f:=A.immersedRegion) (hostMark P A edge))) :=
    ⟨_,(pref x (hC hx)).symm⟩
  have insideF : range AQ.immersedRegion.map ⊆ support := inside
  obtain ⟨right,vis,core,bridge,inB,inC⟩ := SectionEight.selected_working_section u v hc hc'
    (E.seamMark P) (hostMark P A edge) (E.seamMark_isOpenEmbedding P)
    (hostMark_isOpenEmbedding P A edge) hη hητ (agree_marks P A edge E) opp[E,u,v,hη,hητ] H hr h2
    KL KR hL hR g phys onBridge marked buffer fit insideF
  exact ⟨g,emb,pref,right,vis,core,bridge,inB,inC,
    (hostSource_injective P A edge H v hc' hη hητ hτR).injOn,
    (hostSource_image_selected_subset P A edge H v hc' hη hητ hτR KR hKR (2*r)).trans
      inter_subset_right,buf⟩

end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.retained_working_section] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
