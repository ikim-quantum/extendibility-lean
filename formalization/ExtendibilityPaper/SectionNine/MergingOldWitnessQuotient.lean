import ExtendibilityPaper.SectionNine.MergingOldWitnessHost

/-! # The glued working source over the enlarged physical quotient

The glued working source of the bridge quotient `Q` and the old host is, on
its original points, the enlarged quotient `Q'` over physical positions: the
homeomorphism of the two quotients intertwines the physical map of the spin
source with `Q'.phys`. A subset of `Q'` therefore gives a visible region of
the glued working source with the same physical image, embedded as soon as
`Q'.phys` is injective on the subset.

In the physical merging recipe the buffered retained region of the host ball
is such an embedded visible region. It uses the tube sheet wherever the tube
is present. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ImmersedRegion WorkingCollar
  ImmersedConstraints TameParameterSpace TameStateFamily SectionEight

variable {d : ℕ} [NeZero d] {O : Bool → SmoothDiskEmbedding d} {o : Ambient d} {L R δ : ℝ}

set_option quotPrecheck false

section Quotient
variable {T S K Wn D : Set (Ambient d)} {r : ℝ} (Q : Overlap T S K Wn D r)
  (Q' : Overlap T (S ∪ oldHost O o L) K Wn D r) (AQ : AtlasData Q.phys)
  (P : Placement O o L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O o L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O o L)}) (H : AmbientSpinSystem (Ambient d))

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

/-- **The glued working source is the enlarged quotient over physical
positions.** The homeomorphism `Φ` of the Section 8 quotient onto `Q'`
intertwines the spin-source map on original points with `Q'.phys`, sends the
tube sheet to the tube sheet and the old host into the annulus sheet. Every
subset of `Q'` is a visible region with the same image, embedded when
`Q'.phys` is injective on it. -/
theorem gluedSource_overlap (glue : IsExteriorGluing Q Q' (⋃ j, frontier (O j).image)) :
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
    ∀ {τ a : ℝ} {n : AQ.immersedRegion.UnitNormal} (u : AQ.immersedRegion.InnerNormalCollar n τ)
      (hc : AQ.immersedRegion.CurvatureBound n τ) {n' : A.immersedRegion.UnitNormal}
      (v : A.immersedRegion.InnerNormalCollar n' τ) (hc' : A.immersedRegion.CurvatureBound n' τ)
      (ha : 0 < a) (haτ : a < τ),
      letI := (At[E,u,hc,v,hc',ha,haτ]).chartedSpace
      ∃ Φ : Glued (boundaryMark (f:=AQ.immersedRegion) (E.seamMark P))
          (boundaryMark (f:=A.immersedRegion) (hostMark P A edge)) ≃ₜ Q'.Bridge,
        (∀ x, (sG[E,u,hc,v,hc',ha,haτ]).map (original Bd[E,u,hc,v,hc',ha,haτ] a x)=Q'.phys (Φ x)) ∧
        (∀ x, Φ (Glued.left _ _ (Q.tubePoint x))=Q'.tubePoint x) ∧
        (∀ y, Φ (Glued.right _ _ y) ∈ range Q'.annulusPoint) ∧
        ∀ Mq : Set Q'.Bridge,
          original Bd[E,u,hc,v,hc',ha,haτ] a '' (Φ ⁻¹' Mq) ⊆
            visibleRegion Bd[E,u,hc,v,hc',ha,haτ] a ∧
          (sG[E,u,hc,v,hc',ha,haτ]).map '' (original Bd[E,u,hc,v,hc',ha,haτ] a '' (Φ ⁻¹' Mq))=
            Q'.phys '' Mq ∧
          (InjOn Q'.phys Mq → InjOn (sG[E,u,hc,v,hc',ha,haτ]).map
            (original Bd[E,u,hc,v,hc',ha,haτ] a '' (Φ ⁻¹' Mq))) := by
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
  intro E onSheet τ a n u hc n' v hc' ha haτ
  letI := (At[E,u,hc,v,hc',ha,haτ]).chartedSpace
  obtain ⟨Φ,_,_,ht,han,hphys⟩ := glued_homeomorph_overlap Q Q' glue AQ P A edge E onSheet
  have pos (x : Glued (boundaryMark (f:=AQ.immersedRegion) (E.seamMark P))
      (boundaryMark (f:=A.immersedRegion) (hostMark P A edge))) :
      (sG[E,u,hc,v,hc',ha,haτ]).map (original Bd[E,u,hc,v,hc',ha,haτ] a x)=Q'.phys (Φ x) :=
    (SectionEight.glued_extendedMap_original u v hc hc' (E.seamMark P) (hostMark P A edge)
      (E.seamMark_isOpenEmbedding P) (hostMark_isOpenEmbedding P A edge) ha haτ
      (agree_marks P A edge E) opp[E,u,v,ha,haτ] x).trans (hphys x).symm
  refine ⟨Φ,pos,ht,han,fun Mq => ⟨?_,?_,?_⟩⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · ext p
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨Φ x,hx,(pos x).symm⟩
    · rintro ⟨q,hq,rfl⟩
      refine ⟨_,⟨Φ.symm q,?_,rfl⟩,?_⟩
      · change Φ (Φ.symm q) ∈ Mq
        rw [Φ.apply_symm_apply]
        exact hq
      · rw [pos,Φ.apply_symm_apply]
  · rintro inj _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [pos,pos] at he
    rw [Φ.injective (inj hx hy he)]

end Quotient

section Retained
open InnerCap Geometry.RoundBall
variable (F : SmoothDiskEmbedding d) (i : Fin d) (ν : F.toImmersedRegion.UnitNormal)
  {s b w a : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (O I : Bool → SmoothDiskEmbedding d) {Rm : Set (Ambient d)} {r : ℝ}
  (Q : Overlap (roundedTubeBody F i ν hs tube b w) (⋃ j,(O j).image \ interior (I j).image)
    (⋃ j,windowCore F i ν hs tube j b) (⋃ j,faceWindow F i ν hs tube j b) Rm r)
  (AQ : AtlasData Q.phys) (P : Placement O o L R δ)
  (A : AtlasData (Subtype.val : ↥(oldHost O o L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O o L)}) (H : AmbientSpinSystem (Ambient d))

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

/-- **The retained region in the glued working source.** In the physical
merging recipe with the old host `closedBall o L` minus the two open disks,
the buffered retained region `closedBall o L \ thickening (a/2) Γ` is the
image of a visible region of the glued working source on which the physical
map is injective. The region uses the tube sheet at every point of the tube,
and contains the `a/4`-buffer of `B`, `C` and the exterior inside the ball. -/
theorem retained_sheet_region (sheet : HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q) :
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
    ∀ {τ η : ℝ} {n : AQ.immersedRegion.UnitNormal} (u : AQ.immersedRegion.InnerNormalCollar n τ)
      (hc : AQ.immersedRegion.CurvatureBound n τ) {n' : A.immersedRegion.UnitNormal}
      (v : A.immersedRegion.InnerNormalCollar n' τ) (hc' : A.immersedRegion.CurvatureBound n' τ)
      (hη : 0 < η) (hητ : η < τ),
      letI := (At[E,u,hc,v,hc',hη,hητ]).chartedSpace
      ∃ MX : Set (Completion Bd[E,u,hc,v,hc',hη,hητ] η),
        MX ⊆ visibleRegion Bd[E,u,hc,v,hc',hη,hητ] η ∧
        InjOn (sG[E,u,hc,v,hc',hη,hητ]).map MX ∧
        (sG[E,u,hc,v,hc',hη,hητ]).map '' MX=
          closedBall o L \ thickening (a/2) (F.boundaryMap '' band i) ∧
        (∀ (x : Ambient d), x ∈ closedBall o L \ thickening (a/2) (F.boundaryMap '' band i) →
          ∀ ht : x ∈ roundedTubeBody F i ν hs tube b w,
          original Bd[E,u,hc,v,hc',hη,hητ] η (Glued.left _ _ (Q.tubePoint ⟨x,ht⟩)) ∈ MX) ∧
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
  intro E onSheet τ η n u hc n' v hc' hη hητ
  letI := (At[E,u,hc,v,hc',hη,hητ]).chartedSpace
  obtain ⟨g,_,phys,pref,buf⟩ := retained_section_in_glued F i ν hs tube O I Q sheet AQ P A edge
    E onSheet
  obtain ⟨vis,inj,img⟩ := SectionEight.glued_section_region u v hc hc' (E.seamMark P)
    (hostMark P A edge) (E.seamMark_isOpenEmbedding P) (hostMark_isOpenEmbedding P A edge) hη hητ
    (agree_marks P A edge E) opp[E,u,v,hη,hητ] (fun x => g x) phys
  exact ⟨_,vis,inj,img,fun x hx ht => ⟨_,⟨⟨x,hx⟩,pref ⟨x,hx⟩ ht⟩,rfl⟩,buf⟩

end Retained
end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.gluedSource_overlap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.retained_sheet_region] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
