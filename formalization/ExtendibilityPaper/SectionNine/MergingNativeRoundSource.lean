import ExtendibilityPaper.SectionNine.MergingNativeRoundSourceHole
import ExtendibilityPaper.SectionNine.BridgeCappedDiskRecognition
import ExtendibilityPaper.SectionNine.BridgeManuscriptDeformingBridgesRoundRegion
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceRegion

/-!
# The round source of the native merging material, from its fillings

## General statements

* `presentationOfFillings`: an injective immersed region `j`, two disjoint
  smooth disks `hole false`, `hole true` whose interiors miss the range of
  `j`, whose frontiers are in the range of `j`, each in the interior of its
  union with the range, and a smooth disk `body` whose image is the union
  of the range of `j` and the two holes, form an unmarked
  `PuncturedPresentation`.
* `hasRoundChart_of_presentation`: an unmarked `PuncturedPresentation`
  gives `HasRoundChart`. The simultaneous placement
  `capped_pair_placement` of the body and the two holes moves them onto a
  round ball with two round holes.

## The native material of the merging bridge

* `exists_native_round_fillings`: under the hypotheses of
  `exists_native_injection`, the smooth injective immersion `g` of the
  native material `Q.Bridge` and the smooth disk fillings `hole j` of the
  two boundary spheres of its range over the outer spheres
  `frontier (O j).image`.
* `native_round_chart_of_body`: for these `g` and `hole`, any smooth disk
  whose image is `range g ∪ (hole false).image ∪ (hole true).image` gives
  `HasRoundChart (m+1) Q.Bridge` and the unmarked
  `PuncturedPresentation (m+1) Q.Bridge A.Boundary`.

**What is not proved here.** The smooth disk with image
`range g ∪ (hole false).image ∪ (hole true).image`, that is the filling of
the third boundary sphere of the range of `g` (the image of the merged
inner sphere of the material), is a hypothesis of
`native_round_chart_of_body`. It is the only remaining witness.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

section General
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- **The unmarked presentation from the three fillings.** -/
def presentationOfFillings (j : ImmersedRegion d M N) (inj : Injective j.map)
    (body : SmoothDiskEmbedding d) (hole : Bool → SmoothDiskEmbedding d)
    (union : body.image = range j.map ∪ (hole false).image ∪ (hole true).image)
    (apart : Disjoint (hole false).image (hole true).image)
    (off : ∀ i, Disjoint (range j.map) (interior (hole i).image))
    (edge : ∀ i, frontier (hole i).image ⊆ range j.map)
    (inside : ∀ i, (hole i).image ⊆ interior (range j.map ∪ (hole i).image)) :
    BridgeSpine.PuncturedPresentation d M N where
  j := j
  injective := inj
  body := body
  hole := hole
  inside i := by
    refine (inside i).trans (interior_mono ?_)
    rw [union]
    cases i
    · exact union_subset (subset_union_left.trans subset_union_left)
        (subset_union_right.trans subset_union_left)
    · exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  apart := apart
  occupied := by
    rw [union]
    ext y
    constructor
    · intro hy
      refine ⟨Or.inl (Or.inl hy),?_⟩
      rintro (h|h)
      · exact disjoint_left.mp (off false) hy h
      · exact disjoint_left.mp (off true) hy h
    · rintro ⟨(hy|hy)|hy,out⟩
      · exact hy
      · exact edge false ⟨subset_closure hy,fun h => out (Or.inl h)⟩
      · exact edge true ⟨subset_closure hy,fun h => out (Or.inr h)⟩

/-- **An unmarked presentation gives a round chart.** -/
theorem hasRoundChart_of_presentation (hd : 2 ≤ d) (P : BridgeSpine.PuncturedPresentation d M N) :
    BridgeSpine.HasRoundChart d M := by
  let e : Ambient d := RoundBall.e0 d
  have unit : ‖e‖ = 1 := RoundBall.norm_e0 d
  let c : Bool → Ambient d := fun i => bif i then (3/2 : ℝ) • e else -((3/2 : ℝ) • e)
  have cnorm : ∀ i, ‖c i‖ = 3/2 := by
    intro i
    cases i
    · change ‖-((3/2 : ℝ) • e)‖ = 3/2
      rw [norm_neg,norm_smul,unit]
      norm_num
    · change ‖(3/2 : ℝ) • e‖ = 3/2
      rw [norm_smul,unit]
      norm_num
  have cdist : dist (c false) (c true) = 3 := by
    change dist (-((3/2 : ℝ) • e)) ((3/2 : ℝ) • e) = 3
    have eq : -((3/2 : ℝ) • e) - (3/2 : ℝ) • e = (-3 : ℝ) • e := by
      rw [← neg_smul,← sub_smul]
      norm_num
    rw [dist_eq_norm,eq,norm_smul,unit]
    norm_num
  let D : BridgeSpine.RoundRegion d :=
    { center := 0
      radius := 3
      holeCenter := c
      holeRadius := fun _ => 1/2
      holeRadius_pos := fun _ => by norm_num
      inside := fun i => closedBall_subset_ball' (by
        rw [dist_zero_right,cnorm i]
        norm_num)
      apart := closedBall_disjoint_closedBall (by
        rw [cdist]
        norm_num) }
  let B' : SmoothDiskEmbedding d := SmoothDiskEmbedding.round (0 : Ambient d) 3 (by norm_num)
  let G : Bool → SmoothDiskEmbedding d := fun i =>
    SmoothDiskEmbedding.round (c i) (1/2) (by norm_num)
  have Bimage : B'.image = closedBall (0 : Ambient d) 3 := SmoothDiskEmbedding.round_image _ _ _
  have Gimage : ∀ i, (G i).image = closedBall (c i) (1/2) :=
    fun i => SmoothDiskEmbedding.round_image _ _ _
  have inside' : ∀ i, (G i).image ⊆ interior B'.image := by
    intro i
    rw [Gimage i,Bimage,interior_closedBall _ (by norm_num)]
    exact D.inside i
  have apart' : Disjoint (G false).image (G true).image := by
    rw [Gimage,Gimage]
    exact D.apart
  obtain ⟨A,body,holes⟩ := BridgeSpine.capped_pair_placement hd P.body B' P.hole G P.inside
    inside' P.apart apart'
  have sg : ContMDiff (𝓡∂ d) (𝓡 d) ∞ (A ∘ P.j.map) := A.contMDiff.comp P.j.map.contMDiff
  refine ⟨D,A ∘ P.j.map,sg,fun x => ?_,A.injective.comp P.injective,?_⟩
  · have undo : A.symm ∘ (A ∘ P.j.map) = P.j.map := funext fun y => A.symm_apply_apply _
    have eq := mfderiv_comp x (A.symm.contMDiff.mdifferentiableAt (by simp))
      (sg.mdifferentiableAt (by simp))
    rw [undo] at eq
    intro u v same
    apply P.j.differential_injective x
    rw [eq]
    exact congrArg (mfderiv 𝓘(ℝ,Ambient d) 𝓘(ℝ,Ambient d) A.symm ((A ∘ P.j.map) x)) same
  · have hint : ∀ i, A '' interior (P.hole i).image = ball (c i) (1/2) := by
      intro i
      have h := A.toHomeomorph.image_interior (P.hole i).image
      change A '' interior (P.hole i).image = interior (A '' (P.hole i).image) at h
      rw [h,holes i,Gimage i,interior_closedBall _ (by norm_num)]
    have injA : Injective (A : Ambient d → Ambient d) := A.injective
    rw [range_comp,P.occupied,image_sdiff injA,image_union,body,Bimage,hint,hint]
    rfl

end General

variable {m : ℕ} [NeZero m]

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding (m+1))
variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)

include H in
/-- **The injection of the native material of the merging bridge with the
smooth disk fillings of its two outer boundary spheres.** The hypotheses
are those of `exists_native_injection`. -/
theorem exists_native_round_fillings (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (shellBuf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    ∃ (g : Q.Bridge → Ambient (m+1)) (hole : Bool → SmoothDiskEmbedding (m+1)),
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      closedBall (0 : Ambient (m+1)) 1 ⊆ range g ∧
      Disjoint (hole false).image (hole true).image ∧
      (∀ j, Disjoint (range g) (interior (hole j).image)) ∧
      (∀ j, frontier (hole j).image =
        g '' {x | x ∈ range Q.annulusPoint ∧ Q.phys x ∈ frontier (O j).image}) ∧
      (∀ j, (hole j).image ⊆ interior (range g ∪ (hole j).image)) := by
  have hb := H.hb
  have nestedI : ∀ j, (I j).image ⊆ (O j).image := fun j =>
    (self_subset_thickening hb _).trans (shellBuf j)
  have inner : ∀ j, (I j).image ⊆ interior (O j).image := fun j =>
    (self_subset_thickening hb _).trans (interior_maximal (shellBuf j) isOpen_thickening)
  let pole₀ : RoundBall.Boundary (m+1) :=
    ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  obtain ⟨_,_,_,Dm',Ψ',_,_,_,_,_,_,chart⟩ :=
    exists_native_contact_chart F i ν hs tube H O I Q hb8 hc hρ small buf shellBuf apart image
      front (a := 1/2) (by norm_num) (by norm_num) pole₀
  exact chart.exists_round_fillings F i ν hs tube H O I Q (by norm_num) (by norm_num) hc hρ small
    image nestedI apart buf inner A

include H in
/-- **The round chart of the native material of the merging bridge, from
the filling of the third boundary sphere.** The immersion `g` and the two
holes are those of `exists_native_round_fillings`. A smooth disk whose
image is the union of the range of `g` and the two holes gives the round
chart and the unmarked presentation of `Q.Bridge`. This disk is the only
hypothesis which is not a hypothesis of `exists_native_injection`. -/
theorem native_round_chart_of_body (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (shellBuf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∃ (g : Q.Bridge → Ambient (m+1)) (hole : Bool → SmoothDiskEmbedding (m+1)),
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      closedBall (0 : Ambient (m+1)) 1 ⊆ range g ∧
      Disjoint (hole false).image (hole true).image ∧
      (∀ j, Disjoint (range g) (interior (hole j).image)) ∧
      (∀ j, frontier (hole j).image =
        g '' {x | x ∈ range Q.annulusPoint ∧ Q.phys x ∈ frontier (O j).image}) ∧
      ((∃ body : SmoothDiskEmbedding (m+1),
          body.image = range g ∪ (hole false).image ∪ (hole true).image) →
        BridgeSpine.HasRoundChart (m+1) Q.Bridge ∧
          Nonempty (BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary)) := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  obtain ⟨g,hole,sg,inj,regular,ball,holesApart,off,frontEq,inside⟩ :=
    exists_native_round_fillings F i ν hs tube H O I Q hb8 hc hρ small buf shellBuf apart image
      front A
  refine ⟨g,hole,sg,inj,regular,ball,holesApart,off,frontEq,?_⟩
  rintro ⟨body,union⟩
  let j : ImmersedRegion (m+1) Q.Bridge A.Boundary :=
    { boundary := A.smoothBoundary
      map := ⟨g,sg⟩
      differential_injective := regular }
  have edge : ∀ k, frontier (hole k).image ⊆ range g := fun k => by
    rw [frontEq k]
    exact image_subset_range _ _
  let P : BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary :=
    presentationOfFillings j inj body hole union holesApart off edge inside
  have hd : 2 ≤ m+1 := Nat.succ_le_succ (NeZero.one_le)
  exact ⟨hasRoundChart_of_presentation hd P,⟨P⟩⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.presentationOfFillings,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasRoundChart_of_presentation,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_round_fillings,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_round_chart_of_body] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_round_chart_of_body
