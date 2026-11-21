import ExtendibilityPaper.SectionNine.MergingNativeRoundSource
import ExtendibilityPaper.SectionNine.BridgeUnmarkedInterior

/-!
# The third boundary sphere of the injection of the native merging material

The range of the injection `g` of `exists_native_round_fillings` has three
boundary spheres. Two of them are the frontiers of the two holes. The third
is

`frontier (range g) \ (frontier (hole false).image ∪ frontier (hole true).image)`.

## General statements

* `compact_subset_disk`: a compact set whose frontier is in a smooth disk
  is in the disk.
* `isPreconnected_interior_disk`: the interior of a smooth disk is
  preconnected.
* `disk_eq_of_frontier`: a smooth disk is equal to a compact set with
  nonempty interior which has the same frontier.
* `frontier_union_holes`: the frontier of a closed set with two filled
  holes.

## The native material

* `native_round_chart_of_third_sphere`: for the injection `g` and the two
  holes of `exists_native_round_fillings`, any smooth disk whose frontier
  is the third boundary sphere gives `HasRoundChart (m+1) Q.Bridge` and the
  unmarked `PuncturedPresentation (m+1) Q.Bridge A.Boundary`.

**What is not proved here.** The smooth disk filling of the third boundary
sphere is a hypothesis. It is the only remaining witness.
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
variable {d : ℕ} [NeZero d]

/-- A compact set whose frontier is in a smooth disk is in the disk. -/
theorem compact_subset_disk (hd : 2 ≤ d) (D : SmoothDiskEmbedding d) {W : Set (Ambient d)}
    (cW : IsCompact W) (face : frontier W ⊆ D.image) : W ⊆ D.image := by
  have co := BridgeSpine.open_complement_disk_preconnected hd D isOpen_univ isPreconnected_univ
    (subset_univ _)
  have conn : IsPreconnected (D.imageᶜ) := by
    have eq : (univ : Set (Ambient d)) \ D.image = D.imageᶜ := by
      ext x
      simp
    rw [← eq]
    exact co
  have cover : D.imageᶜ ⊆ interior W ∪ Wᶜ := by
    intro x hx
    by_cases hw : x ∈ W
    · left
      by_contra out
      exact hx (face ⟨subset_closure hw,out⟩)
    · exact Or.inr hw
  rcases conn.subset_or_subset isOpen_interior cW.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) cover with all|out
  · have full : D.image ∪ W = univ := eq_univ_of_forall (fun x => by
      by_cases inside : x ∈ D.image
      · exact Or.inl inside
      · exact Or.inr (interior_subset (all inside)))
    have bounded : IsCompact (univ : Set (Ambient d)) := full ▸ D.isCompact_image.union cW
    exact ((not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (Ambient d)))
      (isCompact_univ_iff.mp bounded)).elim
  · intro x hx
    by_contra h
    exact out h hx

/-- The interior of a smooth disk is preconnected. -/
theorem isPreconnected_interior_disk (D : SmoothDiskEmbedding d) :
    IsPreconnected (interior D.image) := by
  let S : Set (RoundBall.Source d) := Subtype.val ⁻¹' ball (0 : Ambient d) 1
  have connS : IsPreconnected S := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,
      inter_eq_right.mpr ball_subset_closedBall]
    exact (convex_ball _ _).isPreconnected
  have eq : interior D.image = D.map '' S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := interior_subset hy
      refine ⟨x,?_,rfl⟩
      have le : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
      change x.val ∈ ball (0 : Ambient d) 1
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne le (fun one => ?_)
      have onF : D.map x ∈ frontier D.image := by
        rw [← D.boundaryMap_range_eq_frontier]
        exact ⟨⟨x.val,mem_sphere_zero_iff_norm.mpr one⟩,rfl⟩
      exact onF.2 hy
    · rintro ⟨x,hx,rfl⟩
      have lt : ‖x.val‖ < 1 := mem_ball_zero_iff.mp hx
      by_contra out
      have onF : D.map x ∈ frontier D.image := ⟨subset_closure (mem_range_self x),out⟩
      rw [← D.boundaryMap_range_eq_frontier] at onF
      obtain ⟨n,eq⟩ := onF
      have same : RoundBall.boundaryInclusion d n = x := D.injective eq
      have one : ‖(RoundBall.boundaryInclusion d n).val‖ = 1 :=
        mem_sphere_zero_iff_norm.mp n.property
      rw [same] at one
      linarith
  rw [eq]
  exact connS.image _ D.map.contMDiff.continuous.continuousOn

/-- **A smooth disk is determined by its frontier.** A compact set with
nonempty interior and the frontier of a smooth disk is the disk. -/
theorem disk_eq_of_frontier (hd : 2 ≤ d) (D : SmoothDiskEmbedding d) {W : Set (Ambient d)}
    (cW : IsCompact W) (ne : (interior W).Nonempty) (front : frontier D.image = frontier W) :
    D.image = W := by
  have sub : W ⊆ D.image := compact_subset_disk hd D cW
    (front ▸ D.isClosed_image.frontier_subset)
  have cover : interior D.image ⊆ interior W ∪ Wᶜ := by
    intro y hy
    by_cases hw : y ∈ W
    · left
      by_contra out
      have onF : y ∈ frontier W := ⟨subset_closure hw,out⟩
      rw [← front] at onF
      exact onF.2 hy
    · exact Or.inr hw
  rcases (isPreconnected_interior_disk D).subset_or_subset isOpen_interior
    cW.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) cover with all|none
  · apply Subset.antisymm _ sub
    rw [← D.closure_interior_image]
    exact closure_minimal (all.trans interior_subset) cW.isClosed
  · obtain ⟨y,hy⟩ := ne
    exact (none (interior_mono sub hy) (interior_subset hy)).elim

omit [NeZero d] in
/-- The frontier of a closed set with two filled holes. -/
theorem frontier_union_holes {R : Set (Ambient d)} {Hl : Bool → Set (Ambient d)}
    (cR : IsClosed R) (cH : ∀ k, IsClosed (Hl k))
    (off : ∀ k, Disjoint R (interior (Hl k)))
    (inside : ∀ k, Hl k ⊆ interior (R ∪ Hl k)) :
    frontier (R ∪ Hl false ∪ Hl true) = frontier R \ (frontier (Hl false) ∪ frontier (Hl true)) := by
  have cW : IsClosed (R ∪ Hl false ∪ Hl true) := (cR.union (cH false)).union (cH true)
  have subW : ∀ k, R ∪ Hl k ⊆ R ∪ Hl false ∪ Hl true := by
    intro k
    cases k
    · exact subset_union_left
    · exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  ext y
  constructor
  · rintro ⟨hy,out⟩
    rw [cW.closure_eq] at hy
    have notH : ∀ k, y ∉ Hl k := fun k hk => out (interior_mono (subW k) (inside k hk))
    have inR : y ∈ R := by
      rcases hy with (h|h)|h
      · exact h
      · exact (notH false h).elim
      · exact (notH true h).elim
    refine ⟨⟨subset_closure inR,fun h => out (interior_mono
      (subset_union_left.trans subset_union_left) h)⟩,?_⟩
    rintro (h|h)
    · exact notH false ((cH false).frontier_subset h)
    · exact notH true ((cH true).frontier_subset h)
  · rintro ⟨⟨hy,out⟩,notF⟩
    rw [cR.closure_eq] at hy
    refine ⟨subset_closure (Or.inl (Or.inl hy)),fun int => ?_⟩
    have notH : ∀ k, y ∉ Hl k := by
      intro k hk
      by_cases ik : y ∈ interior (Hl k)
      · exact disjoint_left.mp (off k) hy ik
      · apply notF
        cases k
        · exact Or.inl ⟨subset_closure hk,ik⟩
        · exact Or.inr ⟨subset_closure hk,ik⟩
    apply out
    have op : IsOpen (interior (R ∪ Hl false ∪ Hl true) ∩ ((Hl false)ᶜ ∩ (Hl true)ᶜ)) :=
      isOpen_interior.inter ((cH false).isOpen_compl.inter (cH true).isOpen_compl)
    refine interior_maximal ?_ op ⟨int,notH false,notH true⟩
    rintro z ⟨hz,n0,n1⟩
    rcases interior_subset hz with (h|h)|h
    · exact h
    · exact (n0 h).elim
    · exact (n1 h).elim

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
/-- **The round chart of the native material of the merging bridge, from a
smooth disk filling of the third boundary sphere of its injection.** The
immersion `g` and the two holes are those of
`exists_native_round_fillings`. The third boundary sphere of the range of
`g` is its frontier without the frontiers of the two holes. A smooth disk
with this frontier gives the round chart and the unmarked presentation of
`Q.Bridge`. This disk is the only hypothesis which is not a hypothesis of
`exists_native_injection`. -/
theorem native_round_chart_of_third_sphere (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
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
      frontier (range g ∪ (hole false).image ∪ (hole true).image) =
        frontier (range g) \ (frontier (hole false).image ∪ frontier (hole true).image) ∧
      ((∃ body : SmoothDiskEmbedding (m+1), frontier body.image =
          frontier (range g) \ (frontier (hole false).image ∪ frontier (hole true).image)) →
        BridgeSpine.HasRoundChart (m+1) Q.Bridge ∧
          Nonempty (BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary)) := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  obtain ⟨g,hole,sg,inj,regular,ball,holesApart,off,frontEq,inside⟩ :=
    exists_native_round_fillings F i ν hs tube H O I Q hb8 hc hρ small buf shellBuf apart image
      front A
  have compactR : IsCompact (range g) := isCompact_range sg.continuous
  have third := frontier_union_holes (R := range g) (Hl := fun k => (hole k).image)
    compactR.isClosed (fun k => (hole k).isClosed_image) off inside
  refine ⟨g,hole,sg,inj,regular,ball,holesApart,off,frontEq,third,?_⟩
  rintro ⟨body,sphere⟩
  have hd : 2 ≤ m+1 := Nat.succ_le_succ (NeZero.one_le)
  have compactW : IsCompact (range g ∪ (hole false).image ∪ (hole true).image) :=
    (compactR.union (hole false).isCompact_image).union (hole true).isCompact_image
  have interiorW : (interior (range g ∪ (hole false).image ∪ (hole true).image)).Nonempty :=
    ⟨0,interior_maximal ((ball_subset_closedBall.trans ball).trans
      (subset_union_left.trans subset_union_left)) isOpen_ball (mem_ball_self one_pos)⟩
  have union : body.image = range g ∪ (hole false).image ∪ (hole true).image :=
    disk_eq_of_frontier hd body compactW interiorW (sphere.trans third.symm)
  let j : ImmersedRegion (m+1) Q.Bridge A.Boundary :=
    { boundary := A.smoothBoundary
      map := ⟨g,sg⟩
      differential_injective := regular }
  have edge : ∀ k, frontier (hole k).image ⊆ range g := fun k => by
    rw [frontEq k]
    exact image_subset_range _ _
  let P : BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary :=
    presentationOfFillings j inj body hole union holesApart off edge inside
  exact ⟨hasRoundChart_of_presentation hd P,⟨P⟩⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.compact_subset_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isPreconnected_interior_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_eq_of_frontier,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.frontier_union_holes,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_round_chart_of_third_sphere] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_round_chart_of_third_sphere
