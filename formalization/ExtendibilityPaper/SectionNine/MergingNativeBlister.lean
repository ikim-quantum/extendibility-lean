import ExtendibilityPaper.SectionNine.MergingNativeRoundSource

/-!
# The two blisters of the injection of the native merging material

For the injection `g` and the two holes of
`NativeContactChart.exists_round_fillings_data`, the set
`range g ∪ (hole false).image ∪ (hole true).image`, whose frontier is the
third boundary sphere of the range of `g`, is the closed unit ball with two
*blisters*. The blister of end `j` is the image of the tight end `j` by the
eversion after the ball chart, together with the hole of end `j`.

* `NativeContactChart.exists_absorption_reduction`: the data of
  `exists_round_fillings_data`, the two blisters, the decomposition

  `range g ∪ holes = closedBall 0 1 ∪ blister true ∪ blister false`,

  and the reduction of the round chart of `Q.Bridge` to two maps `T₁`,
  `T₂` of the ambient space with
  - `T₁` regular (`RegularOn`) and injective on the closed unit ball, with
    image the ball with the blister of end `true`;
  - `T₂` regular and injective on that set, with image the ball with both
    blisters.
* `native_round_chart_of_absorptions`: the same reduction under the
  hypotheses of `exists_native_injection`.

A map which pushes the free boundary of a blister across its contact face
into the ball has an inverse of this kind. The smooth disk is then the
round disk after `T₁` and `T₂` (`exists_disk_comp_local`).

**What is not proved here.** The two maps `T₁`, `T₂` are hypotheses. No
smooth disk filling of the third boundary sphere is constructed in this
file.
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

section Chart
variable {Dm' : SmoothDiskEmbedding (m+1)} {pole₀ : RoundBall.Boundary (m+1)} {a : ℝ}
  (ha : 0 < a) (ha₁ : a < 1) {Ψ' : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
  (B : NativeContactChart F i ν hs tube O I Q Dm' pole₀ a
    (BridgeSpine.TubeFaces.capRadius_pos (by linarith : (-1:ℝ) < a) ha₁) Ψ')
variable (hc : c ≤ 1/128) (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
include H B hc small image nested apart ha

/-- **The ball with two blisters, and the reduction of the round chart to
two absorption maps.** -/
theorem NativeContactChart.exists_absorption_reduction
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (inner : ∀ j, (I j).image ⊆ interior (O j).image)
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∃ (g₀ g₁ : ℝ) (δ : Bool → ℝ) (g : Q.Bridge → Ambient (m+1))
      (hole : Bool → SmoothDiskEmbedding (m+1)) (blister : Bool → Set (Ambient (m+1))),
      (∀ j, EvertParams (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)) ∧
      (∀ j, ∀ x : Ambient (m+1), ‖x‖ ≤ 1 → (1 - δ j)^2 < ‖x‖^2 →
        g₀ < ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,x⟫_ℝ →
        Ψ' x ∈ cutSlabRegion F i ν hs tube j b (b/32)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
        g x = evert (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
          (ballChart Q Ψ' x)) ∧
      (∀ j, (hole j).image =
        (sphereInv (X := Ambient (m+1)) ∘
            squeeze (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁) ''
          (sphereInv '' ((pushOut (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j) ∘
            Ψ'.symm) '' interior (O j).image)ᶜ ∪ {0})) ∧
      (∀ j, blister j =
        (fun x => evert (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
          (ballChart Q Ψ' x)) '' nativeTightEnd F i ν hs tube O I Q Dm'.image j ∪
          (hole j).image) ∧
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      range g ∪ (hole false).image ∪ (hole true).image =
        closedBall (0 : Ambient (m+1)) 1 ∪ blister true ∪ blister false ∧
      ∀ T₁ T₂ : Ambient (m+1) → Ambient (m+1),
        RegularOn T₁ (closedBall (0 : Ambient (m+1)) 1) →
        InjOn T₁ (closedBall (0 : Ambient (m+1)) 1) →
        T₁ '' closedBall (0 : Ambient (m+1)) 1 =
          closedBall (0 : Ambient (m+1)) 1 ∪ blister true →
        RegularOn T₂ (closedBall (0 : Ambient (m+1)) 1 ∪ blister true) →
        InjOn T₂ (closedBall (0 : Ambient (m+1)) 1 ∪ blister true) →
        T₂ '' (closedBall (0 : Ambient (m+1)) 1 ∪ blister true) =
          closedBall (0 : Ambient (m+1)) 1 ∪ blister true ∪ blister false →
        BridgeSpine.HasRoundChart (m+1) Q.Bridge ∧
          Nonempty (BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary) := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  obtain ⟨g₀,g₁,δ,g,hole,P,plate,-,onA,rng,holeImage,sg,inj,regular,-,holesApart,off,frontEq,
    inside⟩ := B.exists_round_fillings_data F i ν hs tube H O I Q ha ha₁ hc hρ small image nested
      apart buf inner A
  let blister : Bool → Set (Ambient (m+1)) := fun j =>
    (fun x => evert (BridgeSpine.TubeFaces.facePole pole₀ j).val g₀ g₁ (δ j)
      (ballChart Q Ψ' x)) '' nativeTightEnd F i ν hs tube O I Q Dm'.image j ∪ (hole j).image
  have union : range g ∪ (hole false).image ∪ (hole true).image =
      closedBall (0 : Ambient (m+1)) 1 ∪ blister true ∪ blister false := by
    rw [rng]
    ext y
    constructor
    · rintro ((((hf|hb)|ht)|h0)|h1)
      · exact Or.inr (Or.inl hf)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inr h0)
      · exact Or.inl (Or.inr (Or.inr h1))
    · rintro ((hb|(ht|h1))|(hf|h0))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hb)))
      · exact Or.inl (Or.inl (Or.inr ht))
      · exact Or.inr h1
      · exact Or.inl (Or.inl (Or.inl (Or.inl hf)))
      · exact Or.inl (Or.inr h0)
  refine ⟨g₀,g₁,δ,g,hole,blister,P,plate,onA,holeImage,fun _ => rfl,sg,inj,regular,union,?_⟩
  intro T₁ T₂ r₁ i₁ im₁ r₂ i₂ im₂
  let R := SmoothDiskEmbedding.round (0 : Ambient (m+1)) 1 one_pos
  have Rimage : R.image = closedBall (0 : Ambient (m+1)) 1 :=
    SmoothDiskEmbedding.round_image _ _ _
  obtain ⟨D₁,h₁⟩ := exists_disk_comp_local R T₁ (by rw [Rimage]; exact r₁)
    (by rw [Rimage]; exact i₁)
  have D₁image : D₁.image = closedBall (0 : Ambient (m+1)) 1 ∪ blister true := by
    rw [disk_comp_image h₁,Rimage,im₁]
  obtain ⟨body,h₂⟩ := exists_disk_comp_local D₁ T₂ (by rw [D₁image]; exact r₂)
    (by rw [D₁image]; exact i₂)
  have bodyImage : body.image = range g ∪ (hole false).image ∪ (hole true).image := by
    rw [disk_comp_image h₂,D₁image,im₂,union]
  let j : ImmersedRegion (m+1) Q.Bridge A.Boundary :=
    { boundary := A.smoothBoundary
      map := ⟨g,sg⟩
      differential_injective := regular }
  have edge : ∀ k, frontier (hole k).image ⊆ range g := fun k => by
    rw [frontEq k]
    exact image_subset_range _ _
  let Pr : BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary :=
    presentationOfFillings j inj body hole bodyImage holesApart off edge inside
  have hd : 2 ≤ m+1 := Nat.succ_le_succ (NeZero.one_le)
  exact ⟨hasRoundChart_of_presentation hd Pr,⟨Pr⟩⟩

end Chart

include H in
/-- **The round chart of the native material of the merging bridge, from
two absorption maps.** Under the hypotheses of `exists_native_injection`,
the union of the range of the injection `g` and its two holes is the closed
unit ball with two blisters, and two maps which are regular and injective on
the ball, and on the ball with the first blister, with these images, give
the round chart and the unmarked presentation of `Q.Bridge`. -/
theorem native_round_chart_of_absorptions (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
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
    ∃ (g : Q.Bridge → Ambient (m+1)) (hole : Bool → SmoothDiskEmbedding (m+1))
      (blister : Bool → Set (Ambient (m+1))),
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      (∀ j, (hole j).image ⊆ blister j) ∧
      range g ∪ (hole false).image ∪ (hole true).image =
        closedBall (0 : Ambient (m+1)) 1 ∪ blister true ∪ blister false ∧
      ∀ T₁ T₂ : Ambient (m+1) → Ambient (m+1),
        RegularOn T₁ (closedBall (0 : Ambient (m+1)) 1) →
        InjOn T₁ (closedBall (0 : Ambient (m+1)) 1) →
        T₁ '' closedBall (0 : Ambient (m+1)) 1 =
          closedBall (0 : Ambient (m+1)) 1 ∪ blister true →
        RegularOn T₂ (closedBall (0 : Ambient (m+1)) 1 ∪ blister true) →
        InjOn T₂ (closedBall (0 : Ambient (m+1)) 1 ∪ blister true) →
        T₂ '' (closedBall (0 : Ambient (m+1)) 1 ∪ blister true) =
          closedBall (0 : Ambient (m+1)) 1 ∪ blister true ∪ blister false →
        BridgeSpine.HasRoundChart (m+1) Q.Bridge ∧
          Nonempty (BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary) := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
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
  obtain ⟨_,_,_,g,hole,blister,_,_,_,_,blisterEq,sg,inj,regular,union,red⟩ :=
    chart.exists_absorption_reduction F i ν hs tube H O I Q (by norm_num) (by norm_num) hc hρ
      small image nestedI apart buf inner A
  exact ⟨g,hole,blister,sg,inj,regular,fun j => by rw [blisterEq j]; exact subset_union_right,
    union,red⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.exists_absorption_reduction,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_round_chart_of_absorptions] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_round_chart_of_absorptions
