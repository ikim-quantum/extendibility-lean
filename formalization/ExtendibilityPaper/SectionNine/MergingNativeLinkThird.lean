import ExtendibilityPaper.SectionNine.MergingNativeLinkColumn
import ExtendibilityPaper.SectionNine.MergingNativeThirdFilling

/-!
# The third filling from the union of two disks in slab position

* `nativeThirdFilling_of_slabProfileUnion :
  SlabProfileUnion m → NativeThirdFilling m`.
* `nativeThirdFilling_of_diskSlabUnion :
  DiskSlabUnion m → NativeThirdFilling m`.

The injection `g` of the native material and the two holes are those of
`NativeContactChart.exists_round_fillings_contact`. Both ends are put in the
form `EndColumn`, with the wall profile, by `NativeLinkData.endColumn_wall`;
`EndColumn.exists_body_of_profile` then gives, from `SlabProfileUnion m`, a
smooth disk whose image is the closed unit ball with the two everted end
materials and the two everted outer complements. That image is
`range g ∪ (hole false).image ∪ (hole true).image`, and
`presentationOfFillings` gives the presentation.

The union statement is the only hypothesis of each theorem.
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

/-- **The third filling of the native merging material, given the union of
two smooth disks in slab position with the profile form.** -/
theorem nativeThirdFilling_of_slabProfileUnion (union : SlabProfileUnion m) :
    SmallRatio.NativeThirdFilling m := by
  intro F i ν s hs tube b c ρ r H O I Q hb8 hc hρ small buf shellBuf apart image front A
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  have hb := H.hb
  have hc128 : c ≤ 1/128 := by linarith
  have nestedI : ∀ j, (I j).image ⊆ (O j).image := fun j =>
    (self_subset_thickening hb _).trans (shellBuf j)
  have inner : ∀ j, (I j).image ⊆ interior (O j).image := fun j =>
    (self_subset_thickening hb _).trans (interior_maximal (shellBuf j) isOpen_thickening)
  let pole₀ : RoundBall.Boundary (m+1) := ⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ha₁ : (1/2:ℝ) < 1 := by norm_num
  obtain ⟨Dm,D,ch,Ψ,MR,first,second,hR,hE,nestedD,-,-,P32,-,-,-⟩ :=
    exists_native_ball_chart F i ν hs tube H O I Q hb8 hc128 hρ small buf shellBuf apart image
      front ha ha₁ pole₀
  have profile : ∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
      CutCollar F i ν hs tube j b c (b/32) R Φ →
      ∃ Sh : Set (Ambient (m+1)), SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image Sh :=
    fun j R Φ C => ⟨_,P32 j R Φ C⟩
  obtain ⟨Dm',same,caps⟩ := exists_contact_caps F i ν hs tube H hc128
    (fun x hx => (MR.subset hx).1) ha ha₁ pole₀ first second profile
  obtain ⟨Ψ',agree⟩ := BridgeMarkedDiskAmbient.exists_ambient_extension Dm'
  have faceFrontier : ∀ j, cutFace F i ν hs tube j b c ⊆ frontier Dm.image := by
    intro j x hx
    rw [← Dm.boundaryMap_range_eq_frontier]
    cases j
    · rw [← first] at hx
      obtain ⟨n,-,rfl⟩ := hx
      exact mem_range_self n
    · rw [← second] at hx
      obtain ⟨n,-,rfl⟩ := hx
      exact mem_range_self n
  have chart := nativeContactChart_of F i ν hs tube H O I Q hc128 hρ small buf nestedI apart image
    (Dm' := Dm') (by rw [same]; exact MR) (by rw [same]; exact profile)
    (by rw [same]; exact faceFrontier) ha ha₁ pole₀ (by rw [same]; exact caps) agree
  obtain ⟨g₀,g₁,δ,g,hole,P,contact,plate,-,-,rng,holeFormula,sg,inj,regular,-,holesApart,off,
      frontEq,inside⟩ :=
    chart.exists_round_fillings_contact F i ν hs tube H O I Q ha ha₁ hc128 hρ small image nestedI
      apart buf inner A
  have N : NativeLinkData F i ν hs tube (b := b) (c := c) O I Dm'.image D
      (fun j => faceBody F i j (b/2) ρ (half_pos H.hb) hρ) :=
    { tubeData := H
      hc := hc
      buf := buf
      apart := apart
      middle := by
        rw [same]
        exact MR
      ends := hR
      endExact := hE
      nested := nestedD
      profile := by
        rw [same]
        exact P32 }
  have hM : Ψ' '' closedBall (0 : Ambient (m+1)) 1 = Dm'.image :=
    BridgeMarkedDiskAmbient.image_closedBall agree
  let qv : Bool → Ambient (m+1) := fun j => (BridgeSpine.TubeFaces.facePole pole₀ j).val
  choose Φ R R' W col wall using fun j =>
    N.endColumn_wall Q j hM (P j) (contact j) (plate j)
  have hκ : 3*(c*b) ≤ b/24 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  obtain ⟨body,hbody⟩ := EndColumn.exists_body_of_profile (q := qv)
    (Oo := fun j => (O j).image) (Dd := fun j => (D j).image)
    (Tt := fun j => Q.phys '' nativeTightEnd F i ν hs tube O I Q Dm'.image j)
    col apart rfl union hκ wall Dm' hM.symm D (fun _ => rfl)
  have bij : Bijective (Ψ'.symm : Ambient (m+1) → Ambient (m+1)) :=
    ⟨Ψ'.symm.injective,Ψ'.symm.surjective⟩
  have holeEq : ∀ j, (hole j).image =
      linkEv Ψ' (qv j) g₀ g₁ (δ j) '' (interior (O j).image)ᶜ ∪
        {sphereInv (squeeze (qv j) g₀ g₁ (0 : Ambient (m+1)))} := by
    intro j
    rw [holeFormula j,image_comp (pushOut (qv j) g₀ g₁ (δ j)) Ψ'.symm,
      (P j).everted_exterior_eq,← image_compl_eq bij,image_image]
    rfl
  have endEq : ∀ j, linkEv Ψ' (qv j) g₀ g₁ (δ j) ''
        (Q.phys '' nativeTightEnd F i ν hs tube O I Q Dm'.image j) =
      (fun x => evert (qv j) g₀ g₁ (δ j) (ballChart Q Ψ' x)) ''
        nativeTightEnd F i ν hs tube O I Q Dm'.image j := by
    intro j
    rw [image_image]
    rfl
  have union' : body.image = range g ∪ (hole false).image ∪ (hole true).image := by
    rw [hbody,rng,holeEq false,holeEq true]
    exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·)
      (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (endEq false) rfl) (endEq true)) rfl) rfl
  let jr : ImmersedRegion (m+1) Q.Bridge A.Boundary :=
    { boundary := A.smoothBoundary
      map := ⟨g,sg⟩
      differential_injective := regular }
  have edge : ∀ k, frontier (hole k).image ⊆ range g := fun k => by
    rw [frontEq k]
    exact image_subset_range _ _
  exact ⟨presentationOfFillings jr inj body hole union' holesApart off edge inside⟩

/-- **The third filling of the native merging material, given the union of
two smooth disks in slab position.** -/
theorem nativeThirdFilling_of_diskSlabUnion (union : DiskSlabUnion m) :
    SmallRatio.NativeThirdFilling m :=
  nativeThirdFilling_of_slabProfileUnion (slabProfileUnion_of_diskSlabUnion union)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeThirdFilling_of_slabProfileUnion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeThirdFilling_of_diskSlabUnion] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms
  ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeThirdFilling_of_slabProfileUnion
#print axioms
  ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeThirdFilling_of_diskSlabUnion
