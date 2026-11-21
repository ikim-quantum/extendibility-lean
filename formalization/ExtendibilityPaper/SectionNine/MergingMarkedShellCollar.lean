import ExtendibilityPaper.SectionNine.MergingMarkedShellCollarChart
import ExtendibilityPaper.SectionNine.BridgeStandardHandleEnds

/-!
# The two marked shells with their attaching collar charts

This module assembles, for both ends of the merging tube at once, the
ambient data of a standard handle attachment.

* `shellAnnulus_inner_param`: the canonical round parametrization of the
  shell between two nested disks restricts on its inner sphere to the
  boundary parametrization of the inner disk, up to one homeomorphism of the
  sphere.
* `shellAnnulus_contact_marks`: hence a face which is the image of a set of
  the boundary sphere of the inner disk, and which lies in the interior of
  the outer disk, is exactly the image of the corresponding set of the inner
  sphere of the annulus and does not meet its outer sphere.
* `exists_merging_standard_attachment`: for the actual tube and a pair of
  original fillings with the physical buffers there are the rounded middle
  disk, the two rounded fillings and two flat attaching collar charts such
  that
  - the middle has the two flat faces as its two opposite round caps;
  - each rounded filling is nested in the interior of its outer disk and has
    its flat face as a closed hemisphere of its boundary sphere;
  - each chart is a `ContactCollar`: the closed unit ball at depth zero is
    the flat face, which lies in the frontier of the rounded filling;
  - over the unit ball the middle is the half-collar `t ≤ 0`, the shell is
    `0 ≤ t` and the interior of the filling is `t < 0`;
  - the outer disks, the rounded fillings and the charts have a standard
    attachment in round normal form.

The standard attachment is the library normal form for two physical annuli
with collar charts of their inner faces; its hypotheses are the nesting, the
face condition and the side condition, which are proved here for the actual
pieces.

Not proved here: the collar attachment on the native source, that is the
closed annular pieces, the tube and its cylinder coordinate in the material;
the fillet pieces at the rims; the disk recognition of the capped body.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

section Annulus
variable {d : ℕ} [NeZero d]

/-- **The inner sphere of the canonical shell annulus is the boundary of the
inner disk**, up to a homeomorphism of the sphere. -/
theorem shellAnnulus_inner_param (O D : SmoothDiskEmbedding d)
    (nested : D.image ⊆ interior O.image) :
    ∃ θ : RoundBall.Boundary d ≃ₜ RoundBall.Boundary d,
      ∀ n, D.boundaryMap (θ n) = (BridgeSpine.shellAnnulus O D nested).map (n,0) := by
  let g₁ : RoundBall.Boundary d → Ambient d := fun n => (BridgeSpine.shellAnnulus O D nested).map (n,0)
  let g₂ : RoundBall.Boundary d → Ambient d := D.boundaryMap
  have c₁ : Continuous g₁ := (BridgeSpine.shellAnnulus O D nested).map.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)
  have c₂ : Continuous g₂ := D.boundaryMap.contMDiff.continuous
  have i₁ : Injective g₁ := fun n n' h =>
    congrArg Prod.fst (BridgeSpine.shellAnnulus_injective O D nested h)
  have i₂ : Injective g₂ := D.boundaryMap_injective
  have hrange : range g₁ = range g₂ := by
    change range (fun n : RoundBall.Boundary d => (BridgeSpine.shellAnnulus O D nested).map (n,0)) =
      range D.boundaryMap
    rw [BridgeSpine.shellAnnulus_inner,D.boundaryMap_range_eq_frontier]
  let e₁ : RoundBall.Boundary d ≃ₜ range g₁ := (c₁.isClosedEmbedding i₁).isEmbedding.toHomeomorph
  let e₂ : RoundBall.Boundary d ≃ₜ range g₂ := (c₂.isClosedEmbedding i₂).isEmbedding.toHomeomorph
  refine ⟨e₁.trans ((Homeomorph.setCongr hrange).trans e₂.symm),fun n => ?_⟩
  have h := congrArg Subtype.val (e₂.apply_symm_apply ((Homeomorph.setCongr hrange) (e₁ n)))
  exact h

/-- **The contact face on the canonical shell annulus.** A face which is
the image of the set `Hm` of the boundary sphere of the inner disk and lies
in the interior of the outer disk is the image of one set of the inner
sphere of the annulus, homeomorphic to `Hm`, and is disjoint from the outer
sphere. -/
theorem shellAnnulus_contact_marks (O D : SmoothDiskEmbedding d)
    (nested : D.image ⊆ interior O.image) {Hm : Set (RoundBall.Boundary d)}
    {K : Set (Ambient d)} (hK : D.boundaryMap '' Hm = K) (hint : K ⊆ interior O.image) :
    ∃ θ : RoundBall.Boundary d ≃ₜ RoundBall.Boundary d,
      (∀ n, D.boundaryMap (θ n) = (BridgeSpine.shellAnnulus O D nested).map (n,0)) ∧
      (∀ n, (BridgeSpine.shellAnnulus O D nested).map (n,0) ∈ K ↔ θ n ∈ Hm) ∧
      (fun n : RoundBall.Boundary d => (BridgeSpine.shellAnnulus O D nested).map (n,0)) ''
        (θ ⁻¹' Hm) = K ∧
      ∀ n, (BridgeSpine.shellAnnulus O D nested).map (n,1) ∉ K := by
  obtain ⟨θ,hθ⟩ := shellAnnulus_inner_param O D nested
  have hiff : ∀ n, (BridgeSpine.shellAnnulus O D nested).map (n,0) ∈ K ↔ θ n ∈ Hm := by
    intro n
    rw [← hθ n,← hK]
    constructor
    · rintro ⟨p,hp,hpe⟩
      rwa [← D.boundaryMap_injective hpe]
    · intro h
      exact mem_image_of_mem _ h
  refine ⟨θ,hθ,hiff,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact (hiff n).mpr hn
    · intro hz
      have hz' := hz
      rw [← hK] at hz'
      obtain ⟨p,hp,rfl⟩ := hz'
      refine ⟨θ.symm p,?_,?_⟩
      · change θ (θ.symm p) ∈ Hm
        rwa [θ.apply_symm_apply]
      · change (BridgeSpine.shellAnnulus O D nested).map (θ.symm p,0) = D.boundaryMap p
        rw [← hθ,θ.apply_symm_apply]
  · intro n hn
    have hout : (BridgeSpine.shellAnnulus O D nested).map (n,1) ∈ frontier O.image := by
      rw [← BridgeSpine.shellAnnulus_outer O D nested]
      exact mem_range_self n
    exact hout.2 (hint hn)

end Annulus

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c ρ : ℝ} (H : TubeData F i ν s b c)
include H

/-- **The ambient data of the standard handle attachment of the merging
tube**, for both ends. -/
theorem exists_merging_standard_attachment (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384) (O I : Bool → SmoothDiskEmbedding (m+1))
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (shellBuf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph) :
    ∃ (Dm : SmoothDiskEmbedding (m+1)) (D : Bool → SmoothDiskEmbedding (m+1))
      (pole : Bool → Sph)
      (ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))),
      MiddleRounding F i ν hs tube b c Dm.image ∧
      Dm.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} =
        cutFace F i ν hs tube false b c ∧
      Dm.boundaryMap '' {n : Sph | ⟪pole₀.val,n.val⟫_ℝ ≤ -a} =
        cutFace F i ν hs tube true b c ∧
      (∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) ∧
      (∀ j, EndExact F i ν hs tube j b c (faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
        (D j).image) ∧
      (∀ j, (D j).boundaryMap '' {n : Sph | 0 ≤ ⟪(pole j).val,n.val⟫_ℝ} =
        cutFace F i ν hs tube j b c) ∧
      (∀ j, (D j).image ⊆ interior (O j).image) ∧
      (∀ j, ContactCollar F i ν hs tube j b c (ch j)) ∧
      (∀ j, ∀ x ∈ closedBall (0 : Ambient m) 1, ch j (0,x) ∈ frontier (D j).image) ∧
      (∀ j, ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
        (ch j (t,x) ∈ Dm.image ↔ t ≤ 0) ∧
        (ch j (t,x) ∈ (O j).image \ interior (D j).image ↔ 0 ≤ t) ∧
        (ch j (t,x) ∈ interior (D j).image ↔ t < 0)) ∧
      ∃ S : BridgeSpine.CapHandle.StandardAttachment O D ch, S.Round := by
  have hb := H.hb
  have hη0 : (0:ℝ) < b/48 := by positivity
  have h0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,hη0⟩
  obtain ⟨Dm,D,pole,MR,first,second,hR,hE,hcap,-,-,P48⟩ :=
    exists_marked_middle_and_end_shells F i ν hs tube H hb8 hc hρ small O I buf image front
      ha ha₁ pole₀
  have collars (j : Bool) := exists_contact_collar F i ν hs tube H hc j
  choose ch hch using collars
  have nested : ∀ j, (D j).image ⊆ interior (O j).image := fun j =>
    ((hR j).subset.trans (self_subset_thickening hb _)).trans
      (interior_maximal (shellBuf j) isOpen_thickening)
  have face : ∀ j, ∀ x ∈ closedBall (0 : Ambient m) 1, ch j (0,x) ∈ frontier (D j).image := by
    intro j x hx
    have hmem : ch j (0,x) ∈ cutFace F i ν hs tube j b c := by
      rw [← (hch j).face]
      exact mem_image_of_mem _ ⟨rfl,hx⟩
    rw [← hcap j] at hmem
    obtain ⟨n,-,hn⟩ := hmem
    rw [← (D j).boundaryMap_range_eq_frontier]
    exact ⟨n,hn⟩
  have germs : ∀ j, ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      (ch j (t,x) ∈ Dm.image ↔ t ≤ 0) ∧
      (ch j (t,x) ∈ (O j).image \ interior (D j).image ↔ 0 ≤ t) ∧
      (ch j (t,x) ∈ interior (D j).image ↔ t < 0) := by
    intro j t ht x hx
    obtain ⟨g1,g2⟩ := (hch j).germs Dm.image ((O j).image \ interior (D j).image)
      (fun R Φ C => P48 j R Φ C) t ht x hx
    exact ⟨g1,g2,(hch j).filling (O j).image _ (D j).image (buf j) (hE j) t ht x hx⟩
  have cover : ∀ j, ({0} : Set ℝ) ×ˢ closedBall (0 : Ambient m) 1 ⊆ (ch j).source := by
    rintro j ⟨t,x⟩ ⟨ht,-⟩
    obtain rfl : t = 0 := ht
    rw [(hch j).source]
    exact ⟨h0,trivial⟩
  have side : ∀ j x, x ∈ closedBall (0 : Ambient m) 1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ch j (t,x) ∉ interior (D j).image := by
    intro j x hx
    filter_upwards [Ioo_mem_nhdsGT hη0] with t ht hint
    have hneg := ((germs j t ⟨by linarith [ht.1],ht.2⟩ x hx).2.2).mp hint
    linarith [ht.1]
  obtain ⟨S,hS⟩ := BridgeSpine.CapHandle.standard_attachment_exists_round O D nested ch cover
    (fun j => (hch j).smooth) (fun j => (hch j).smooth_symm) (fun j x hx => face j x hx) side
  exact ⟨Dm,D,pole,ch,MR,first,second,hR,hE,hcap,nested,hch,face,germs,S,hS⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.shellAnnulus_inner_param,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.shellAnnulus_contact_marks,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_merging_standard_attachment] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_merging_standard_attachment
