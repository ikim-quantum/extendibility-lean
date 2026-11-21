import ExtendibilityPaper.SectionNine.MergingInnerCapFaceTube

/-!
# The wide-plateau inner cap disks at the physical scale

Trench parameter `b = a/8`, half-thickness `b/2 = a/16`, exactly as for the tube. Both
inner disks `faceBody F i u (a/8/2) ρ` are literal smooth embedded closed disks, tame at
`a/524288`, with an `a/8` buffer inside the outer disks of `exists_cap_disk_pair`. Their
relation to the actual tube, to the erased region, to the closure of `B` and to the
trench wall is the content of `MergingInnerCapFaceTube`, stated for the same sets.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- **Wide-plateau inner cap disks for Theorem 9.16.** -/
theorem exists_faceDisk_pair {s a ρ : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (ht : F.IsTameBoundary s) (hΓ : ∀ u, HasReach (F.boundaryMap '' rim i u) s) (hρ : 0 < ρ)
    (hρd : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ a/262144) :
    ∃ I : Bool → SmoothDiskEmbedding d, ∀ u,
      (I u).image = faceBody F i u (a/8/2) ρ (half_pos (div_pos ha (by norm_num))) hρ ∧
      (I u).IsTameBoundary (a/524288) ∧
      frontier (I u).image =
        {z | faceFunction F i u (a/8/2) ρ (half_pos (div_pos ha (by norm_num))) hρ z = a/8/2} ∧
      cthickening (a/32) (capImage F i u) ⊆ (I u).image ∧
      thickening (a/8) (I u).image ⊆ cthickening (a/5) (capImage F i u) := by
  have hw : 0 < a/8/2 := half_pos (div_pos ha (by norm_num))
  have hc0 : (0:ℝ) ≤ mollifierSecondDerivativeConstant d := NNReal.coe_nonneg _
  have hρa : ρ ≤ a/262144 := by
    have := mul_nonneg hρ.le hc0
    linarith
  have hex := fun u => exists_tame_faceDisk F i u hw hρ ht (hΓ u) (by linarith : a/8/2 ≤ s/8)
    (by linarith : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ a/8/2/16384)
  choose I hI using hex
  refine ⟨I, fun u => ?_⟩
  obtain ⟨hD, htame, hfront, _⟩ := hI u
  refine ⟨hD, ?_, hfront, ?_, ?_⟩
  · have he : a/8/2/32768 = a/524288 := by ring
    rw [← he]
    exact htame
  · rw [hD]
    exact (cthickening_mono (by linarith) _).trans
      (cthickening_subset_faceBody F i u (a/8/2) ρ hw hρ (by linarith))
  · rw [hD]
    apply (thickening_subset_of_subset (a/8)
      (faceBody_subset_cthickening F i u (a/8/2) ρ hw hρ)).trans
    apply (thickening_cthickening_subset (a/8) (by linarith : 0 ≤ a/8/2 + ρ) (capImage F i u)).trans
    exact thickening_subset_cthickening_of_le (by linarith) _

/-- The two annuli: the outer disks of `exists_cap_disk_pair` with the wide-plateau inner
disks, each with an `a/8` buffer. -/
theorem exists_cap_annulus_face_disks {s a ρ : ℝ} (ha : 0 < a) (has : a ≤ s/4)
    (ht : F.IsTameBoundary s) (hΓ : ∀ u, HasReach (F.boundaryMap '' rim i u) s)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (sites : Set (Ambient d)) (hcount : sites.Countable) (hρ : 0 < ρ)
    (hρd : ρ * (1 + mollifierSecondDerivativeConstant d) ≤ a/262144) :
    ∃ w₀ ∈ Ioo (a/4) (a/3), ∃ D I : Bool → SmoothDiskEmbedding d,
      (∀ u, (D u).image = {x | QuarterNeighborhood.definingFunction (capImage F i u) a ha x ≤ w₀} ∧
        (D u).IsTameBoundary (a/512) ∧
        Disjoint (frontier (D u).image) sites ∧ HasReach (frontier (D u).image) (a/512) ∧
        cthickening (a/5) (capImage F i u) ⊆ (D u).image ∧
        thickening (a/4) (D u).image ⊆ thickening a (capImage F i u)) ∧
      (∀ x ∈ thickening (a/4) (D false).image, ∀ y ∈ thickening (a/4) (D true).image,
        s/2 < dist x y) ∧
      ∀ u, (I u).image = faceBody F i u (a/8/2) ρ (half_pos (div_pos ha (by norm_num))) hρ ∧
        (I u).IsTameBoundary (a/524288) ∧
        frontier (I u).image =
          {z | faceFunction F i u (a/8/2) ρ (half_pos (div_pos ha (by norm_num))) hρ z = a/8/2} ∧
        cthickening (a/32) (capImage F i u) ⊆ (I u).image ∧
        thickening (a/8) (I u).image ⊆ (D u).image := by
  obtain ⟨w₀, hw₀, D, hD, hDsep⟩ := exists_cap_disk_pair F i ha has ht hΓ hsep sites hcount
  obtain ⟨I, hI⟩ := exists_faceDisk_pair F i ha has ht hΓ hρ hρd
  refine ⟨w₀, hw₀, D, I, hD, hDsep, fun u => ?_⟩
  obtain ⟨hIm, htame, hfront, hin, hbuf⟩ := hI u
  exact ⟨hIm, htame, hfront, hin, hbuf.trans (hD u).2.2.2.2.1⟩

/-- **The attaching disk as a set.** It is exactly the part of the actual tube lying on
the raised cap, and it lies on the frontier of the tube and on the boundary level of the
inner disk. -/
theorem attachingDisk_eq (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    (hd : 2 ≤ d) (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (j : Bool) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4) (hc : 0 < c) (small : c ≤ 1/32) :
    attachingDisk F i ν hs tube j b c =
      roundedTubeBody F i ν hs tube b c ∩ (F.outerBoundaryMap ν hs tube (b/2) '' cap i j) := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨(attachingDisk_subset_tube F i ν hs tube hd hsep j hb hbs hc small ⟨q, hq, rfl⟩).1,
      q, hq.1, rfl⟩
  · rintro ⟨hT, q, hq, rfl⟩
    exact ⟨q, ⟨hq, hT.2 j⟩, rfl⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_faceDisk_pair,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cap_annulus_face_disks,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_eq] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_tame_faceDisk
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cap_annulus_face_disks
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_subset_tube_union_erased
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_on_closure_B
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.faceBody_inter_faceWindow
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_subset_face_level
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_subset_tube
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_eq
