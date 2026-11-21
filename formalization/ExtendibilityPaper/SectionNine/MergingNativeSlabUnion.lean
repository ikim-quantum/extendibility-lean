import ExtendibilityPaper.SectionNine.MergingNativeSlabUnionPlate
import ExtendibilityPaper.SectionNine.MergingNativeSlabUnionLens

/-!
# The union of two smooth disks in slab position with a profile

`disk_union_of_profile`: if two smooth disks of dimension `m+1` are in slab
position in a box chart (`SlabPosition`) and have the profile form there
(`SlabProfile`, for some `ε η σ₁ σ₂ W`), their union is the image of a
smooth disk.

The proof combines three results.

* `exists_cup_collar`: a collar chart of the top face of the lower disk in
  which the lower disk is the side `0 ≤ t`, that side lies in the upper
  disk, and the points of the lower disk which are limits of points of the
  upper disk outside it are in the inner box of the chart.
* `exists_lens_disk`: the intersection of the two disks is the image of a
  smooth disk.
* `disk_union_of_plate`: the union of two smooth disks whose intersection
  is a smooth disk, along such a collared face.

`disk_union_three_of_profile` is `disk_union_three` with the profile
hypotheses in place of the hypothesis `DiskSlabUnion m`: a smooth disk with
two smooth disks in slab position over it, each with a profile, has a smooth
disk as the union of the three.

The proposition `DiskSlabUnion m` of `MergingNativeDiskSlabUnion.lean`,
which has the set-theoretic clauses of `SlabPosition` only, is not proved
here.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry

variable {m : ℕ} [NeZero m]

/-- **The union of two smooth disks in slab position with a profile is the
image of a smooth disk.** -/
theorem disk_union_of_profile (D₁ D₂ : SmoothDiskEmbedding (m+1))
    {Φ : Ambient m × ℝ → Ambient (m+1)} {R r h h₀ : ℝ}
    (S : SlabPosition D₁.image D₂.image Φ R r h h₀)
    (P : ∃ (ε η : ℝ) (σ₁ σ₂ : ℝ → ℝ) (W : Ambient m → ℝ),
      SlabProfile D₁.image D₂.image Φ R r h ε η σ₁ σ₂ W) :
    ∃ D : SmoothDiskEmbedding (m+1), D.image = D₁.image ∪ D₂.image := by
  obtain ⟨ε,η,σ₁,σ₂,W,Pf⟩ := P
  obtain ⟨c,T₀,T,μ,hT₀,hT,hμ,box,sc,sic,side,inUpper,interface⟩ :=
    exists_cup_collar S Pf D₂.isCompact_image.isClosed
  obtain ⟨L,lens⟩ := exists_lens_disk S Pf
  exact disk_union_of_plate D₁ D₂ L lens c hT₀ hT hμ box sc sic side inUpper interface

/-- **The union of a smooth disk with two smooth disks in slab position
over it, each with a profile.** The first upper disk is disjoint from the
second and from the second box. -/
theorem disk_union_three_of_profile (B E₁ E₂ : SmoothDiskEmbedding (m+1))
    {Φ₁ Φ₂ : Ambient m × ℝ → Ambient (m+1)} {R₁ r₁ h₁ k₁ R₂ r₂ h₂ k₂ : ℝ}
    (S₁ : SlabPosition B.image E₁.image Φ₁ R₁ r₁ h₁ k₁)
    (P₁ : ∃ (ε η : ℝ) (σ₁ σ₂ : ℝ → ℝ) (W : Ambient m → ℝ),
      SlabProfile B.image E₁.image Φ₁ R₁ r₁ h₁ ε η σ₁ σ₂ W)
    (S₂ : SlabPosition B.image E₂.image Φ₂ R₂ r₂ h₂ k₂)
    (P₂ : ∃ (ε η : ℝ) (σ₁ σ₂ : ℝ → ℝ) (W : Ambient m → ℝ),
      SlabProfile B.image E₂.image Φ₂ R₂ r₂ h₂ ε η σ₁ σ₂ W)
    (apart : Disjoint E₁.image E₂.image)
    (offBox : Disjoint E₁.image
      (Φ₂ '' (closedBall (0 : Ambient m) (R₂+r₂) ×ˢ Icc (-h₂) h₂))) :
    ∃ D : SmoothDiskEmbedding (m+1), D.image = B.image ∪ E₁.image ∪ E₂.image := by
  obtain ⟨D₁,hD₁⟩ := disk_union_of_profile B E₁ S₁ P₁
  obtain ⟨ε,η,σ₁,σ₂,W,Pf₂⟩ := P₂
  have S₂' : SlabPosition D₁.image E₂.image Φ₂ R₂ r₂ h₂ k₂ := by
    rw [hD₁]
    exact S₂.union_lower apart offBox
  have P₂' : SlabProfile D₁.image E₂.image Φ₂ R₂ r₂ h₂ ε η σ₁ σ₂ W := by
    rw [hD₁]
    exact Pf₂.union_lower offBox
  obtain ⟨D,hD⟩ := disk_union_of_profile D₁ E₂ S₂' ⟨ε,η,σ₁,σ₂,W,P₂'⟩
  exact ⟨D,by rw [hD,hD₁]⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_union_of_profile,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_union_three_of_profile] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
