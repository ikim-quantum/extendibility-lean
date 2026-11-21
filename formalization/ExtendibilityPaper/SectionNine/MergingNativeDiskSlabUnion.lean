import ExtendibilityPaper.SectionNine.MergingNativeRoundSourceDisk
import ExtendibilityPaper.SectionNine.MergingSmoothMin

/-!
# Two smooth disks in slab position: the statement of their union

This file states one proposition of differential topology, `DiskSlabUnion`,
and proves one formal consequence of it. **The proposition is not proved
here, and nothing in this file proves `NativeThirdFilling`.**

Two closed sets `D₁`, `D₂` of the ambient space are in *slab position* in a
box chart `Φ` on `closedBall 0 (R+r) × [-h,h]` (`SlabPosition`) when

* in the box both lie in the round cylinder `‖v‖ ≤ R`, the set `D₁` is the
  region below a graph and does not reach the top of the box, the set `D₂`
  is the region above a graph and does not reach the bottom;
* both contain the product slab `closedBall 0 R × [-h₀,h₀]`;
* they meet only in the chart image of the cylinder.

`DiskSlabUnion m` says that the union of two smooth disks of dimension
`m+1` in slab position is the image of a smooth disk. In the box the union
is the whole cylinder, so it is a compact domain with smooth boundary, and
it is the boundary connected sum of the part of `D₁` below the level `0`
and the part of `D₂` above it along the flat disk `Φ (closedBall 0 R × 0)`.

`SlabProfile` records the profile form which the native instances have in
addition: in the box both sets are sublevel sets of a regularized maximum of
a height function and one wall function of the cross-section. It is a
separate structure; `SlabPosition` does not contain it.

`disk_union_three`: given `DiskSlabUnion m`, a smooth disk with two smooth
disks in slab position over it, in two boxes, the second box and the second
disk being disjoint from the first disk, has a smooth disk as the union of
the three. This is the form of the union of the closed unit ball with the
two everted ends of the native merging material.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry

variable {m : ℕ}

/-- Slab position of a lower set `D₁` and an upper set `D₂` in the box chart
`Φ` on `closedBall 0 (R+r) × [-h,h]`, with common product slab of half
height `h₀`. -/
structure SlabPosition (D₁ D₂ : Set (Ambient (m+1))) (Φ : Ambient m × ℝ → Ambient (m+1))
    (R r h h₀ : ℝ) : Prop where
  hR : 0 < R
  hr : 0 < r
  hh₀ : 0 < h₀
  hh : h₀ < h
  smooth : ContDiff ℝ ∞ Φ
  inj : InjOn Φ (closedBall (0 : Ambient m) (R+r) ×ˢ Icc (-h) h)
  regular : ∀ p ∈ closedBall (0 : Ambient m) (R+r) ×ˢ Icc (-h) h, Injective (fderiv ℝ Φ p)
  /-- In the box the lower set is in the cylinder, below the top, and
  contains the segment below each of its points. -/
  lower : ∀ v t, ‖v‖ ≤ R + r → t ∈ Icc (-h) h → Φ (v,t) ∈ D₁ →
    ‖v‖ ≤ R ∧ t < h ∧ ∀ t' ∈ Icc (-h) t, Φ (v,t') ∈ D₁
  /-- In the box the upper set is in the cylinder, above the bottom, and
  contains the segment above each of its points. -/
  upper : ∀ v t, ‖v‖ ≤ R + r → t ∈ Icc (-h) h → Φ (v,t) ∈ D₂ →
    ‖v‖ ≤ R ∧ -h < t ∧ ∀ t' ∈ Icc t h, Φ (v,t') ∈ D₂
  /-- The common product slab. -/
  slab : ∀ v t, ‖v‖ ≤ R → t ∈ Icc (-h₀) h₀ → Φ (v,t) ∈ D₁ ∩ D₂
  /-- The two sets meet only in the chart image of the cylinder. -/
  meet : D₁ ∩ D₂ ⊆ Φ '' (closedBall (0 : Ambient m) R ×ˢ Icc (-h) h)

/-- **The union of two smooth disks in slab position is a smooth disk.**
This proposition is stated, not proved. -/
def DiskSlabUnion (m : ℕ) [NeZero (m+1)] : Prop :=
  ∀ (D₁ D₂ : SmoothDiskEmbedding (m+1)) (Φ : Ambient m × ℝ → Ambient (m+1)) (R r h h₀ : ℝ),
    SlabPosition D₁.image D₂.image Φ R r h h₀ →
    ∃ D : SmoothDiskEmbedding (m+1), D.image = D₁.image ∪ D₂.image

/-- Slab position is kept when a set disjoint from the upper set and from
the box is added to the lower set. -/
theorem SlabPosition.union_lower {D₁ D₂ X : Set (Ambient (m+1))}
    {Φ : Ambient m × ℝ → Ambient (m+1)} {R r h h₀ : ℝ} (S : SlabPosition D₁ D₂ Φ R r h h₀)
    (offUpper : Disjoint X D₂)
    (offBox : Disjoint X (Φ '' (closedBall (0 : Ambient m) (R+r) ×ˢ Icc (-h) h))) :
    SlabPosition (D₁ ∪ X) D₂ Φ R r h h₀ where
  hR := S.hR
  hr := S.hr
  hh₀ := S.hh₀
  hh := S.hh
  smooth := S.smooth
  inj := S.inj
  regular := S.regular
  lower := by
    intro v t hv ht hmem
    have inBox : Φ (v,t) ∈ Φ '' (closedBall (0 : Ambient m) (R+r) ×ˢ Icc (-h) h) :=
      ⟨(v,t),⟨mem_closedBall_zero_iff.mpr hv,ht⟩,rfl⟩
    rcases hmem with h₁|hX
    · obtain ⟨a,b,c⟩ := S.lower v t hv ht h₁
      exact ⟨a,b,fun t' ht' => Or.inl (c t' ht')⟩
    · exact (disjoint_left.mp offBox hX inBox).elim
  upper := S.upper
  slab := fun v t hv ht => ⟨Or.inl (S.slab v t hv ht).1,(S.slab v t hv ht).2⟩
  meet := by
    rintro y ⟨h₁|hX,h₂⟩
    · exact S.meet ⟨h₁,h₂⟩
    · exact (disjoint_left.mp offUpper hX h₂).elim

/-- The profile form of two sets in a box chart `Φ`: in the box the lower
set is the nonpositive set of `smoothMax ε (σ₁ t) (W v)` and the upper set is
the nonpositive set of `smoothMax ε (σ₂ t) (W v)`, for a wall function `W`
of the cross-section which is nonpositive exactly on the round ball of
radius `R`, smooth near its rim zone `-η ≤ W` and regular at its zeros, and
for height functions `σ₁` increasing and `σ₂` decreasing. -/
structure SlabProfile (D₁ D₂ : Set (Ambient (m+1))) (Φ : Ambient m × ℝ → Ambient (m+1))
    (R r h ε η : ℝ) (σ₁ σ₂ : ℝ → ℝ) (W : Ambient m → ℝ) : Prop where
  hε : 0 < ε
  hη : 3*ε ≤ η
  continuousW : Continuous W
  /-- In the cross-section of the box the wall function is nonpositive
  exactly on the round ball. -/
  wall : ∀ v, ‖v‖ ≤ R + r → (W v ≤ 0 ↔ ‖v‖ ≤ R)
  /-- The wall function is smooth on an open set which contains the rim
  zone of the round ball. -/
  smoothW : ∃ Ω : Set (Ambient m), IsOpen Ω ∧ {v | ‖v‖ ≤ R ∧ -η ≤ W v} ⊆ Ω ∧
    ContDiffOn ℝ ∞ W Ω
  /-- The wall function is regular at its zeros in the round ball. -/
  regularW : ∀ v, ‖v‖ ≤ R → W v = 0 → fderiv ℝ W v ≠ 0
  smooth₁ : ContDiff ℝ ∞ σ₁
  increasing : ∀ t ∈ Icc (-h) h, 0 < deriv σ₁ t
  smooth₂ : ContDiff ℝ ∞ σ₂
  decreasing : ∀ t ∈ Icc (-h) h, deriv σ₂ t < 0
  lower : ∀ v t, ‖v‖ ≤ R + r → t ∈ Icc (-h) h →
    (Φ (v,t) ∈ D₁ ↔ smoothMax ε (σ₁ t) (W v) ≤ 0)
  upper : ∀ v t, ‖v‖ ≤ R + r → t ∈ Icc (-h) h →
    (Φ (v,t) ∈ D₂ ↔ smoothMax ε (σ₂ t) (W v) ≤ 0)

/-- The profile form is kept when a set disjoint from the box is added to
the lower set. -/
theorem SlabProfile.union_lower {D₁ D₂ X : Set (Ambient (m+1))}
    {Φ : Ambient m × ℝ → Ambient (m+1)} {R r h ε η : ℝ} {σ₁ σ₂ : ℝ → ℝ} {W : Ambient m → ℝ}
    (S : SlabProfile D₁ D₂ Φ R r h ε η σ₁ σ₂ W)
    (offBox : Disjoint X (Φ '' (closedBall (0 : Ambient m) (R+r) ×ˢ Icc (-h) h))) :
    SlabProfile (D₁ ∪ X) D₂ Φ R r h ε η σ₁ σ₂ W where
  hε := S.hε
  hη := S.hη
  continuousW := S.continuousW
  wall := S.wall
  smoothW := S.smoothW
  regularW := S.regularW
  smooth₁ := S.smooth₁
  increasing := S.increasing
  smooth₂ := S.smooth₂
  decreasing := S.decreasing
  lower := by
    intro v t hv ht
    rw [← S.lower v t hv ht]
    constructor
    · rintro (h₁|hX)
      · exact h₁
      · exact (disjoint_left.mp offBox hX
          ⟨(v,t),⟨mem_closedBall_zero_iff.mpr hv,ht⟩,rfl⟩).elim
    · exact Or.inl
  upper := S.upper

/-- **The union of a smooth disk with two smooth disks in slab position
over it**, given `DiskSlabUnion`. The first upper disk is disjoint from the
second and from the second box. -/
theorem disk_union_three [NeZero (m+1)] (union : DiskSlabUnion m)
    (B E₁ E₂ : SmoothDiskEmbedding (m+1))
    {Φ₁ Φ₂ : Ambient m × ℝ → Ambient (m+1)} {R₁ r₁ h₁ k₁ R₂ r₂ h₂ k₂ : ℝ}
    (S₁ : SlabPosition B.image E₁.image Φ₁ R₁ r₁ h₁ k₁)
    (S₂ : SlabPosition B.image E₂.image Φ₂ R₂ r₂ h₂ k₂)
    (apart : Disjoint E₁.image E₂.image)
    (offBox : Disjoint E₁.image
      (Φ₂ '' (closedBall (0 : Ambient m) (R₂+r₂) ×ˢ Icc (-h₂) h₂))) :
    ∃ D : SmoothDiskEmbedding (m+1), D.image = B.image ∪ E₁.image ∪ E₂.image := by
  obtain ⟨D₁,hD₁⟩ := union B E₁ Φ₁ R₁ r₁ h₁ k₁ S₁
  have S₂' : SlabPosition D₁.image E₂.image Φ₂ R₂ r₂ h₂ k₂ := by
    rw [hD₁]
    exact S₂.union_lower apart offBox
  obtain ⟨D,hD⟩ := union D₁ E₂ Φ₂ R₂ r₂ h₂ k₂ S₂'
  exact ⟨D,by rw [hD,hD₁]⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.SlabPosition.union_lower,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.SlabProfile.union_lower,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_union_three] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
