import ExtendibilityPaper.SectionNine.MergingNativeFaceCollar
import ExtendibilityPaper.SectionNine.MergingNativeDiskSlabUnion

/-!
# The union of two smooth disks along a collared face

Let `D₁`, `D₂` be smooth disks whose intersection `D₁ ∩ D₂` is a smooth disk
`L`. Let `c` be a collar chart of a face of `D₁`: its source contains the
box `[-T,T] × closedBall 0 (1+μ)`, on which `D₁` is the side `0 ≤ t`, and
the points of that side are in `D₂`. Suppose that every point of `D₁` which
is a limit of points of `D₂ \ D₁` is in the chart image of
`(-T₀,T₀) × ball 0 1` for some `T₀ < T`. Then `D₁ ∪ D₂` is the image of a
smooth disk (`disk_union_of_plate`).

The proof has two steps.

* `exists_plate_diffeomorph`: the disks `D₁` and `L` have the same collared
  face, so by `place_disk_face_collar`, applied to both with the same depth
  factor, there is a diffeomorphism `μ` of the ambient space with
  `μ '' L = D₁` which is the identity on the chart image of
  `[-T₀,T₀] × closedBall 0 1`.
* The map which is `μ` on `L` and the identity on `D₂ \ L` is regular and
  injective on `D₂`, with image `D₁ ∪ D₂`; `exists_disk_comp_local` applies.

No property of the disks other than the two listed is used: no chart of the
second disk, no product structure and no profile.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry
open _root_.ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

/-- **Two smooth disks with a common collared face.** If `D` and `L` are
the side `0 ≤ t` of the same collar chart on the box
`[-T,T] × closedBall 0 (1+μ)`, a diffeomorphism of the ambient space maps
`L` onto `D` and is the identity on the chart image of
`[-T₀,T₀] × closedBall 0 1`. -/
theorem exists_plate_diffeomorph (D L : SmoothDiskEmbedding (m+1))
    (c : OpenPartialHomeomorph P V) {T₀ T μ : ℝ}
    (hT₀ : 0 < T₀) (hT : T₀ < T) (hμ : 0 < μ)
    (box : Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (sideD : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (c p ∈ D.image ↔ 0 ≤ p.1))
    (sideL : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (c p ∈ L.image ↔ 0 ≤ p.1)) :
    ∃ θ : V ≃ₘ[ℝ] V, θ '' L.image = D.image ∧
      ∀ t ∈ Icc (-T₀) T₀, ∀ x ∈ closedBall (0 : E) 1, θ (c (t,x)) = c (t,x) := by
  obtain ⟨κ₁,hκ₁,-,place₁⟩ := place_disk_face_collar D c hT₀ hT hμ box sc sic sideD
    (K := ∅) isCompact_empty (empty_subset _) (empty_disjoint _) 1 (abs_one)
  obtain ⟨κ₂,hκ₂,-,place₂⟩ := place_disk_face_collar L c hT₀ hT hμ box sc sic sideL
    (K := ∅) isCompact_empty (empty_subset _) (empty_disjoint _) 1 (abs_one)
  obtain ⟨A,capA,-,handleA⟩ := place₁ (min κ₁ κ₂) (lt_min hκ₁ hκ₂) (min_le_left _ _)
  obtain ⟨B,capB,-,handleB⟩ := place₂ (min κ₁ κ₂) (lt_min hκ₁ hκ₂) (min_le_right _ _)
  refine ⟨B.trans A.symm,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change A.symm (B z) ∈ D.image
      rw [← capA, A.apply_symm_apply]
      exact (capB z).mpr hz
    · intro hy
      refine ⟨B.symm (A y),?_,?_⟩
      · rw [← capB, B.apply_symm_apply]
        exact (capA y).mpr hy
      · change A.symm (B (B.symm (A y))) = y
        rw [B.apply_symm_apply, A.symm_apply_apply]
  · intro t ht x hx
    change A.symm (B (c (t,x))) = c (t,x)
    rw [handleB t ht x hx, ← handleA t ht x hx, A.symm_apply_apply]

/-- **The union of two smooth disks along a collared face.** -/
theorem disk_union_of_plate (D₁ D₂ L : SmoothDiskEmbedding (m+1))
    (lens : L.image = D₁.image ∩ D₂.image)
    (c : OpenPartialHomeomorph P V) {T₀ T μ : ℝ}
    (hT₀ : 0 < T₀) (hT : T₀ < T) (hμ : 0 < μ)
    (box : Icc (-T) T ×ˢ closedBall (0 : E) (1+μ) ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (side : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (c p ∈ D₁.image ↔ 0 ≤ p.1))
    (inUpper : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), 0 ≤ p.1 → c p ∈ D₂.image)
    (interface : D₁.image ∩ closure (D₂.image \ D₁.image) ⊆
      c '' (Ioo (-T₀) T₀ ×ˢ ball (0 : E) 1)) :
    ∃ D : SmoothDiskEmbedding (m+1), D.image = D₁.image ∪ D₂.image := by
  classical
  have sideL : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0 : E) (1+μ), (c p ∈ L.image ↔ 0 ≤ p.1) := by
    intro p hp
    rw [lens]
    exact ⟨fun h => (side p hp).mp h.1,fun h => ⟨(side p hp).mpr h,inUpper p hp h⟩⟩
  obtain ⟨θ,θimage,θid⟩ :=
    exists_plate_diffeomorph D₁ L c hT₀ hT hμ box sc sic side sideL
  -- the open chart image of the inner box
  let O : Set V := c '' (Ioo (-T₀) T₀ ×ˢ ball (0 : E) 1)
  have innerSub : Ioo (-T₀) T₀ ×ˢ ball (0 : E) 1 ⊆ c.source := fun p hp =>
    box ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
      mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.2])⟩
  have openO : IsOpen O :=
    c.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_ball) innerSub
  have θO : ∀ y ∈ O, θ y = y := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact θid t ⟨ht.1.le,ht.2.le⟩ x (ball_subset_closedBall hx)
  have closedL : IsClosed L.image := L.isCompact_image.isClosed
  have LsubD₁ : L.image ⊆ D₁.image := lens ▸ inter_subset_left
  have LsubD₂ : L.image ⊆ D₂.image := lens ▸ inter_subset_right
  have notL {z : V} (hz : z ∈ D₂.image) (hn : z ∉ L.image) : z ∉ D₁.image := fun h =>
    hn (lens ▸ ⟨h,hz⟩)
  let Tm : V → V := fun z => if z ∈ L.image then θ z else z
  have TL {z : V} (hz : z ∈ L.image) : Tm z = θ z := by simp [Tm, hz]
  have TnL {z : V} (hz : z ∉ L.image) : Tm z = z := by simp [Tm, hz]
  have regular : RegularOn Tm D₂.image := by
    intro y hy
    by_cases hO : y ∈ O
    · refine ⟨id,contDiffAt_id,?_,?_⟩
      · rw [fderiv_id]
        exact injective_id
      · filter_upwards [openO.mem_nhds hO] with z hz _
        by_cases hzL : z ∈ L.image
        · rw [TL hzL, θO z hz]
          rfl
        · rw [TnL hzL]
          rfl
    · by_cases hL : y ∈ L.image
      · have away : y ∉ closure (D₂.image \ D₁.image) := fun h =>
          hO (interface ⟨LsubD₁ hL,h⟩)
        refine ⟨θ,θ.contDiff.contDiffAt,diffeomorph_fderiv_injective θ y,?_⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds away] with z hz hzD
        have hz₁ : z ∈ D₁.image := by
          by_contra hn
          exact hz (subset_closure ⟨hzD,hn⟩)
        exact TL (lens ▸ ⟨hz₁,hzD⟩)
      · refine ⟨id,contDiffAt_id,?_,?_⟩
        · rw [fderiv_id]
          exact injective_id
        · filter_upwards [closedL.isOpen_compl.mem_nhds hL] with z hz _
          rw [TnL hz]
          rfl
  have θmem {z : V} (hz : z ∈ L.image) : θ z ∈ D₁.image := θimage ▸ mem_image_of_mem θ hz
  have inj : InjOn Tm D₂.image := by
    intro z₁ h₁ z₂ h₂ eq
    by_cases l₁ : z₁ ∈ L.image <;> by_cases l₂ : z₂ ∈ L.image
    · rw [TL l₁, TL l₂] at eq
      exact θ.injective eq
    · rw [TL l₁, TnL l₂] at eq
      exact (notL h₂ l₂ (eq ▸ θmem l₁)).elim
    · rw [TnL l₁, TL l₂] at eq
      exact (notL h₁ l₁ (eq ▸ θmem l₂)).elim
    · rwa [TnL l₁, TnL l₂] at eq
  obtain ⟨D,hD⟩ := exists_disk_comp_local D₂ Tm regular inj
  refine ⟨D,?_⟩
  rw [disk_comp_image hD]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases l : z ∈ L.image
    · rw [TL l]
      exact Or.inl (θmem l)
    · rw [TnL l]
      exact Or.inr hz
  · rintro (h₁|h₂)
    · rw [← θimage] at h₁
      obtain ⟨z,hz,rfl⟩ := h₁
      exact ⟨z,LsubD₂ hz,TL hz⟩
    · by_cases l : y ∈ L.image
      · have h₁ : y ∈ D₁.image := LsubD₁ l
        rw [← θimage] at h₁
        obtain ⟨z,hz,rfl⟩ := h₁
        exact ⟨z,LsubD₂ hz,TL hz⟩
      · exact ⟨y,h₂,TnL l⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_plate_diffeomorph,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_union_of_plate] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
