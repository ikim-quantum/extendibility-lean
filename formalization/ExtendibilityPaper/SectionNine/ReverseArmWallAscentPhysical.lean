import ExtendibilityPaper.SectionNine.ReverseArmWallAscentLens

/-! # Horizontal normal of the physical replacement disk

The physical replacement disk is a similarity image of the normalized lens
disk. Straight segments of the boundary sphere are transported by the
similarity, so every unit normal of the physical disk at a point of the side
band is orthogonal to the rotated vertical unit. Together with the
scale-free ascent direction this gives the common ascent of a height and a
slab definer at physical scale once the height has vertical derivative one
and horizontal derivative at most one there. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmWallAscent
open ExtendibilityPaper.Geometry RoundBall SmoothedRoundedLens ReverseCompletedArm
  ReverseUniformCompletedArm ReverseArmPhysicalDefiners

section Similarity
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (c : Ambient d) (s : ℝ) (hs : 0 < s)
  (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)

/-- A similarity transports a straight segment of the boundary sphere. -/
theorem similarity_segment (x : Boundary d) (e : Ambient d) {ε : ℝ}
    (hseg : ∀ t : ℝ, |t| < ε → F.boundaryMap x + t • e ∈ range F.boundaryMap) :
    ∀ t : ℝ, |t| < s*ε → (F.similarity c s hs L).boundaryMap x + t • L e ∈
      range (F.similarity c s hs L).boundaryMap := by
  intro t ht
  have hts : |t/s| < ε := by
    rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    linarith
  obtain ⟨y,hy⟩ := hseg (t/s) hts
  refine ⟨y,?_⟩
  rw [SmoothDiskEmbedding.similarity_boundaryMap, SmoothDiskEmbedding.similarity_boundaryMap, hy,
    map_add, map_smul, smul_add, smul_smul, mul_div_cancel₀ t hs.ne', add_assoc]

end Similarity

section Lens
variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "F₀" => diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb

/-- At physical scale the unit normal of the replacement disk is orthogonal
to the rotated vertical unit on the side band. -/
theorem physical_normal_horizontal (c : Ambient (d+1)) (s : ℝ) (hs : 0 < s)
    (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1))
    (normal : ((F₀).similarity c s hs L).toImmersedRegion.UnitNormal) {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube ((F₀).similarity c s hs L).toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R))
    (hR : 0 < R) (x : Boundary (d+1)) (p : W) (hp : (F₀).boundaryMap x = ambientEquiv d p)
    (hband : p ∈ sideBand d ρ hρ f g hf hg η b) :
    ⟪normal.map x,L (verticalUnit d)⟫_ℝ = 0 :=
  normal_orthogonal_of_segment ((F₀).similarity c s hs L) normal hTube hR x (L (verticalUnit d))
    (mul_pos hs (half_pos hη))
    (similarity_segment (F₀) c s hs L x (verticalUnit d)
      (diskEmbedding_side_segment d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x p hp hband))

end Lens

end ExtendibilityPaper.SectionNine.ReverseArmWallAscent

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.similarity_segment,
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.physical_normal_horizontal] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmWallAscent.physical_normal_horizontal
