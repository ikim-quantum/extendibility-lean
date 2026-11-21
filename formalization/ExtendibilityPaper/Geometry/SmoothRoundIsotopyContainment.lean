import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer

/-! # The roundification support ball contains the entire original hole

A point outside the fixed support stays fixed. It therefore cannot belong
to a body whose terminal image can be made arbitrarily small about the
support center. This derives actual containment in the same support ball.
-/
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundIsotopy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Roundifiable.exists_support_cover {S O : Set E} {c : E}
    (hround : Roundifiable S O c) :
    ∃ B : ℝ, 0<B ∧ S⊆ball c B ∧ ∀ ε : ℝ, 0<ε →
      ∃ r : ℝ, 0<r ∧ r<ε ∧ ∃ H : ℝ→E ≃ₘ[ℝ] E,
        ContDiff ℝ ∞ (fun p : ℝ×E => H p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ×E => (H p.1).symm p.2) ∧
        (∀ x, H 0 x=x) ∧ H 1 '' S=closedBall c r ∧ H 1 '' O=ball c r ∧
        (∀ u x, x∉ball c B → H u x=x) := by
  obtain ⟨B,hB,h⟩ := hround
  refine ⟨B,hB,?_,h⟩
  obtain ⟨r,_,hr,H,_,_,_,hclosed,_,hfix⟩ := h (B/2) (half_pos hB)
  intro x hx
  by_contra hn
  have hxin : H 1 x∈closedBall c r := hclosed ▸ mem_image_of_mem (H 1) hx
  rw [hfix 1 x hn] at hxin
  have hd : dist x c≤r := mem_closedBall.mp hxin
  have hn' : B≤dist x c := le_of_not_gt (fun he => hn (mem_ball.mpr he))
  linarith

end ExtendibilityPaper.Geometry.SmoothRoundIsotopy

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothRoundIsotopy.Roundifiable.exists_support_cover
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
