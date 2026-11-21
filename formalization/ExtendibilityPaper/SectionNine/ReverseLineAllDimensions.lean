import ExtendibilityPaper.SectionNine.ReverseLine
import ExtendibilityPaper.SectionNine.ReverseBrouwerTheorem

/-! # Theorem 9.13 in every physical dimension

`ReverseBrouwer.reverse_extendible_of_ne_zero` is the theorem in physical
dimension `n+1` for `n≠0`. `ReverseLine.reverse_extendible_at_manuscript_scales`
is the theorem on a line, `n=0`. The statement below joins them in the
indexing of `BrouwerFrontend`, with no hypothesis on `n`.

The two cases have different proofs and different thresholds. On a line
the threshold is `MainLargerMicroScales.C 1*ρ` and the bound on the
dimension of unit balls is not used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
namespace ExtendibilityPaper.SectionNine.ReverseBrouwer
open ExtendibilityPaper.Geometry FiniteSystem
universe u

/-- The predicate of `ReverseLine` is the predicate of this namespace on a
line. -/
theorem microReverseExtendible_line_iff (H : AmbientSpinSystem.{0,u} (Geometry.Ambient 1))
    (σ : GlobalState H.siteBasis) (a R : ℝ) :
    ReverseLine.MicroReverseExtendible H σ a R ↔ MicroReverseExtendible (n:=0) H σ a R :=
  Iff.rfl

/-- On a line, extendibility on the manuscript family gives reverse
extendibility on the same family, at every thickness and every radius. -/
theorem MicroReverseExtendible.of_extendible_line
    {H : AmbientSpinSystem.{0,u} (Geometry.Ambient 1)} {σ : GlobalState H.siteBasis} {a R : ℝ}
    (h : BrouwerFrontend.MicroExtendible (n:=0) H σ a R) :
    MicroReverseExtendible (n:=0) H σ a R :=
  ReverseLine.reverse_of_extendible H σ h

/-- **Theorem 9.13** in the indexing of `BrouwerFrontend`: physical
dimension `n+1`, every `n`. -/
theorem reverse_extendible_all_dimensions (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n+1))) (σ : GlobalState H.siteBasis)
        {r₀ r₁ r₂ : ℝ}, 0 < r₀ → 0 < r₁ →
        r₀ ≤ (MainScales.constants (n+1)).microscopic*r₁ → r₁ ≤ r₂ → r₂ ≤ ρ*r₀ →
        BrouwerFrontend.MicroExtendible H σ r₀ r₁ →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) →
        ∀ s : ℝ, sStar ≤ s →
          BrouwerFrontend.MicroExtendible H σ (s*r₀) (s*r₁) ∧
            MicroReverseExtendible H σ (s*r₀) (s*r₁) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨sStar,hStar,-,all⟩ := ReverseLine.reverse_extendible_at_manuscript_scales.{u} hρ
    exact ⟨sStar,hStar,fun H σ _ _ _ h₀ h₁ small hier bound extendible _ _ s hs =>
      all H σ h₀ h₁ small hier bound extendible s hs⟩
  · exact reverse_extendible_of_ne_zero n hn.ne' hρ

end ExtendibilityPaper.SectionNine.ReverseBrouwer

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.microReverseExtendible_line_iff,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.MicroReverseExtendible.of_extendible_line,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_extendible_all_dimensions] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_extendible_all_dimensions
