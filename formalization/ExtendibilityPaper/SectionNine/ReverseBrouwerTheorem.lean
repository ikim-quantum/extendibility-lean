import ExtendibilityPaper.SectionNine.ReverseBrouwer
import ExtendibilityPaper.SectionNine.ReverseScaledStandard

/-! Theorem 9.13 for the manuscript family.

The family is `BrouwerFrontend.configurations n r₀ r₁`, the configurations
of all half-Lipschitz pairs of radius `r₁` at thickness `r₀` with the
interior defined by the integer linking degree, in physical dimension
`n+1`.

Statement, for `n=n₀+1`. For every bound `ρ` there is a threshold `s*`,
depending only on the dimension and on `ρ`, chosen before the spin system,
the state and the scales, such that: if `0<r₀`, `0<r₁`,
`r₀≤microscopic*r₁`, `r₁≤r₂≤ρ*r₀`, the global state is extendible on
`BrouwerFrontend.configurations n r₀ r₁`, and the dimension of unit balls
is uniformly bounded, then for every `s≥s*` the state is extendible and
reverse extendible on `BrouwerFrontend.configurations n (s*r₀) (s*r₁)`.
The reference of each configuration is the reduced global state on its
own finite site labels.

No geometric hypothesis remains: the presentation of the doubled sources
is `ReversePhysical.certifiedSourcesPresented`.

Dimension one. `reverse_extendible_of_ne_zero` states the theorem in the
indexing of `BrouwerFrontend` under the hypothesis `n≠0`. For `n=0` the
family consists of the configurations of pairs of points on a line. That
case is proved in `ReverseLine.lean`
(`ReverseLine.reverse_extendible_at_manuscript_scales`), and
`ReverseLineAllDimensions.lean` joins the two cases as
`reverse_extendible_all_dimensions`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
namespace ExtendibilityPaper.SectionNine.ReverseBrouwer
open ExtendibilityPaper.Geometry FiniteSystem ReversePhysical
universe u

/-- The doubled sources of the certified arms are presented. -/
theorem sourcesPresented (n₀ : ℕ) : SourcesPresented n₀ :=
  fun Z => certifiedSourcesPresented n₀ Z

/-- The threshold constant is that of the scheduled family. -/
theorem scaleThreshold_eq (n₀ : ℕ) : scaleThreshold n₀=commonThreshold n₀ := rfl

/-- Reverse extendibility on the manuscript family contains reverse
extendibility on the scheduled family. -/
theorem MicroReverseExtendible.scheduled {n₀ : ℕ}
    {H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))} {σ : GlobalState H.siteBasis}
    {a R : ℝ} (h : MicroReverseExtendible (n:=n₀+1) H σ a R) :
    ReversePhysical.MicroReverseExtendible H σ a R := by
  intro q hq hbound
  refine h q ?_ hbound
  rw [BrouwerFrontend.configurations_eq]
  exact MicroRecipe.standardScheduledConfigurations_subset_halfLipschitzConfigurations (n₀+1) a R hq

/-- **Theorem 9.13** for the manuscript family in physical dimension
`n₀+2`. -/
theorem reverse_extendible_at_manuscript_scales (n₀ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧ sStar=scaleThreshold n₀*ρ ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (σ : GlobalState H.siteBasis)
        {r₀ r₁ r₂ : ℝ}, 0 < r₀ → 0 < r₁ →
        r₀≤(MainScales.constants (n₀+2)).microscopic*r₁ → r₁≤r₂ → r₂≤ρ*r₀ →
        BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ r₀ r₁ →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ s : ℝ, sStar ≤ s →
          BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ (s*r₀) (s*r₁) ∧
            MicroReverseExtendible (n:=n₀+1) H σ (s*r₀) (s*r₁) :=
  scaled_of_presented n₀ (sourcesPresented n₀) hρ

/-- Theorem 9.13 for every half-Lipschitz pair: reverse extendibility of
the reduced global state on the site labels of the configuration of the
pair with its degree-defined interior. -/
theorem pair_reverse_extendible_at_manuscript_scales (n₀ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n₀+2))) (σ : GlobalState H.siteBasis)
        {r₀ r₁ r₂ : ℝ}, 0 < r₀ → 0 < r₁ →
        r₀≤(MainScales.constants (n₀+2)).microscopic*r₁ → r₁≤r₂ → r₂≤ρ*r₀ →
        BrouwerFrontend.MicroExtendible (n:=n₀+1) H σ r₀ r₁ →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ s : ℝ, sStar ≤ s → ∀ (p : MicroRecipe.HalfLipschitzPair (n₀+1) (s*r₁))
          (hq : Bornology.IsBounded (BrouwerFrontend.pairConfiguration p (s*r₀)).support),
          ReverseExtendible ((QChannel.reindex
            (((BrouwerFrontend.pairConfiguration p (s*r₀)).ambientConfiguration H
              hq).supportCoordinates H.siteBasis)).mapState
            (σ.state ((BrouwerFrontend.pairConfiguration p (s*r₀)).ambientConfiguration H
              hq).support)) := by
  obtain ⟨sStar,hStar,-,all⟩ := reverse_extendible_at_manuscript_scales.{u} n₀ hρ
  refine ⟨sStar,hStar,?_⟩
  intro H σ r₀ r₁ r₂ h₀ h₁ small hier bound extendible D dim s hs p hq
  exact (all H σ h₀ h₁ small hier bound extendible D dim s hs).2
    (BrouwerFrontend.pairConfiguration p (s*r₀)) ⟨p,rfl⟩ hq

/-- Theorem 9.13 in the indexing of `BrouwerFrontend`: physical dimension
`n+1`, every dimension except one. -/
theorem reverse_extendible_of_ne_zero (n : ℕ) (hn : n≠0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ sStar : ℝ, 0 < sStar ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (n+1))) (σ : GlobalState H.siteBasis)
        {r₀ r₁ r₂ : ℝ}, 0 < r₀ → 0 < r₁ →
        r₀≤(MainScales.constants (n+1)).microscopic*r₁ → r₁≤r₂ → r₂≤ρ*r₀ →
        BrouwerFrontend.MicroExtendible H σ r₀ r₁ →
        ∀ D : ℕ, (∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) →
        ∀ s : ℝ, sStar ≤ s →
          BrouwerFrontend.MicroExtendible H σ (s*r₀) (s*r₁) ∧
            MicroReverseExtendible H σ (s*r₀) (s*r₁) := by
  obtain ⟨n₀,rfl⟩ : ∃ n₀ : ℕ, n=n₀+1 := ⟨n-1,by omega⟩
  obtain ⟨sStar,hStar,-,all⟩ := reverse_extendible_at_manuscript_scales.{u} n₀ hρ
  exact ⟨sStar,hStar,all⟩

end ExtendibilityPaper.SectionNine.ReverseBrouwer

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseBrouwer.sourcesPresented,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.MicroReverseExtendible.scheduled,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_extendible_at_manuscript_scales,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.pair_reverse_extendible_at_manuscript_scales,
      ``ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_extendible_of_ne_zero] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_extendible_at_manuscript_scales
#print axioms ExtendibilityPaper.SectionNine.ReverseBrouwer.reverse_extendible_of_ne_zero
