import ExtendibilityPaper.Degree.BrouwerInstance
import ExtendibilityPaper.MainManuscriptLargeScale

/-! # Manuscript configurations with the constructed integer Brouwer degree

These public definitions fix the actual determinant-integral degree internally.
They require neither an abstract degree theory nor a replacement notion of
interior. The proved comparison lemmas retain every original physical region.
-/

noncomputable section

namespace ExtendibilityPaper.BrouwerFrontend

open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.MicroRecipe

universe u

/-- The constructed integer degree in positive physical dimension. -/
abbrev degree (n : ℕ) : SphereDegree (Ambient (n + 1)) :=
  Degree.brouwerDegree (Ambient (n + 1))

/-- The manuscript's full microscopic family, using integer linking degree. -/
abbrev configurations (n : ℕ) (a R : ℝ) : Set (Configuration (Ambient (n + 1))) :=
  manuscriptConfigurations n (degree n) a R

/-- The full configuration associated to a half-Lipschitz hemisphere pair and
thickness `a`, with its interior defined by the constructed linking degree. -/
abbrev pairConfiguration {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R) (a : ℝ) :
    Configuration (Ambient (n + 1)) :=
  manuscriptPairConfiguration (degree n) p a

/-- The configuration of a smooth embedded disk, with equator `i` and
thickness `a`, using the same constructed degree as `configurations`. -/
abbrev smoothConfiguration {n : ℕ} (F : SmoothDiskEmbedding (n + 1))
    (i : Fin (n + 1)) (a : ℝ) : Configuration (Ambient (n + 1)) :=
  F.manuscriptSmoothConfiguration (degree n) i a

/-- Microscopic extendibility of the original global-state marginal on every
configuration in the manuscript family. -/
abbrev MicroExtendible {n : ℕ} (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
    (g : GlobalState H.siteBasis) (micro r : ℝ) : Prop :=
  ManuscriptLargeScale.ManuscriptMicroExtendible (degree n) H g micro r

/-- Finite-source extendibility, tested on each configuration whose full
geometric support lies in `U`, using the corresponding marginal of `σ`. -/
abbrev FiniteExtendible {n : ℕ} {H : AmbientSpinSystem.{0, u} (Ambient (n + 1))}
    {U : Set (Ambient (n + 1))} (hU : Bornology.IsBounded U)
    (σ : H.RegionState U hU) (micro r : ℝ) : Prop :=
  FiniteSource.IsExtendible hU σ (configurations n micro r)

/-- The degree-defined family agrees exactly with the geometric
half-Lipschitz family, including all four physical regions. -/
theorem configurations_eq (n : ℕ) (a R : ℝ) :
    configurations n a R = halfLipschitzConfigurations n a R :=
  manuscriptConfigurations_eq n (degree n) a R

/-- For a smooth embedded disk, the linking-degree and geometric recipes
give the same configuration. -/
theorem smoothConfiguration_eq {n : ℕ} (F : SmoothDiskEmbedding (n + 1))
    (i : Fin (n + 1)) (a : ℝ) : smoothConfiguration F i a = F.configuration i a :=
  F.manuscriptSmoothConfiguration_eq (degree n) i a

/-- Global microscopic extendibility is unchanged by the exact comparison
between the degree-defined and geometric configuration families. -/
theorem microExtendible_iff {n : ℕ} (H : AmbientSpinSystem.{0, u} (Ambient (n + 1)))
    (g : GlobalState H.siteBasis) (micro r : ℝ) :
    MicroExtendible H g micro r ↔ HalfLipschitzMicroExtendible H g micro r :=
  ManuscriptLargeScale.manuscriptMicroExtendible_iff (degree n) H g micro r

/-- The same configuration comparison preserves the full finite-source
extendibility hypothesis. -/
theorem finiteExtendible_iff {n : ℕ} {H : AmbientSpinSystem.{0, u} (Ambient (n + 1))}
    {U : Set (Ambient (n + 1))} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (micro r : ℝ) :
    FiniteExtendible hU σ micro r ↔
      FiniteSource.IsExtendible hU σ (halfLipschitzConfigurations n micro r) :=
  ManuscriptLargeScale.manuscriptFiniteExtendible_iff (degree n) hU σ micro r

end ExtendibilityPaper.BrouwerFrontend

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.BrouwerFrontend.degree,
      ``ExtendibilityPaper.BrouwerFrontend.configurations,
      ``ExtendibilityPaper.BrouwerFrontend.pairConfiguration,
      ``ExtendibilityPaper.BrouwerFrontend.smoothConfiguration,
      ``ExtendibilityPaper.BrouwerFrontend.MicroExtendible,
      ``ExtendibilityPaper.BrouwerFrontend.FiniteExtendible,
      ``ExtendibilityPaper.BrouwerFrontend.configurations_eq,
      ``ExtendibilityPaper.BrouwerFrontend.smoothConfiguration_eq,
      ``ExtendibilityPaper.BrouwerFrontend.microExtendible_iff,
      ``ExtendibilityPaper.BrouwerFrontend.finiteExtendible_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
