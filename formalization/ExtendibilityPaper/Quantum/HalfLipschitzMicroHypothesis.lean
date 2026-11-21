import ExtendibilityPaper.Geometry.HalfLipschitzPointProvenance
import ExtendibilityPaper.Quantum.GeometricGlobalSource

/-!
# The paired-hemisphere microscopic hypothesis

The tests use each pair's literal full configuration marginal of the supplied
global state. Concrete scheduled recipes are proved members of this family,
so their existing microscopic hypothesis follows without changing any state,
scale, source support, or physical region.
-/

noncomputable section
namespace ExtendibilityPaper
open Geometry Geometry.MicroRecipe
universe u

/-- Full-reference microscopic extendibility for actual half-Lipschitz pairs
in every positive ambient dimension. -/
abbrev HalfLipschitzMicroExtendible {n : ℕ}
    (H : AmbientSpinSystem.{0,u} (Ambient (n+1)))
    (g : GlobalState H.siteBasis) (micro r : ℝ) : Prop :=
  GlobalSource.IsExtendible g (halfLipschitzConfigurations n micro r)

namespace HalfLipschitzMicroExtendible
variable {n : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient (n+1))}
  {g : GlobalState H.siteBasis} {micro r : ℝ}

/-- Every existing scheduled test is one of the actual paired-hemisphere
tests, with exactly the same full reference state. -/
theorem native (h : HalfLipschitzMicroExtendible H g micro r) :
    MicroExtendible H g micro r :=
  h.mono (standardScheduledConfigurations_subset_halfLipschitzConfigurations n micro r)

end HalfLipschitzMicroExtendible
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.HalfLipschitzMicroExtendible,
      ``ExtendibilityPaper.HalfLipschitzMicroExtendible.native] do
    unless (←getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
