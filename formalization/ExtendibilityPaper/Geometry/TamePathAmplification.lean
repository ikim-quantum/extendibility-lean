import ExtendibilityPaper.Geometry.TameDilationPath
import ExtendibilityPaper.Geometry.TameFamilyAmplification
import Mathlib.Topology.Connected.PathConnected

/-! A deformation controlled at a smaller positive scale can be amplified to
a fixed larger scale while keeping its original endpoints. The endpoint
corrections are actual dilation paths, so no relative stationarity is asserted. -/
noncomputable section
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R Q : ℝ}

/-- Amplifying a restricted endpoint is exactly the dilation used to connect
it to the original endpoint, including its canonical outward normal. -/
theorem amplifyTo_restrictScale_eq_dilationAt (p : Point b Q)
    (hR : 0 < R) (hRQ : R ≤ Q) :
    amplifyTo hR Q p.positive (p.restrictScale hR hRQ) =
      p.dilationAt (amplifyFactor R Q) (one_le_amplifyFactor R Q) := by
  apply eq_of_immersion_eq
  have hm : (amplifyTo hR Q p.positive (p.restrictScale hR hRQ)).f.map =
      (p.dilationAt (amplifyFactor R Q) (one_le_amplifyFactor R Q)).f.map := by
    ext x
    simp only [amplifyTo_map, dilationAt_map]
    rfl
  have hb : (amplifyTo hR Q p.positive (p.restrictScale hR hRQ)).f.boundary =
      (p.dilationAt (amplifyFactor R Q) (one_le_amplifyFactor R Q)).f.boundary := rfl
  cases h₁ : (amplifyTo hR Q p.positive (p.restrictScale hR hRQ)).f
  cases h₂ : (p.dilationAt (amplifyFactor R Q) (one_le_amplifyFactor R Q)).f
  simp only [h₁, h₂] at hm hb
  cases hb
  cases hm
  rfl

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]

/-- The amplified middle path, with its endpoints identified literally with
the dilated original parameters. -/
def amplifyPathMiddle (hR : 0 < R) (hRQ : R ≤ Q) {p₀ p₁ : Point b Q}
    (γ : Path (p₀.restrictScale hR hRQ) (p₁.restrictScale hR hRQ)) :
    Path (p₀.dilationAt (amplifyFactor R Q) (one_le_amplifyFactor R Q))
      (p₁.dilationAt (amplifyFactor R Q) (one_le_amplifyFactor R Q)) :=
  (γ.map (continuous_amplifyTo hR Q p₀.positive)).cast
    (amplifyTo_restrictScale_eq_dilationAt p₀ hR hRQ).symm
    (amplifyTo_restrictScale_eq_dilationAt p₁ hR hRQ).symm

@[simp] theorem amplifyPathMiddle_map (hR : 0 < R) (hRQ : R ≤ Q)
    {p₀ p₁ : Point b Q}
    (γ : Path (p₀.restrictScale hR hRQ) (p₁.restrictScale hR hRQ))
    (t : unitInterval) (x : M) :
    (amplifyPathMiddle hR hRQ γ t).f.map x =
      amplifyFactor R Q • (γ t).f.map x :=
  amplifyTo_map hR Q p₀.positive (γ t) x

/-- Scale the whole deformation up and join the original endpoints by their
genuine dilation paths. Every point of the result is tame at scale `Q`. -/
def amplifyPath (hR : 0 < R) (hRQ : R ≤ Q) {p₀ p₁ : Point b Q}
    (γ : Path (p₀.restrictScale hR hRQ) (p₁.restrictScale hR hRQ)) : Path p₀ p₁ :=
  ((p₀.dilationPath (amplifyFactor R Q) (one_le_amplifyFactor R Q)).trans
    (amplifyPathMiddle hR hRQ γ)).trans
      (p₁.dilationPath (amplifyFactor R Q) (one_le_amplifyFactor R Q)).symm

/-- The corresponding existence statement has no additional comparison or
uniform-radius assumption beyond the supplied smaller-scale path. -/
theorem joined_of_restrictScale_joined (hR : 0 < R) (hRQ : R ≤ Q)
    {p₀ p₁ : Point b Q}
    (h : Joined (p₀.restrictScale hR hRQ) (p₁.restrictScale hR hRQ)) : Joined p₀ p₁ :=
  ⟨amplifyPath hR hRQ h.somePath⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyTo_restrictScale_eq_dilationAt,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyPathMiddle,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyPathMiddle_map,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.amplifyPath,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.joined_of_restrictScale_joined] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
