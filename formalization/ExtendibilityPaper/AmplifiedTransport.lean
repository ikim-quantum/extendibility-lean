import ExtendibilityPaper.MainTransport
import ExtendibilityPaper.Geometry.TamePathAmplification

/-! # Physical comparison from a deformation at a smaller tame radius

The original endpoint regions are controlled at the data radius. An actual
path at any smaller positive radius suffices: the constructed amplified path
has the original endpoints and receives the existing main physical channels.
The uniform smaller radius remains an explicit geometric hypothesis; no
claim of fixed-boundary or finite-domain confinement is made here.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameTransport
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional Transport

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r micro ε : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable (hr : 0 < r) (hmicro : 0 < micro)
variable (hsmall : micro ≤ (MainScales.constants d).microscopic * r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic * R)
variable (D : BallData H R)
variable (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))

/-- Genuine CPTP comparisons between the original endpoint state sets,
obtained from the actual amplified geometric path. -/
def amplifiedComparison (hε : 0 < ε) (hεR : ε ≤ R) {p₀ p₁ : Point b R}
    (γ : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR)) :
    ChannelIso
      (states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p₀)
      (states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p₁) :=
  (transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison
    (Point.amplifyPath hε hεR γ)

@[simp] theorem amplifiedComparison_eq (hε : 0 < ε) (hεR : ε ≤ R)
    {p₀ p₁ : Point b R}
    (γ : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR)) :
    amplifiedComparison.{u,v,w,uA} hr hmicro hsmall hscale D hD hε hεR γ =
      (transport.{u,v,w,uA} hr hmicro hsmall hscale D hD).comparison
        (Point.amplifyPath hε hεR γ) := rfl

include hmicro hsmall hD in
/-- Mere existence of a genuine smaller-radius deformation gives physical
inverse channels for the unchanged original endpoint information convexes. -/
theorem exists_comparison_of_smaller_scale_joined (hε : 0 < ε) (hεR : ε ≤ R)
    {p₀ p₁ : Point b R}
    (h : Joined (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR)) :
    Nonempty (ChannelIso
      (states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p₀)
      (states D hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) p₁)) :=
  ⟨amplifiedComparison.{u,v,w,0} hr hmicro hsmall hscale D hD hε hεR h.somePath⟩

end ExtendibilityPaper.TameTransport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameTransport.amplifiedComparison,
      ``ExtendibilityPaper.TameTransport.amplifiedComparison_eq,
      ``ExtendibilityPaper.TameTransport.exists_comparison_of_smaller_scale_joined] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
