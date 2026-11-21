import ExtendibilityPaper.Quantum.TameMacroExtension
import ExtendibilityPaper.Quantum.TameNearbyBidirectional

/-!
# The retained macro channel extends its original input

Correlated witness preservation and the protected-core identity imply the
extension identity for the same already chosen physical channel. No second
macro channel is selected. The original readout is an actual IC state, and
deep reconstruction identifies it with the input from their equal joint
depth-five marginals.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameMacroExtensionRetained

open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily
open TameMacroRecovery ImmersedConstraints TameNearbyBidirectional

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- Any retained macro channel with the actual witness and core properties
has identity original readout on every admitted joint input. -/
theorem originalReadout_eq (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hw : 8*r < R) (hrR : r ≤ R)
    (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw))
    (hΨ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ)
    (hcore : MacroCore.{u,v,w,uA} p Ψ)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ statesA data hr hw hrR p A) :
    ((TameMacroExtension.originalReadout p hr hw).ancilla A).mapState
      ((Ψ.ancilla A).mapState ρ) = ρ := by
  apply TameCollarReconstruction.deepReadout_injOn_stateSetWithAncilla p data hr
    (MainScales.reconstruction_bound hr hscale) hmicro
    (MainScales.microscopic_bound hsmall) hbuffer hdata A
    (TameMacroExtension.originalReadout_mem p data hr hw hrR A _ (hΨ A ρ hρ)) hρ
  rw [TameMacroExtension.deepReadout_originalReadout]
  exact hcore (-5*r) (by linarith) A ρ

/-- The same identity is an equality of the retained composite channel
with identity on the complete correlated information-convex family. -/
theorem originalReadout_comp_eqOn (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hw : 8*r < R) (hrR : r ≤ R)
    (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw))
    (hΨ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ)
    (hcore : MacroCore.{u,v,w,uA} p Ψ)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    EqOn ((((TameMacroExtension.originalReadout p hr hw).comp Ψ).ancilla A).mapState)
      id (statesA data hr hw hrR p A) := by
  intro ρ hρ
  rw [QChannel.mapState_ancilla_comp]
  exact originalReadout_eq p data hr hw hrR hmicro hsmall hscale hbuffer hdata Ψ hΨ hcore A ρ hρ

/-- Changing the working completion does not change the original input
coordinates or require a larger positive witness. -/
theorem originalReadout_eq_of_width (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hw : 8*r < R) (hrR : r ≤ R)
    (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw))
    (hΨ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ)
    (hcore : MacroCore.{u,v,w,uA} p Ψ)
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hwa p) :
    ((TameMacroExtension.originalReadout p hr hw).ancilla A).mapState
      ((Ψ.ancilla A).mapState ρ) = ρ := by
  apply originalReadout_eq p data hr hw hrR hmicro hsmall hscale hbuffer hdata Ψ hΨ hcore A ρ
  rw [stateSetWithAncilla_width_eq ha haR (by linarith : 0 ≤ 8*r) hw
    data A hr hrR hwa (by linarith) p] at hρ
  exact hρ

end ExtendibilityPaper.TameMacroExtensionRetained

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameMacroExtensionRetained.originalReadout_eq,
      ``ExtendibilityPaper.TameMacroExtensionRetained.originalReadout_comp_eqOn,
      ``ExtendibilityPaper.TameMacroExtensionRetained.originalReadout_eq_of_width] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
