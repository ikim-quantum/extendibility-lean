import ExtendibilityPaper.Quantum.TameNearbyFixedReadout
import ExtendibilityPaper.Quantum.TameMacroExtensionRetained

/-!
# Protected original-subset readout of the retained nearby channel

The actual nearby comparison uses the retained macro channel. Exact source
image covariance and the proved macro extension identity preserve the joint
original-subset density; no new channel choice or readout equation is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameNearbyProtectedChannel
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily
open ImmersedConstraints TameMacroRecovery TameNearbyBidirectional TameCoreReadout

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p q : Point b R} {r c : ℝ}
variable {hc : 0 ≤ c} {hcR : c < R}

/-- The retained macro channel followed by actual nearby witness restriction. -/
def comparison {hr : 0 < r} {hw : 8*r < R}
    (e : SourceEmbedding (workingSource H q c hc hcR)
      (workingSource H p (8*r) (by positivity) hw))
    (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ cut p (8*r) (3*r))
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw)) :
    QChannel (OriginalBasis (H := H) p) (OriginalBasis (H := H) q) :=
  (TameNearbyWitnessRestriction.channel e hV).comp Ψ

variable (p : Point b R) (data : BallDataOn H U R)
variable {micro : ℝ} (hr : 0 < r) (hw : 8*r < R) (hrR : r ≤ R)
variable (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
variable (hscale : r ≤ MainScales.macroscopic d*R)
variable (hbuffer : p.HasDataBuffer U (8*r))
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw))
variable (hΨ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ)
variable (hcore : MacroCore.{u,v,w,uA} p Ψ)
variable (e : SourceEmbedding (workingSource H q c hc hcR)
  (workingSource H p (8*r) (by positivity) hw))
variable (Kq Kp : Set M)
variable (himage : e.map '' (WorkingCollar.original b c '' Kq) =
  WorkingCollar.original b (8*r) '' Kp)
variable (hV : e.map '' WorkingCollar.visibleRegion b c ⊆ cut p (8*r) (3*r))

include hmicro hsmall hscale hbuffer hdata hΨ hcore

/-- The same retained nearby channel preserves the entire protected joint
marginal, in the exact common original occurrence coordinates. -/
theorem originalSubsetReadout_comparison_ancilla_state
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ statesA data hr hw hrR p A) :
    ((TameNearbyFixedReadout.coordinates e Kq Kp himage).ancilla A).mapState
      (((originalSubsetReadout q Kq).ancilla A).mapState
        (((comparison e hV Ψ).ancilla A).mapState ρ)) =
      ((originalSubsetReadout p Kp).ancilla A).mapState ρ := by
  rw [comparison, QChannel.mapState_ancilla_comp,
    TameNearbyFixedReadout.originalSubsetReadout_macro_channel_ancilla_state hr hw e Kq Kp himage hV]
  rw [TameMacroExtensionRetained.originalReadout_eq p data hr hw hrR
    hmicro hsmall hscale hbuffer hdata Ψ hΨ hcore A ρ hρ]

theorem originalSubsetReadout_comparison_eqOn
    (A : Type uA) [Fintype A] [DecidableEq A] :
    EqOn (fun ρ => ((TameNearbyFixedReadout.coordinates e Kq Kp himage).ancilla A).mapState
      (((originalSubsetReadout q Kq).ancilla A).mapState
        (((comparison e hV Ψ).ancilla A).mapState ρ)))
      ((originalSubsetReadout p Kp).ancilla A).mapState (statesA data hr hw hrR p A) :=
  fun ρ hρ => originalSubsetReadout_comparison_ancilla_state p data hr hw hrR
    hmicro hsmall hscale hbuffer hdata Ψ hΨ hcore e Kq Kp himage hV A ρ hρ

/-- The comparison and its protected marginal are independent of the
working width used to certify the original input state. -/
theorem originalSubsetReadout_comparison_of_width
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (hwa : 2*r < a)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) p))
    (hρ : ρ ∈ stateSetWithAncilla data a ha haR A hr hrR hwa p) :
    ((TameNearbyFixedReadout.coordinates e Kq Kp himage).ancilla A).mapState
      (((originalSubsetReadout q Kq).ancilla A).mapState
        (((comparison e hV Ψ).ancilla A).mapState ρ)) =
      ((originalSubsetReadout p Kp).ancilla A).mapState ρ := by
  rw [comparison, QChannel.mapState_ancilla_comp,
    TameNearbyFixedReadout.originalSubsetReadout_macro_channel_ancilla_state hr hw e Kq Kp himage hV]
  rw [TameMacroExtensionRetained.originalReadout_eq_of_width p data hr hw hrR
    hmicro hsmall hscale hbuffer hdata Ψ hΨ hcore a ha haR hwa A ρ hρ]

end ExtendibilityPaper.TameNearbyProtectedChannel

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyProtectedChannel.comparison,
      ``ExtendibilityPaper.TameNearbyProtectedChannel.originalSubsetReadout_comparison_ancilla_state,
      ``ExtendibilityPaper.TameNearbyProtectedChannel.originalSubsetReadout_comparison_eqOn,
      ``ExtendibilityPaper.TameNearbyProtectedChannel.originalSubsetReadout_comparison_of_width] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
