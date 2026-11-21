import ExtendibilityPaper.Quantum.TameSelectedMacroRecovery
import ExtendibilityPaper.Quantum.TameSelectedMacroWitnessReadout
import ExtendibilityPaper.Quantum.TameSelectedWitnessRestriction

/-! Selected positive macro witnesses and their actual nearby readouts.
All choices are physical channels before a spectator or input density is chosen. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedNearbyChannel
open Geometry Geometry.TameParameterSpace WorkingCollar TameStateFamily
open TameSelectedStateFamily TameSelectedMacroRecovery ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {r : ℝ} {hr : 0 < r} {hw : 8*r < R}

abbrev Host (p : Point b R) (K : Set N) (hpos : 0 < r) (hwide : 8*r < R) :=
  (workingSource H p (8*r) (by linarith only [hpos]) hwide).RegionBasis (cut p (8*r) K (3*r))

abbrev states (data : BallDataOn H U R) (K : Set N)
    (hpos : 0 < r) (hwide : 8*r < R) (hrR : r ≤ R) (p : Point b R) :=
  TameSelectedStateFamily.stateSet data (8*r) (by linarith only [hpos]) hwide K
    hpos hrR (by linarith only [hpos]) p

abbrev statesA (data : BallDataOn H U R) (K : Set N)
    (hpos : 0 < r) (hwide : 8*r < R) (hrR : r ≤ R) (p : Point b R)
    (A : Type uA) [Fintype A] [DecidableEq A] :=
  TameSelectedStateFamily.stateSetWithAncilla data (8*r) (by linarith only [hpos]) hwide A K
    hpos hrR (by linarith only [hpos]) p

private theorem eight_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ 8*r := by linarith

def MacroPreservesA (data : BallDataOn H U R) (K : Set N) (hrR : r ≤ R) (p : Point b R)
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw)) : Prop :=
  ∀ (A : Type uA) [Fintype A] [DecidableEq A], ∀ ρ ∈ statesA data K hr hw hrR p A,
    (Ψ.ancilla A).mapState ρ ∈
      (constraints (workingSource H p (8*r) (eight_nonneg hr) hw) data
        (cut p (8*r) K (3*r)) r hrR).witnessStatesWithAncilla A

def MacroPreserves (data : BallDataOn H U R) (K : Set N) (hrR : r ≤ R) (p : Point b R)
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw)) : Prop :=
  (∀ ρ ∈ states data K hr hw hrR p,
    IsConsistentOn (workingSource H p (8*r) (eight_nonneg hr) hw) data
      (cut p (8*r) K (3*r)) r hrR (Ψ.mapState ρ)) ∧
  MacroPreservesA.{u,v,w,uA} data K hrR p Ψ

/-- Literal protected original marginal; its fixed-component part is never eroded. -/
def coreReadout (p : Point b R) (K : Set N) (hr : 0 < r) (hw : 8*r < R)
    {t : ℝ} (ht : t ≤ -3*r) :
    QChannel (OriginalBasis (H:=H) p)
      ((workingSource H p (8*r) (eight_nonneg hr) hw).RegionBasis (cut p (8*r) K t)) :=
  TameSelectedMacroWitnessReadout.deepReadout p (8*r) (eight_nonneg hr) hw
    (cut_subset_visible p (eight_nonneg hr) K (by linarith only [hr,ht]))

def MacroCore (p : Point b R) (K : Set N)
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw)) : Prop :=
  ∀ (t : ℝ) (ht : t ≤ -3*r) (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)),
    (((workingSource H p (8*r) (eight_nonneg hr) hw).restriction
      (cut_mono p (8*r) K (by linarith : t ≤ 3*r))).ancilla A).mapState
        ((Ψ.ancilla A).mapState ρ) =
      ((coreReadout p K hr hw ht).ancilla A).mapState ρ

variable {p q : Point b R} {K : Set N} {c : ℝ} {hc : 0 ≤ c} {hcR : c < R}
variable (e : SourceEmbedding (workingSource H q c hc hcR)
  (workingSource H p (8*r) (eight_nonneg hr) hw))
variable (hW : e.map '' selectedWitnessRegion b c K (2*r) ⊆ cut p (8*r) K (3*r))

/-- The selected nearby channel is the literal embedded readout of its retained macro output. -/
def channel (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw)) :
    QChannel (OriginalBasis (H:=H) p) (OriginalBasis (H:=H) q) :=
  (TameNearbyWitnessRestriction.channel e
    (TameSelectedWitnessRestriction.visible_subset_host e K hW)).comp Ψ

theorem channel_preserves (he : IsEmbedding e.map) (data : BallDataOn H U R)
    (hrR : r ≤ R) (hcw : 2*r < c)
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw))
    (hΨ : MacroPreserves.{u,v,w,uA} data K hrR p Ψ) :
    MapsTo (channel e hW Ψ).mapState (states data K hr hw hrR p) (states data K hr hw hrR q) ∧
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      MapsTo ((channel e hW Ψ).ancilla A).mapState
        (statesA data K hr hw hrR p A) (statesA data K hr hw hrR q A) := by
  constructor
  · intro ρ hρ
    rw [channel,QChannel.mapState_comp]
    have h := TameSelectedWitnessRestriction.channel_mem_stateSet e K he data hr hrR hcw hW
      (Ψ.mapState ρ) (hΨ.1 ρ hρ)
    rw [TameSelectedStateFamily.stateSet_width_eq hc hcR (eight_nonneg hr) hw data K
      hr hrR hcw (by linarith) q] at h
    exact h
  · intro A _ _ ρ hρ
    rw [channel,QChannel.mapState_ancilla_comp]
    have h := TameSelectedWitnessRestriction.channel_mem_stateSetWithAncilla e K he data hr hrR hcw hW A
      ((Ψ.ancilla A).mapState ρ) (hΨ.2 A ρ hρ)
    rw [TameSelectedStateFamily.stateSetWithAncilla_width_eq hc hcR (eight_nonneg hr) hw data A K
      hr hrR hcw (by linarith) q] at h
    exact h

theorem channel_preservesA (he : IsEmbedding e.map) (data : BallDataOn H U R)
    (hrR : r ≤ R) (hcw : 2*r < c)
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p K hr hw))
    (hΨ : MacroPreservesA.{u,v,w,uA} data K hrR p Ψ) :
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      MapsTo ((channel e hW Ψ).ancilla A).mapState
        (statesA data K hr hw hrR p A) (statesA data K hr hw hrR q A) := by
  intro A _ _ ρ hρ
  rw [channel,QChannel.mapState_ancilla_comp]
  have h := TameSelectedWitnessRestriction.channel_mem_stateSetWithAncilla e K he data hr hrR hcw hW A
    ((Ψ.ancilla A).mapState ρ) (hΨ A ρ hρ)
  rw [TameSelectedStateFamily.stateSetWithAncilla_width_eq hc hcR (eight_nonneg hr) hw data A K
    hr hrR hcw (by linarith) q] at h
  exact h

end ExtendibilityPaper.TameSelectedNearbyChannel
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedNearbyChannel.MacroPreserves,
      ``ExtendibilityPaper.TameSelectedNearbyChannel.MacroCore,
      ``ExtendibilityPaper.TameSelectedNearbyChannel.channel,
      ``ExtendibilityPaper.TameSelectedNearbyChannel.channel_preserves,
      ``ExtendibilityPaper.TameSelectedNearbyChannel.channel_preservesA] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
