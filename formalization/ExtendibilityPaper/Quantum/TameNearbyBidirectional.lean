import ExtendibilityPaper.MainScales
import ExtendibilityPaper.Quantum.TameMacroWitness
import ExtendibilityPaper.Quantum.TameNearbyComparisonPair
import ExtendibilityPaper.Quantum.TameNearbyWitnessRestriction

/-! Both nearby CPTP comparisons use the same geometric pair. Macro witness
channels are retained as fields so later core identities can refer to the
actual choices. Preservation is proved here; inverse laws are not asserted. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyBidirectional
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameStateFamily
open ImmersedConstraints TameMacroRecovery TameNearbyComparisonPair
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {r : ℝ} {hr : 0 < r} {hw : 8*r < R} {p q : Point b R}

abbrev Host (p : Point b R) (hpos : 0 < r) (hwide : 8*r<R) :=
  (workingSource H p (8*r) (by linarith only [hpos]) hwide).RegionBasis (cut p (8*r) (3*r))

/-- Concrete macro channels chosen independently of every spectator. -/
structure Channels (P : Pair H p q hr hw) where
  macroForward : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw)
  macroBackward : QChannel (OriginalBasis (H := H) q) (Host (H := H) q hr hw)

namespace Channels
variable {P : Pair H p q hr hw}
def forward (C : Channels P) : QChannel (OriginalBasis (H := H) p) (OriginalBasis (H := H) q) :=
  (TameNearbyWitnessRestriction.channel P.forward
    (TameNearbyWitnessRestriction.visible_subset_host P.forward hr P.forward_witness)).comp C.macroForward

def backward (C : Channels P) : QChannel (OriginalBasis (H := H) q) (OriginalBasis (H := H) p) :=
  (TameNearbyWitnessRestriction.channel P.backward
    (TameNearbyWitnessRestriction.visible_subset_host P.backward hr P.backward_witness)).comp C.macroBackward
end Channels

abbrev states (data : BallDataOn H U R) (hpos : 0<r) (hwide : 8*r<R) (hrR : r≤R) (p : Point b R) :=
  stateSet data (8*r) (by linarith only [hpos]) hwide hpos hrR (by linarith only [hpos]) p
abbrev statesA (data : BallDataOn H U R) (hpos : 0<r) (hwide : 8*r<R) (hrR : r≤R)
    (p : Point b R) (A : Type uA) [Fintype A] [DecidableEq A] :=
  stateSetWithAncilla data (8*r) (by linarith only [hpos]) hwide A hpos hrR (by linarith only [hpos]) p

private theorem eight_nonneg {r : ℝ} (hr : 0<r) : 0≤8*r := by linarith

/-- Preserve the actual chosen larger positive witness, not just the resulting visible marginal. -/
def MacroPreserves (data : BallDataOn H U R) (hrR : r≤R) (p : Point b R)
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw)) : Prop :=
  (∀ ρ ∈ states data hr hw hrR p,
    IsConsistentOn (workingSource H p (8*r) (eight_nonneg hr) hw) data (cut p (8*r) (3*r)) r hrR
      (Ψ.mapState ρ)) ∧
  ∀ (A : Type uA) [Fintype A] [DecidableEq A], ∀ ρ ∈ statesA data hr hw hrR p A,
    (Ψ.ancilla A).mapState ρ ∈
      (constraints (workingSource H p (8*r) (eight_nonneg hr) hw) data
        (cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A

def Preserves (data : BallDataOn H U R) (hrR : r≤R)
    {P : Pair H p q hr hw} (C : Channels P) : Prop :=
  MapsTo C.forward.mapState (states data hr hw hrR p) (states data hr hw hrR q) ∧
  MapsTo C.backward.mapState (states data hr hw hrR q) (states data hr hw hrR p) ∧
  ∀ (A : Type uA) [Fintype A] [DecidableEq A],
    MapsTo (C.forward.ancilla A).mapState (statesA data hr hw hrR p A) (statesA data hr hw hrR q A) ∧
    MapsTo (C.backward.ancilla A).mapState (statesA data hr hw hrR q A) (statesA data hr hw hrR p A)

private theorem readout_preserves (data : BallDataOn H U R) (hrR : r≤R)
    {c : ℝ} {hc : 0≤c} {hcR : c<R} (hcw : 2*r<c)
    (e : SourceEmbedding (workingSource H q c hc hcR) (workingSource H p (8*r) (eight_nonneg hr) hw))
    (he : IsEmbedding e.map)
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ cut p (8*r) (3*r))
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw))
    (hΨ : MacroPreserves.{u,v,w,uA} data hrR p Ψ) :
    let Φ := (TameNearbyWitnessRestriction.channel e
      (TameNearbyWitnessRestriction.visible_subset_host e hr hW)).comp Ψ
    MapsTo Φ.mapState (states data hr hw hrR p) (states data hr hw hrR q) ∧
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      MapsTo (Φ.ancilla A).mapState (statesA data hr hw hrR p A) (statesA data hr hw hrR q A) := by
  dsimp only
  constructor
  · intro ρ hρ
    rw [QChannel.mapState_comp]
    have h := TameNearbyWitnessRestriction.channel_mem_stateSet e he data hr hrR hcw hW
      (Ψ.mapState ρ) (hΨ.1 ρ hρ)
    rw [stateSet_width_eq hc hcR (by linarith) hw data hr hrR hcw (by linarith) q] at h
    exact h
  · intro A _ _ ρ hρ
    rw [QChannel.mapState_ancilla_comp]
    have h := TameNearbyWitnessRestriction.channel_mem_stateSetWithAncilla e he data hr hrR hcw hW A
      ((Ψ.ancilla A).mapState ρ) (hΨ.2 A ρ hρ)
    rw [stateSetWithAncilla_width_eq hc hcR (by linarith) hw data A hr hrR hcw (by linarith) q] at h
    exact h

theorem Channels.preserves (data : BallDataOn H U R) (hrR : r≤R)
    {P : Pair H p q hr hw} (C : Channels P)
    (hp : MacroPreserves.{u,v,w,uA} data hrR p C.macroForward)
    (hq : MacroPreserves.{u,v,w,uA} data hrR q C.macroBackward) : Preserves.{u,v,w,uA} data hrR C := by
  obtain ⟨hF,hFA⟩ := readout_preserves data hrR (by linarith) P.forward P.forward_closed.isEmbedding
    P.forward_witness C.macroForward hp
  obtain ⟨hG,hGA⟩ := readout_preserves data hrR (by linarith) P.backward P.backward_closed.isEmbedding
    P.backward_witness C.macroBackward hq
  exact ⟨hF,hG,fun A _ _ => ⟨hFA A,hGA A⟩⟩

/-- Actual local extendibility constructs both fixed physical channels and
both positive macro witnesses for the retained geometric pair. -/
theorem exists_channels (data : BallDataOn H U R)
    {micro : ℝ} (hmicro : 0<micro) (hsmall : micro≤MainScales.microscopic d*r)
    (hscale : r≤MainScales.macroscopic d*R)
    (P : Pair H p q hr hw)
    (hpbuffer : p.HasDataBuffer U (8*r)) (hqbuffer : q.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hrR := MainScales.reference_le_data hr hscale
    ∃ C : Channels P, MacroPreserves.{u,v,w,uA} data hrR p C.macroForward ∧
      MacroPreserves.{u,v,w,uA} data hrR q C.macroBackward ∧ Preserves.{u,v,w,uA} data hrR C := by
  intro hrR
  obtain ⟨Ψp,hp,hpA⟩ := TameMacroWitness.exists_original_witness_channel p data hr
    (MainScales.curvature_bound hscale) hmicro (MainScales.microscopic_bound hsmall) hpbuffer hdata
  obtain ⟨Ψq,hq,hqA⟩ := TameMacroWitness.exists_original_witness_channel q data hr
    (MainScales.curvature_bound hscale) hmicro (MainScales.microscopic_bound hsmall) hqbuffer hdata
  let C : Channels P := ⟨Ψp,Ψq⟩
  have hp' : MacroPreserves.{u,v,w,uA} data hrR p C.macroForward :=
    ⟨hp (8*r) (by linarith) hw (by linarith), fun A _ _ => hpA A (8*r) (by linarith) hw (by linarith)⟩
  have hq' : MacroPreserves.{u,v,w,uA} data hrR q C.macroBackward :=
    ⟨hq (8*r) (by linarith) hw (by linarith), fun A _ _ => hqA A (8*r) (by linarith) hw (by linarith)⟩
  exact ⟨C,hp',hq',C.preserves data hrR hp' hq'⟩

/-- On the actual open geometric neighborhood both directions preserve IC,
for every nearby point possessing the stated finite-domain data buffer. -/
theorem exists_open_channels (p : Point b R) (data : BallDataOn H U R)
    {micro : ℝ} (hr : 0<r) (hmicro : 0<micro)
    (hsmall : micro≤MainScales.microscopic d*r) (hscale : r≤MainScales.macroscopic d*R)
    (hpbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hw := MainScales.working_width_lt hr hscale
    let hrR := MainScales.reference_le_data hr hscale
    ∃ (O : Set (Point b R)), IsOpen O ∧ p∈O ∧
      ∃ P : ∀ q : O, Pair H p q.val hr hw,
        ∀ q : O, q.val.HasDataBuffer U (8*r) →
          ∃ C : Channels (P q), MacroPreserves.{u,v,w,uA} data hrR p C.macroForward ∧
            MacroPreserves.{u,v,w,uA} data hrR q.val C.macroBackward ∧ Preserves.{u,v,w,uA} data hrR C := by
  intro hw hrR
  obtain ⟨O,hO,hp,P,_⟩ := TameNearbyComparisonPair.exists_open_pairs H p hr hw
  exact ⟨O,hO,hp,P,fun q hq => exists_channels data hmicro hsmall hscale (P q) hpbuffer hq hdata⟩

/-- Correlated macro witness preservation, retaining the same physical Ψ. -/
def MacroPreservesA (data : BallDataOn H U R) (hrR : r≤R) (p : Point b R)
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw)) : Prop :=
  ∀ (A : Type uA) [Fintype A] [DecidableEq A], ∀ ρ ∈ statesA data hr hw hrR p A,
    (Ψ.ancilla A).mapState ρ ∈
      (constraints (workingSource H p (8*r) (eight_nonneg hr) hw) data
        (cut p (8*r) (3*r)) r hrR).witnessStatesWithAncilla A

/-- The same macro channel fixes every protected joint cut on arbitrary
positive normalized inputs, with no IC-membership condition. -/
def MacroCore (p : Point b R)
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw)) : Prop :=
  ∀ (t : ℝ) (ht : t≤ -3*r) (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)),
    (((workingSource H p (8*r) (eight_nonneg hr) hw).restriction
      (cut_mono p (8*r) (by linarith : t≤3*r))).ancilla A).mapState
        ((Ψ.ancilla A).mapState ρ) =
      ((TameMacroWitnessReadout.coreReadout p hr hw ht).ancilla A).mapState ρ

def PreservesA (data : BallDataOn H U R) (hrR : r≤R)
    {P : Pair H p q hr hw} (C : Channels P) : Prop :=
  ∀ (A : Type uA) [Fintype A] [DecidableEq A],
    MapsTo (C.forward.ancilla A).mapState (statesA data hr hw hrR p A) (statesA data hr hw hrR q A) ∧
    MapsTo (C.backward.ancilla A).mapState (statesA data hr hw hrR q A) (statesA data hr hw hrR p A)

private theorem readout_preservesA (data : BallDataOn H U R) (hrR : r≤R)
    {c : ℝ} {hc : 0≤c} {hcR : c<R} (hcw : 2*r<c)
    (e : SourceEmbedding (workingSource H q c hc hcR) (workingSource H p (8*r) (eight_nonneg hr) hw))
    (he : IsEmbedding e.map)
    (hW : e.map '' WorkingCollar.witnessRegion b c (2*r) ⊆ cut p (8*r) (3*r))
    (Ψ : QChannel (OriginalBasis (H := H) p) (Host (H := H) p hr hw))
    (hΨ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ) :
    let Φ := (TameNearbyWitnessRestriction.channel e
      (TameNearbyWitnessRestriction.visible_subset_host e hr hW)).comp Ψ
    ∀ (A : Type uA) [Fintype A] [DecidableEq A],
      MapsTo (Φ.ancilla A).mapState (statesA data hr hw hrR p A) (statesA data hr hw hrR q A) := by
  dsimp only
  intro A _ _ ρ hρ
  rw [QChannel.mapState_ancilla_comp]
  have h := TameNearbyWitnessRestriction.channel_mem_stateSetWithAncilla e he data hr hrR hcw hW A
    ((Ψ.ancilla A).mapState ρ) (hΨ A ρ hρ)
  rw [stateSetWithAncilla_width_eq hc hcR (by linarith) hw data A hr hrR hcw (by linarith) q] at h
  exact h

theorem Channels.preservesA (data : BallDataOn H U R) (hrR : r≤R)
    {P : Pair H p q hr hw} (C : Channels P)
    (hp : MacroPreservesA.{u,v,w,uA} data hrR p C.macroForward)
    (hq : MacroPreservesA.{u,v,w,uA} data hrR q C.macroBackward) : PreservesA.{u,v,w,uA} data hrR C := by
  have hF := readout_preservesA data hrR (by linarith) P.forward P.forward_closed.isEmbedding
    P.forward_witness C.macroForward hp
  have hG := readout_preservesA data hrR (by linarith) P.backward P.backward_closed.isEmbedding
    P.backward_witness C.macroBackward hq
  exact fun A _ _ => ⟨hF A,hG A⟩

/-- Stronger actual construction retains the core identities of the same
macro choices, in addition to both correlated witness and IC preservation. -/
theorem exists_core_channels (data : BallDataOn H U R)
    {micro : ℝ} (hmicro : 0<micro) (hsmall : micro≤MainScales.microscopic d*r)
    (hscale : r≤MainScales.macroscopic d*R)
    (P : Pair H p q hr hw)
    (hpbuffer : p.HasDataBuffer U (8*r)) (hqbuffer : q.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hrR := MainScales.reference_le_data hr hscale
    ∃ C : Channels P, MacroPreservesA.{u,v,w,uA} data hrR p C.macroForward ∧
      MacroPreservesA.{u,v,w,uA} data hrR q C.macroBackward ∧
      MacroCore.{u,v,w,uA} p C.macroForward ∧ MacroCore.{u,v,w,uA} q C.macroBackward ∧
      PreservesA.{u,v,w,uA} data hrR C := by
  intro hrR
  obtain ⟨Ψp,hpA,hpCore⟩ := TameMacroWitness.exists_original_witness_channel_with_core p data hr
    (MainScales.curvature_bound hscale) hmicro (MainScales.microscopic_bound hsmall) hpbuffer hdata
  obtain ⟨Ψq,hqA,hqCore⟩ := TameMacroWitness.exists_original_witness_channel_with_core q data hr
    (MainScales.curvature_bound hscale) hmicro (MainScales.microscopic_bound hsmall) hqbuffer hdata
  let C : Channels P := ⟨Ψp,Ψq⟩
  have hp' : MacroPreservesA.{u,v,w,uA} data hrR p C.macroForward :=
    fun A _ _ => hpA A (8*r) (by linarith) hw (by linarith)
  have hq' : MacroPreservesA.{u,v,w,uA} data hrR q C.macroBackward :=
    fun A _ _ => hqA A (8*r) (by linarith) hw (by linarith)
  exact ⟨C,hp',hq',hpCore,hqCore,C.preservesA data hrR hp' hq'⟩

/-- Actual open comparisons retain both geometric deep-core inclusions and
both macro core identities, for the same channels chosen before spectators. -/
theorem exists_open_core_channels (p : Point b R) (data : BallDataOn H U R)
    {micro : ℝ} (hr : 0<r) (hmicro : 0<micro)
    (hsmall : micro≤MainScales.microscopic d*r) (hscale : r≤MainScales.macroscopic d*R)
    (hpbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hw := MainScales.working_width_lt hr hscale
    let hrR := MainScales.reference_le_data hr hscale
    ∃ (O : Set (Point b R)), IsOpen O ∧ p∈O ∧
      ∃ P : ∀ q : O, Pair H p q.val hr hw,
        (∀ q : O, (P q).forward.map ''
          (WorkingCollar.original b (4*r) '' WorkingCollar.deepOriginal q.val.collar (5*r)) ⊆
          WorkingCollar.original b (8*r) '' WorkingCollar.deepOriginal p.collar (3*r)) ∧
        ∀ q : O, q.val.HasDataBuffer U (8*r) →
          ∃ C : Channels (P q), MacroPreservesA.{u,v,w,uA} data hrR p C.macroForward ∧
            MacroPreservesA.{u,v,w,uA} data hrR q.val C.macroBackward ∧
            MacroCore.{u,v,w,uA} p C.macroForward ∧ MacroCore.{u,v,w,uA} q.val C.macroBackward ∧
            PreservesA.{u,v,w,uA} data hrR C := by
  intro hw hrR
  obtain ⟨O,hO,hp,P,_hF,_hJ,_hG,_hbase,hdeep⟩ :=
    TameNearbyComparisonPair.exists_open_pairs_with_reverse_deep H p hr hw
  exact ⟨O,hO,hp,P,hdeep,fun q hq =>
    exists_core_channels data hmicro hsmall hscale (P q) hpbuffer hq hdata⟩

end ExtendibilityPaper.TameNearbyBidirectional

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbyBidirectional.Channels.preserves,
      ``ExtendibilityPaper.TameNearbyBidirectional.exists_channels,
      ``ExtendibilityPaper.TameNearbyBidirectional.exists_open_channels,
      ``ExtendibilityPaper.TameNearbyBidirectional.Channels.preservesA,
      ``ExtendibilityPaper.TameNearbyBidirectional.exists_core_channels,
      ``ExtendibilityPaper.TameNearbyBidirectional.exists_open_core_channels] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
