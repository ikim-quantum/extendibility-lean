import ExtendibilityPaper.Quantum.TameSelectedAnchoredCorePreservation
import ExtendibilityPaper.Quantum.TameSelectedTrivialAncilla

/-! Diagonal, triangle, and inverse laws for actual channels through one
anchor. All equations follow from the same fixed-core readout and actual
IC reconstruction, and use the same physical channels for every spectator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameSelectedMacroRecovery TameSelectedNearbyChannel ImmersedConstraints
open TameSelectedAnchoredCoreReadout TameSelectedStateFamily
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}


variable {K : Set N} {p p' : Point b R} {hr : 0<r} {hw : 8*r<R}


variable (a : Anchor p K hr hw) (data : BallDataOn H U R) (hrR : r≤R)
variable {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
variable (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
variable (hK : IsClopen K)
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))

include hscale hmicro hsmall hK hdata

/-- The actual diagonal comparison is the identity on every admitted joint state. -/
theorem channel_diagonal (q : a.domain) (hbuffer : q.val.HasDataBuffer U (8*r))
    (Ψ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (hc : MacroCore.{u,v,w,uA} q.val K Ψ) (hp : MacroPreserves.{u,v,w,uA} data K hrR q.val Ψ)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) q.val)) (hρ : ρ∈statesA data K hr hw hrR q.val A) :
    ((a.channel q q Ψ).ancilla A).mapState ρ = ρ := by
  apply coreReadout_injOn a data hscale hmicro hsmall hK hdata q hbuffer A
    ((a.channel_preserves data hrR q q Ψ hp).2 A hρ) hρ
  exact coreReadout_channel a q q Ψ hc A ρ

/-- The triangle law holds on the actual information convex, including all
spectator correlations. The middle macro choice may be independent. -/
theorem channel_triangle (q s t : a.domain) (hbuffer : t.val.HasDataBuffer U (8*r))
    (Ψq : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (Ψs : QChannel (OriginalBasis (H:=H) s.val) (Host (H:=H) s.val K hr hw))
    (hcq : MacroCore.{u,v,w,uA} q.val K Ψq) (hcs : MacroCore.{u,v,w,uA} s.val K Ψs)
    (hpq : MacroPreserves.{u,v,w,uA} data K hrR q.val Ψq)
    (hps : MacroPreserves.{u,v,w,uA} data K hrR s.val Ψs)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) q.val)) (hρ : ρ∈statesA data K hr hw hrR q.val A) :
    ((a.channel s t Ψs).ancilla A).mapState (((a.channel q s Ψq).ancilla A).mapState ρ) =
      ((a.channel q t Ψq).ancilla A).mapState ρ := by
  apply coreReadout_injOn a data hscale hmicro hsmall hK hdata t hbuffer A
    ((a.channel_preserves data hrR s t Ψs hps).2 A
      ((a.channel_preserves data hrR q s Ψq hpq).2 A hρ))
    ((a.channel_preserves data hrR q t Ψq hpq).2 A hρ)
  rw [coreReadout_channel a s t Ψs hcs,coreReadout_channel a q s Ψq hcq,
    coreReadout_channel a q t Ψq hcq]

/-- Actual anchored comparisons give both inverse laws on the IC. -/
theorem channel_inverse (q s : a.domain) (hbuffer : q.val.HasDataBuffer U (8*r))
    (Ψq : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (Ψs : QChannel (OriginalBasis (H:=H) s.val) (Host (H:=H) s.val K hr hw))
    (hcq : MacroCore.{u,v,w,uA} q.val K Ψq) (hcs : MacroCore.{u,v,w,uA} s.val K Ψs)
    (hpq : MacroPreserves.{u,v,w,uA} data K hrR q.val Ψq)
    (hps : MacroPreserves.{u,v,w,uA} data K hrR s.val Ψs)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) q.val)) (hρ : ρ∈statesA data K hr hw hrR q.val A) :
    ((a.channel s q Ψs).ancilla A).mapState (((a.channel q s Ψq).ancilla A).mapState ρ) = ρ :=
  (channel_triangle a data hrR hscale hmicro hsmall hK hdata q s q hbuffer Ψq Ψs hcq hcs hpq hps A ρ hρ).trans
    (channel_diagonal a data hrR hscale hmicro hsmall hK hdata q hbuffer Ψq hcq hpq A ρ hρ)

/-- Ordinary diagonal law for the same physical channel. -/
theorem channel_diagonal_state (q : a.domain) (hbuffer : q.val.HasDataBuffer U (8*r))
    (Ψ : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (hc : MacroCore.{u,v,w,uA} q.val K Ψ) (hp : MacroPreserves.{u,v,w,uA} data K hrR q.val Ψ)
    (ρ : QState (OriginalBasis (H:=H) q.val)) (hρ : ρ∈states data K hr hw hrR q.val) :
    (a.channel q q Ψ).mapState ρ = ρ := by
  have h := channel_diagonal a data hrR hscale hmicro hsmall hK hdata q hbuffer Ψ hc hp
    PUnit.{uA+1} ((QChannel.addTrivialAncilla _).mapState ρ)
    ((TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw K hr hrR (by linarith) q.val ρ).mp hρ)
  rw [QChannel.ancilla_addTrivialAncilla_state] at h
  exact QChannel.addTrivialAncilla_mapState_injective h

/-- The ordinary inverse law uses the same two physical comparisons. -/
theorem channel_inverse_state (q s : a.domain) (hbuffer : q.val.HasDataBuffer U (8*r))
    (Ψq : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (Ψs : QChannel (OriginalBasis (H:=H) s.val) (Host (H:=H) s.val K hr hw))
    (hcq : MacroCore.{u,v,w,uA} q.val K Ψq) (hcs : MacroCore.{u,v,w,uA} s.val K Ψs)
    (hpq : MacroPreserves.{u,v,w,uA} data K hrR q.val Ψq)
    (hps : MacroPreserves.{u,v,w,uA} data K hrR s.val Ψs)
    (ρ : QState (OriginalBasis (H:=H) q.val)) (hρ : ρ∈states data K hr hw hrR q.val) :
    (a.channel s q Ψs).mapState ((a.channel q s Ψq).mapState ρ) = ρ := by
  have h := channel_inverse a data hrR hscale hmicro hsmall hK hdata q s hbuffer
    Ψq Ψs hcq hcs hpq hps PUnit.{uA+1} ((QChannel.addTrivialAncilla _).mapState ρ)
    ((TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla data (8*r) (by linarith)
      hw K hr hrR (by linarith) q.val ρ).mp hρ)
  rw [QChannel.ancilla_addTrivialAncilla_state,QChannel.ancilla_addTrivialAncilla_state] at h
  exact QChannel.addTrivialAncilla_mapState_injective h

/-- Ordinary triangle law for the same physical representatives. -/
theorem channel_triangle_state (q s t : a.domain) (hbuffer : t.val.HasDataBuffer U (8*r))
    (Ψq : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
    (Ψs : QChannel (OriginalBasis (H:=H) s.val) (Host (H:=H) s.val K hr hw))
    (hcq : MacroCore.{u,v,w,uA} q.val K Ψq) (hcs : MacroCore.{u,v,w,uA} s.val K Ψs)
    (hpq : MacroPreserves.{u,v,w,uA} data K hrR q.val Ψq)
    (hps : MacroPreserves.{u,v,w,uA} data K hrR s.val Ψs)
    (ρ : QState (OriginalBasis (H:=H) q.val)) (hρ : ρ∈states data K hr hw hrR q.val) :
    (a.channel s t Ψs).mapState ((a.channel q s Ψq).mapState ρ) =
      (a.channel q t Ψq).mapState ρ := by
  have h := channel_triangle a data hrR hscale hmicro hsmall hK hdata q s t hbuffer Ψq Ψs hcq hcs hpq hps
    PUnit.{uA+1} ((QChannel.addTrivialAncilla _).mapState ρ)
    ((TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw K hr hrR (by linarith) q.val ρ).mp hρ)
  rw [QChannel.ancilla_addTrivialAncilla_state,QChannel.ancilla_addTrivialAncilla_state,
    QChannel.ancilla_addTrivialAncilla_state] at h
  exact QChannel.addTrivialAncilla_mapState_injective h

variable (q s : a.domain) (hqb : q.val.HasDataBuffer U (8*r)) (hsb : s.val.HasDataBuffer U (8*r))
variable (Ψq : QChannel (OriginalBasis (H:=H) q.val) (Host (H:=H) q.val K hr hw))
variable (Ψs : QChannel (OriginalBasis (H:=H) s.val) (Host (H:=H) s.val K hr hw))
variable (hcq : MacroCore.{u,v,w,uA} q.val K Ψq) (hcs : MacroCore.{u,v,w,uA} s.val K Ψs)
variable (hpq : MacroPreserves.{u,v,w,uA} data K hrR q.val Ψq)
variable (hps : MacroPreserves.{u,v,w,uA} data K hrR s.val Ψs)

/-- One fixed pair of physical anchored channels represents every joint isomorphism. -/
def channelIsoWithAncilla (A : Type uA) [Fintype A] [DecidableEq A] :
    ChannelIso (statesA data K hr hw hrR q.val A) (statesA data K hr hw hrR s.val A) where
  forward := (a.channel q s Ψq).ancilla A
  backward := (a.channel s q Ψs).ancilla A
  forward_mem := fun _ hρ => (a.channel_preserves data hrR q s Ψq hpq).2 A hρ
  backward_mem := fun _ hρ => (a.channel_preserves data hrR s q Ψs hps).2 A hρ
  backward_forward := channel_inverse a data hrR hscale hmicro hsmall hK hdata q s hqb Ψq Ψs hcq hcs hpq hps A
  forward_backward := channel_inverse a data hrR hscale hmicro hsmall hK hdata s q hsb Ψs Ψq hcs hcq hps hpq A

/-- The ordinary isomorphism retains these very same physical CPTP maps. -/
def channelIso : ChannelIso (states data K hr hw hrR q.val) (states data K hr hw hrR s.val) :=
  let e := channelIsoWithAncilla a data hrR hscale hmicro hsmall hK hdata q s hqb hsb Ψq Ψs hcq hcs hpq hps PUnit.{uA+1}
  ChannelIso.ofTrivialAncilla (a.channel q s Ψq) (a.channel s q Ψs)
    (TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw K hr hrR (by linarith) q.val)
    (TameSelectedStateFamily.mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw K hr hrR (by linarith) s.val)
    (fun _ hρ => e.forward_mem _ hρ) (fun _ hρ => e.backward_mem _ hρ)
    e.backward_forward e.forward_backward

end ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_diagonal,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_triangle,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_inverse,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_diagonal_state,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_inverse_state,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channel_triangle_state,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channelIsoWithAncilla,
      ``ExtendibilityPaper.TameSelectedAnchoredChannel.Anchor.channelIso] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
