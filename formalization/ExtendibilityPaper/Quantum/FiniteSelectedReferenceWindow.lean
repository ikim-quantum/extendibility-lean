import ExtendibilityPaper.Quantum.FiniteEmbeddedReferenceWindow
import ExtendibilityPaper.Quantum.FiniteSelectedReference

/-!
# Selected references inside a smaller physical window

The local data are supplied on U, while the correlated reference lives on
V contained in U. Only the selected witness is required to map into V.
This preserves the original smaller purification window and its spectator,
without extending a pure joint state to the larger data domain.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.FiniteSelectedReferenceWindow
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U V : Set (Ambient d)}
variable (p : Point b R) (a : ℝ) (ha : 0≤a) (haR : a<R) (K : Set N) (r : ℝ)
variable (hU : Bornology.IsBounded U) (hV : Bornology.IsBounded V) (hVU : V⊆U)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r)))
variable (hWV : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r) ⊆ V)
variable (σ : H.RegionState U hU)

/-- The smaller physical reference supplies an actual joint selected witness
for the original larger-domain local data. -/
theorem witnessChannel_mem_withAncilla (hrR : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((FiniteSelectedReference.witnessChannel p a ha haR K r hV hW hWV).ancilla A).mapState ρ ∈
      TameSelectedStateFamily.witnessSetWithAncilla (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR A K r hrR p := by
  exact FiniteEmbeddedReferenceWindow.toSource_mem_witnessStatesWithAncilla
    (workingSource H p a ha haR) hW hU hV hVU hWV σ hrR A ρ hm

theorem channel_mem_stateSetWithAncilla (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((FiniteSelectedReference.channel p a ha haR K r hV hW hWV).ancilla A).mapState ρ ∈
      TameSelectedStateFamily.stateSetWithAncilla (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR A K hr hrR hw p := by
  apply (TameSelectedStateFamily.mem_stateSetWithAncilla_iff _ a ha haR A K hr hrR hw p _).mpr
  refine ⟨((FiniteSelectedReference.witnessChannel p a ha haR K r hV hW hWV).ancilla A).mapState ρ,
    witnessChannel_mem_withAncilla p a ha haR K r hU hV hVU hW hWV σ hrR A ρ hm,?_⟩
  exact (QChannel.mapState_ancilla_comp _ _ _).symm

variable {fixed : Set N} (F : Reference b R fixed) (q : Region F)
variable (hWq : InjOn (workingSource H q.val a ha haR).map (selectedWitnessRegion b a fixed (2*r)))
variable (hWqV : (workingSource H q.val a ha haR).map '' selectedWitnessRegion b a fixed (2*r) ⊆ V)

/-- Full relative-fiber membership keeps the same finite-window joint
collar density while testing consistency against the larger supplied data. -/
theorem channel_mem_relativeStateSetWithAncilla (hr : 0<r) (hrR : r≤R) (hw : 2*r<a)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis V hV))
    (hm : (QChannel.traceLeft A _).mapState ρ = (H.restriction hV hU hVU).mapState σ) :
    ((FiniteSelectedReference.channel q.val a ha haR fixed r hV hWq hWqV).ancilla A).mapState ρ ∈
      TameRelativeStateFamily.stateSetWithAncilla F (BallDataOn.ofFiniteState (R:=R) hU σ)
        a ha haR hr hrR hw A
        (((FiniteSelectedReference.collarChannel F q a ha haR r hV hWq hWqV).ancilla A).mapState ρ) q := by
  refine ⟨channel_mem_stateSetWithAncilla q.val a ha haR fixed r hU hV hVU hWq hWqV σ
    hr hrR hw A ρ hm,?_⟩
  apply QState.ext
  exact FiniteSelectedReference.readout_channel_ancilla F q a ha haR r hV hWq hWqV A ρ.val

end ExtendibilityPaper.FiniteSelectedReferenceWindow

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteSelectedReferenceWindow.witnessChannel_mem_withAncilla,
      ``ExtendibilityPaper.FiniteSelectedReferenceWindow.channel_mem_stateSetWithAncilla,
      ``ExtendibilityPaper.FiniteSelectedReferenceWindow.channel_mem_relativeStateSetWithAncilla] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
