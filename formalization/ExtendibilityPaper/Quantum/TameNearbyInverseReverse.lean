import ExtendibilityPaper.Quantum.TameNearbyInverse
import ExtendibilityPaper.Quantum.TameNearbyCoreReadout
import ExtendibilityPaper.Quantum.TameWidthSubsetReadout

/-! The actual nearby comparison and its retained reverse recover the
original admitted state. The deep readout equality is derived from the
same physical macro channels and the pair's literal inverse source maps. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyInverseReverse
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe WorkingCollar TameStateFamily
open TameMacroRecovery TameNearbyComparisonPair TameNearbyBidirectional
open TameCoreReadout TameNearbyCoreReadout ImmersedConstraints FiniteSystem

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p q : Point b R} {hr : 0 < r} {hw : 8*r < R}


/-- The actual reverse-deep inclusion makes the whole nearby protected
core visible to the retained backward comparison. -/
theorem deep_subset_backward_visible (P : Pair H p q hr hw)
    (hreverse : P.forward.map '' (original b (4*r) '' deepOriginal q.collar (5*r)) ⊆
      original b (8*r) '' deepOriginal p.collar (3*r)) :
    cut q (8*r) (-5*r) ⊆ P.backward.map '' visibleRegion b (3*r) := by
  rw [← deep_original_image q hr hw]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,heq⟩ := hreverse ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have he : P.inverseFour.map (original b (3*r) y) = original b (4*r) x := by
    apply P.forward.injective
    rw [P.forward_inverse]
    exact heq
  refine ⟨original b (3*r) y,⟨y,rfl⟩,?_⟩
  rw [P.backward_factor,he]
  rfl

/-- Equality of backward outputs determines the actual protected joint
marginal. This implication holds for all input states. -/
theorem deepReadout_eq_of_backward_eq (P : Pair H p q hr hw) (C : Channels P)
    (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
    (hreverse : P.forward.map '' (original b (4*r) '' deepOriginal q.collar (5*r)) ⊆
      original b (8*r) '' deepOriginal p.collar (3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ τ : QState (A × OriginalBasis (H := H) q))
    (heq : (C.backward.ancilla A).mapState ρ = (C.backward.ancilla A).mapState τ) :
    ((TameCollarReconstruction.deepReadout q hr hw).ancilla A).mapState ρ =
      ((TameCollarReconstruction.deepReadout q hr hw).ancilla A).mapState τ := by
  let s := workingSource H q (8*r) (by linarith) hw
  let V := visibleRegion b (3*r)
  have hV : P.backward.map '' V ⊆ cut q (8*r) (3*r) :=
    TameNearbyWitnessRestriction.visible_subset_host P.backward hr P.backward_witness
  have hD := deep_subset_backward_visible P hreverse
  have hcoord (ξ : QState (A × OriginalBasis (H := H) q)) :
      ((P.backward.toTarget V).ancilla A).mapState
        (((fromOriginal (3*r) (by linarith) (by linarith : 3*r<R) p).ancilla A).mapState
          ((C.backward.ancilla A).mapState ξ)) =
      ((s.restriction hV).ancilla A).mapState ((C.macroBackward.ancilla A).mapState ξ) := by
    change ((P.backward.toTarget V).ancilla A).mapState
      (((fromOriginal (3*r) (by linarith) (by linarith : 3*r<R) p).ancilla A).mapState
        (((toOriginal (3*r) (by linarith) (by linarith : 3*r<R) p).ancilla A).mapState
          (((P.backward.fromTarget V).ancilla A).mapState
            (((s.restriction hV).ancilla A).mapState ((C.macroBackward.ancilla A).mapState ξ))))) = _
    rw [fromOriginal_toOriginal_ancilla]
    apply QState.ext
    exact P.backward.toTarget_fromTarget_ancilla V A _
  have h := congrArg (fun ξ => ((P.backward.toTarget V).ancilla A).mapState
    (((fromOriginal (3*r) (by linarith) (by linarith : 3*r<R) p).ancilla A).mapState ξ)) heq
  rw [hcoord,hcoord] at h
  have hd := congrArg (((s.restriction hD).ancilla A).mapState) h
  rw [s.restriction_trans_ancilla,s.restriction_trans_ancilla] at hd
  rw [hq (-5*r) (by linarith) A ρ,hq (-5*r) (by linarith) A τ] at hd
  exact hd

/-- The retained backward comparison is injective on the nearby actual IC.
Its image covers a protected core, so no global physical injectivity is used. -/
theorem backward_injOn (P : Pair H p q hr hw) (C : Channels P)
    (data : BallDataOn H U R) (hrR : r ≤ R)
    {micro : ℝ} (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : q.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
    (hreverse : P.forward.map '' (original b (4*r) '' deepOriginal q.collar (5*r)) ⊆
      original b (8*r) '' deepOriginal p.collar (3*r))
    (A : Type uA) [Fintype A] [DecidableEq A] :
    InjOn (C.backward.ancilla A).mapState (statesA data hr hw hrR q A) := by
  intro ρ hρ τ hτ heq
  apply TameCollarReconstruction.deepReadout_injOn_stateSetWithAncilla q data hr hscale
    hmicro hmicroMax hbuffer hdata A hρ hτ
  exact deepReadout_eq_of_backward_eq P C hq hreverse A ρ τ heq

/-- The same nearby channels are inverse in the other order on every
admitted joint state. The proof derives core detection from actual geometry. -/
theorem forward_backward (P : Pair H p q hr hw) (C : Channels P)
    (data : BallDataOn H U R) (hrR : r ≤ R)
    {micro : ℝ} (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hpbuffer : p.HasDataBuffer U (8*r)) (hqbuffer : q.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (hp : MacroCore.{u,v,w,uA} p C.macroForward)
    (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
    (hpres : PreservesA.{u,v,w,uA} data hrR C)
    (hreverse : P.forward.map '' (original b (4*r) '' deepOriginal q.collar (5*r)) ⊆
      original b (8*r) '' deepOriginal p.collar (3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) q))
    (hρ : ρ ∈ statesA data hr hw hrR q A) :
    (C.forward.ancilla A).mapState ((C.backward.ancilla A).mapState ρ) = ρ := by
  apply backward_injOn P C data hrR hscale hmicro hmicroMax hqbuffer hdata hq hreverse A
    ((hpres A).1 ((hpres A).2 hρ)) hρ
  exact TameNearbyInverse.backward_forward P C data hrR hscale hmicro hmicroMax hpbuffer
    hdata hp hq hpres A ((C.backward.ancilla A).mapState ρ) ((hpres A).2 hρ)

theorem forward_backward_of_mainScales (P : Pair H p q hr hw) (C : Channels P)
    (data : BallDataOn H U R) (hrR : r ≤ R)
    {micro : ℝ} (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
    (hscale : r ≤ MainScales.macroscopic d*R)
    (hpbuffer : p.HasDataBuffer U (8*r)) (hqbuffer : q.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (hp : MacroCore.{u,v,w,uA} p C.macroForward)
    (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
    (hpres : PreservesA.{u,v,w,uA} data hrR C)
    (hreverse : P.forward.map '' (original b (4*r) '' deepOriginal q.collar (5*r)) ⊆
      original b (8*r) '' deepOriginal p.collar (3*r))
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) q))
    (hρ : ρ ∈ statesA data hr hw hrR q A) :
    (C.forward.ancilla A).mapState ((C.backward.ancilla A).mapState ρ) = ρ :=
  forward_backward P C data hrR (MainScales.reconstruction_bound hr hscale) hmicro
    (MainScales.microscopic_bound hsmall) hpbuffer hqbuffer hdata hp hq hpres hreverse A ρ hρ

end ExtendibilityPaper.TameNearbyInverseReverse

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameNearbyInverseReverse.deep_subset_backward_visible,
      ``ExtendibilityPaper.TameNearbyInverseReverse.deepReadout_eq_of_backward_eq,
      ``ExtendibilityPaper.TameNearbyInverseReverse.backward_injOn,
      ``ExtendibilityPaper.TameNearbyInverseReverse.forward_backward,
      ``ExtendibilityPaper.TameNearbyInverseReverse.forward_backward_of_mainScales] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
