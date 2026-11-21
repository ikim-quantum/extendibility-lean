import ExtendibilityPaper.Quantum.PatchCircuit
import ExtendibilityPaper.Quantum.PatchCausalStep
import Lean.Util.CollectAxioms

/-!
# Causal factorization of concrete finite patch circuits

Every target marginal factors through its recursively computed input base.
The identity holds on all operators, not only admitted witnesses. Thus two
arbitrary input states agreeing on that base have identical target outputs.
-/
noncomputable section
namespace ExtendibilityPaper.PatchCircuit.Circuit
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z Q : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

/-- Compute the actual physical ancestors in reverse chronological order. -/
def causalBase {Y Z : Finset Ω} : Circuit D Y Z → Finset Ω → Finset Ω
  | .nil _, Q => Q
  | .cons s t, Q => s.geometry.causalBase (t.causalBase Q)

theorem causalBase_subset (c : Circuit D Y Z) (hQ : Q ⊆ Z) : c.causalBase Q ⊆ Y := by
  induction c with
  | nil => exact hQ
  | cons s t ih => exact s.geometry.causalBase_subset (ih hQ)

/-- The localized channel is composed from precisely the same physical
patch maps, omitting every gate inactive on the current backwards target. -/
def causalChannel {Y Z : Finset Ω} (c : Circuit D Y Z) {Q : Finset Ω}
    (hQ : Q ⊆ Z) : QChannel (Basis H (c.causalBase Q)) (Basis H Q) :=
  match c with
  | .nil _ => QChannel.id
  | .cons s t => (t.causalChannel hQ).comp
      (s.geometry.causalChannel s.recovery (t.causalBase_subset hQ))

theorem causal_factorization (c : Circuit D Y Z) (hQ : Q ⊆ Z)
    (X : Operator (Basis H Y)) :
    (restriction hQ).toLinearMap (c.channel.toLinearMap X) =
      (c.causalChannel hQ).toLinearMap
        ((restriction (c.causalBase_subset hQ)).toLinearMap X) := by
  induction c with
  | nil hY =>
    change (restriction hQ).toLinearMap
      ((restriction (Finset.Subset.refl _)).toLinearMap X) = (restriction hQ).toLinearMap X
    rw [restriction_self]
  | cons s t ih =>
    change (restriction hQ).toLinearMap
      (t.channel.toLinearMap ((s.geometry.channel s.recovery).toLinearMap X)) =
      (t.causalChannel hQ).toLinearMap
        ((s.geometry.causalChannel s.recovery (t.causalBase_subset hQ)).toLinearMap
          ((restriction (s.geometry.causalBase_subset (t.causalBase_subset hQ))).toLinearMap X))
    rw [ih hQ, s.geometry.causal_factorization]

theorem causal_factorization_linearMap (c : Circuit D Y Z) (hQ : Q ⊆ Z) :
    (restriction hQ).toLinearMap.comp c.channel.toLinearMap =
      (c.causalChannel hQ).toLinearMap.comp
        (restriction (c.causalBase_subset hQ)).toLinearMap := by
  apply LinearMap.ext
  exact c.causal_factorization hQ

theorem causal_factorization_ancilla (c : Circuit D Y Z) (hQ : Q ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × Basis H Y)) :
    ((restriction hQ).ancilla A).toLinearMap ((c.channel.ancilla A).toLinearMap X) =
      ((c.causalChannel hQ).ancilla A).toLinearMap
        (((restriction (c.causalBase_subset hQ)).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (c.causal_factorization hQ (Matrix.bipartiteBlock X a b)) x) y

theorem causal_factorization_state (c : Circuit D Y Z) (hQ : Q ⊆ Z)
    (ρ : QState (Basis H Y)) :
    restrictState hQ (c.channel.mapState ρ) =
      (c.causalChannel hQ).mapState (restrictState (c.causalBase_subset hQ) ρ) := by
  apply QState.ext
  exact c.causal_factorization hQ ρ.val

/-- Causality compares arbitrary inputs, without any common outer witness. -/
theorem outputs_eq_of_causalBase_eq (c : Circuit D Y Z) (hQ : Q ⊆ Z)
    (ρ σ : QState (Basis H Y))
    (heq : restrictState (c.causalBase_subset hQ) ρ =
      restrictState (c.causalBase_subset hQ) σ) :
    restrictState hQ (c.channel.mapState ρ) = restrictState hQ (c.channel.mapState σ) := by
  rw [c.causal_factorization_state hQ, c.causal_factorization_state hQ, heq]

end ExtendibilityPaper.PatchCircuit.Circuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.Circuit.causal_factorization,
      ``ExtendibilityPaper.PatchCircuit.Circuit.causal_factorization_linearMap,
      ``ExtendibilityPaper.PatchCircuit.Circuit.causal_factorization_ancilla,
      ``ExtendibilityPaper.PatchCircuit.Circuit.outputs_eq_of_causalBase_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
