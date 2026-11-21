import ExtendibilityPaper.Quantum.PatchCausalLocal
import ExtendibilityPaper.SectionNine.FiberReference

/-! One moving annulus in Proposition 9.5. A collar circuit prepares the
causal base from a frozen source marginal. The causal subcircuit then
prepares the target marginal from that base. Only the local comparison
host needs a reference state. -/

noncomputable section
namespace ExtendibilityPaper.SectionNine
open FiniteSystem PatchCircuit

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z A Q V W₀ Wx : Finset Ω} {ι κ : Type*}
variable {D : LocalConstraints H W ι} {D₀ : LocalConstraints H W₀ κ}

/-- A collar grower recovers agreement on the actual backward causal base,
which may extend past the original frozen annulus. Both inputs extend to
consistent states on the collar grower's host. -/
theorem transport_reference_across_cone
    (c : Circuit D Y Z) (hQZ : Q ⊆ Z)
    (grow : Circuit D₀ A (c.causalBase Q))
    (hY : Y ⊆ Wx) (h₀ : W₀ ⊆ Wx) (hV : W₀ ⊆ V) (hQV : Q ⊆ V)
    (ψ : QState (Basis H Wx)) (τ : QState (Basis H V))
    (hin : D₀.IsConsistent (restrictState h₀ ψ))
    (href : D₀.IsConsistent (restrictState hV τ))
    (hactive : c.MatchesCausal Q τ)
    (hfrozen : restrictState (grow.source_subset.trans h₀) ψ =
      restrictState (grow.source_subset.trans hV) τ) :
    restrictState hQZ (c.channel.mapState (restrictState hY ψ)) = restrictState hQV τ := by
  have hψ := PatchCircuit.extension_reference grow (restrictState h₀ ψ) hin
  have hτ := PatchCircuit.extension_reference grow (restrictState hV τ) href
  simp only [restrictState_trans] at hψ hτ
  have hbase := hψ.symm.trans ((congrArg grow.channel.mapState hfrozen).trans hτ)
  rw [c.causal_factorization_state hQZ, restrictState_trans,
    show restrictState ((c.causalBase_subset hQZ).trans hY) ψ =
      restrictState (c.causalBase_subset_host hQV (Circuit.MatchesCausal.supports c hactive)) τ
      from hbase]
  exact c.causal_reconstruct hQZ τ hQV hactive

/-- On immersed labels the input need only admit a positive extension.
The frozen marginal is imposed on the visible input. This formulation can
be applied once per annulus even if their two local reference hosts overlap. -/
theorem transport_reference_from_witness
    (c : Circuit D Y Z) (hQZ : Q ⊆ Z) (grow : Circuit D₀ A (c.causalBase Q))
    (hAY : A ⊆ Y) (hY : Y ⊆ Wx) (h₀ : W₀ ⊆ Wx) (hV : W₀ ⊆ V) (hQV : Q ⊆ V)
    (ρ : QState (Basis H Y)) (τ : QState (Basis H V))
    (hwitness : ∃ ψ : QState (Basis H Wx), restrictState hY ψ = ρ ∧
      D₀.IsConsistent (restrictState h₀ ψ))
    (href : D₀.IsConsistent (restrictState hV τ)) (hactive : c.MatchesCausal Q τ)
    (hfrozen : restrictState hAY ρ = restrictState (grow.source_subset.trans hV) τ) :
    restrictState hQZ (c.channel.mapState ρ) = restrictState hQV τ := by
  obtain ⟨ψ,rfl,hψ⟩ := hwitness
  rw [restrictState_trans] at hfrozen
  exact transport_reference_across_cone c hQZ grow hY h₀ hV hQV ψ τ hψ href hactive hfrozen

end ExtendibilityPaper.SectionNine
