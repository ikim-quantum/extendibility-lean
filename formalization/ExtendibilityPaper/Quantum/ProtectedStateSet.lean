import ExtendibilityPaper.Quantum.Mixture
import ExtendibilityPaper.Quantum.CommonWitness

/-! Fibers fixing a complete joint readout, including arbitrary external correlations. -/
noncomputable section
namespace ExtendibilityPaper
variable {A B K : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype K] [DecidableEq K]

/-- The readout K may contain a protected collar jointly with a spectator. -/
def StateSet.fiber (S : StateSet A) (readout : QChannel A K) (τ : QState K) : StateSet A :=
  {ρ | ρ ∈ S ∧ readout.mapState ρ = τ}

theorem StateSet.fiber_convex {S : StateSet A} (hS : S.IsConvex)
    (readout : QChannel A K) (τ : QState K) : (S.fiber readout τ).IsConvex := by
  apply (StateSet.isConvex_iff_mix _).mpr
  intro ρ hρ σ hσ a b ha hb hab
  constructor
  · exact (StateSet.isConvex_iff_mix S).mp hS ρ hρ.1 σ hσ.1 a b ha hb hab
  · rw [QChannel.mapState_mix, hρ.2, hσ.2, QState.mix_self]

/-- Once a channel isomorphism preserves the complete readout in both
directions, the same physical channels restrict to every prescribed fiber. -/
def ChannelIso.onFiber {S : StateSet A} {T : StateSet B} (e : ChannelIso S T)
    (readA : QChannel A K) (readB : QChannel B K)
    (hf : ∀ ρ ∈ S, readB.mapState (e.forward.mapState ρ) = readA.mapState ρ)
    (hb : ∀ σ ∈ T, readA.mapState (e.backward.mapState σ) = readB.mapState σ)
    (τ : QState K) : ChannelIso (S.fiber readA τ) (T.fiber readB τ) where
  forward := e.forward
  backward := e.backward
  forward_mem := by
    intro ρ hρ
    exact ⟨e.forward_mem ρ hρ.1, (hf ρ hρ.1).trans hρ.2⟩
  backward_mem := by
    intro σ hσ
    exact ⟨e.backward_mem σ hσ.1, (hb σ hσ.1).trans hσ.2⟩
  backward_forward := fun ρ hρ => e.backward_forward ρ hρ.1
  forward_backward := fun σ hσ => e.forward_backward σ hσ.1

end ExtendibilityPaper
