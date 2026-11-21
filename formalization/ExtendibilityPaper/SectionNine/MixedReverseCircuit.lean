import ExtendibilityPaper.SectionNine.MixedReverse
import ExtendibilityPaper.SectionNine.MixedReverseGateRelabel
import ExtendibilityPaper.SectionNine.ReverseCircuit

/-! Circuit invariance on mixed finite physical hosts, with arbitrary
commuting gates per layer and the five manuscript light-cone hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024

namespace ExtendibilityPaper.SectionNine
open FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.Configuration FiniteLocalAxioms.CircuitInvariance
open MarkovTensor LocalPurifiabilityEntropy
variable {Ω : Type*} [DecidableEq Ω] {V : Finset Ω}
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

namespace PurifiedHost

private theorem preserves_dual (g : Gate H V) {p : Configuration Ω} (hp : p.support ⊆ V)
    (hg : g.Preserves p) : (gate g).Preserves (dual (whole V) (lift p)) := by
  rcases hg with hd | hB | hC | hD | hE
  · right; right; left
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(gate g).supp_subset hx, ?_⟩
    rw [lift_support]
    exact Finset.disjoint_left.mp ((Finset.disjoint_image (Option.some_injective Ω)).mpr hd) hx
  · exact Or.inr (Or.inl (Finset.image_subset_image hB))
  · left
    rw [dual_support _ (lifted_subset hp)]
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp hy).2 (Finset.image_subset_image hC hx)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.image_subset_image hD))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.image_subset_image hE))))

/-- The pure enlarged host identifies reverse recovery on a physical
mixed BCDE marginal with ordinary recovery for the complementary configuration. -/
theorem physical_iff_dual (p : Configuration Ω) (hp : p.support ⊆ V) (σ : QState (Basis H V))
    (ψ : QState (Basis (spin H V) (whole V))) (hψ : IsPure ψ)
    (hσ : restrictState (physical_subset V) ψ = relabel (physicalBasis H V V) σ) :
    ReverseExtendible (physicalBCDE H p hp σ) ↔
      (dual (whole V) (lift p)).Extendible (spin H V)
        ((dual (whole V) (lift p)).reference (spin H V) (dual_support_subset _ (lifted_subset hp)) ψ) := by
  rw [← physicalBCDE_of_marginal H p hp σ ψ hσ,reverseExtendible_relabel_iff,
    ← reversePhysicalState_iff_physical,reversePhysicalState_iff_dual _ _ _ _ hψ]

end PurifiedHost

/-- A reversible gate supported in one component, or outside BCDE, preserves
reverse recovery for an arbitrary mixed global reference. -/
theorem reverse_gate_preserves (g : Gate H V) {p : Configuration Ω} (hp : p.support ⊆ V)
    (hg : g.Preserves p) (σ : QState (Basis H V)) (h : ReverseExtendible (physicalBCDE H p hp σ)) :
    ReverseExtendible (physicalBCDE H p hp (g.apply σ)) := by
  let ψ := PurifiedHost.state H σ
  let G := PurifiedHost.gate g
  have hψ := PurifiedHost.pure H σ
  have hm := PurifiedHost.physical_marginal H σ
  have hφ : IsPure (G.apply ψ) := reversible_pure G.act G.symm.act
    (gateChannel_left_inverse G.supp_subset _ _ G.bwd_fwd)
    (gateChannel_left_inverse G.supp_subset _ _ G.fwd_bwd) ψ hψ
  apply (PurifiedHost.physical_iff_dual p hp (g.apply σ) (G.apply ψ) hφ
    (PurifiedHost.gate_marginal g ψ σ hm)).mpr
  apply Gate.extendible_apply _ (PurifiedHost.preserves_dual g hp hg) ψ
  exact (PurifiedHost.physical_iff_dual p hp σ ψ hψ hm).mp h

/-- Theorem 9.14 for a circuit on a finite physical host containing the final
reference's light cone. The input is any mixed state and the conclusion tests
the actual output BCDE marginal. -/
theorem reverse_circuit_invariance_mixed (lc : LightCone Ω) (c : List (Layer H V))
    (hc : ∀ L ∈ c, L.Local lc) {p q : Configuration Ω}
    (hBE : lc.iter (2*c.length) (p.B ∪ p.E) ⊆ q.B ∪ q.E)
    (hDE : lc.iter (2*c.length) (p.D ∪ p.E) ⊆ q.D ∪ q.E)
    (hC : q.C ⊆ p.C) (hs : lc.iter (2*c.length) p.support ⊆ q.support)
    (hnb : lc.nb p.C ⊆ p.support) (hV : lc.iter c.length q.support ⊆ V)
    (σ : QState (Basis H V))
    (hσ : ReverseExtendible (physicalBCDE H p
      ((lc.subset_iter _ _).trans (hs.trans ((lc.subset_iter _ _).trans hV))) σ)) :
    ReverseExtendible (physicalBCDE H q ((lc.subset_iter _ _).trans hV) (Layer.applyCircuit c σ)) := by
  let P (r : Configuration Ω) (τ : QState (Basis H V)) :=
    ∃ hr : r.support ⊆ V, ReverseExtendible (physicalBCDE H r hr τ)
  have law : Layer.ConfigurationLaws P := by
    constructor
    · intro p' q' τ h hq hτ
      obtain ⟨_, hτ⟩ := hτ
      exact ⟨hq, reverse_geometric_monotonicity_mixed H hq h τ hτ⟩
    · intro p' τ g hg hτ
      obtain ⟨hp, hτ⟩ := hτ
      exact ⟨hp, reverse_gate_preserves g hp hg τ hτ⟩
  have hq := (lc.subset_iter _ _).trans hV
  have hp := (lc.subset_iter _ _).trans (hs.trans hq)
  obtain ⟨_,hout⟩ := Layer.property_circuit law lc c hc hBE hDE hC hs hnb hq σ ⟨hp,hσ⟩
  exact hout

end ExtendibilityPaper.SectionNine
