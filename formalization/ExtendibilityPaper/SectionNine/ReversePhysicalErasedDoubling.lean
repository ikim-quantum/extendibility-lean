import ExtendibilityPaper.SectionNine.ReversePhysicalBoundarySites
import ExtendibilityPaper.SectionNine.ReversePhysicalDoubledChannels

/-! Boundary spins outside a requested finite readout are erased on their
respective wings before the two channels are applied together. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3200000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix LocalPurifiabilityEntropy ImmersedStateRecovery
variable {Ω Λ : Type*} [DecidableEq Ω] [DecidableEq Λ]
variable (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (G : Λ → Type*) [∀i,Fintype (G i)] [∀i,DecidableEq (G i)]
variable (p : FiniteLocalAxioms.Configuration Λ) {J : Finset Λ} (hj : p.support⊆J)
variable (P : Type*) [Fintype P] [DecidableEq P]
variable (L R : Finset Ω)
local notation "T" => (Basis H (L∩R))
local notation "X" => (Basis H (L \ R))
local notation "Y" => (Basis H (R \ L))
local notation "U" => (J \ p.support)
local notation "A" => (P×Basis G U)
local notation "B" => (Basis G p.B)
local notation "C" => (Basis G p.C)
local notation "D" => (Basis G p.D)
local notation "I₁" => (U∪(p.B∪p.C))
local notation "I₂" => (U∪(p.C∪p.D))
local notation "c₁" => (Finset.subset_union_right.trans (Finset.subset_union_right : p.B∪p.C⊆I₁))
local notation "c₂" => (Finset.subset_union_left.trans (Finset.subset_union_right : p.C∪p.D⊆I₂))

/-- Accept a physical readout containing the requested GBC or GCD.
The unused spins are traced locally on the corresponding wing. -/
theorem reverse_of_containing_cap_readouts {W : Finset Ω} (hL : L⊆W) (hR : R⊆W)
    (η : QState (Basis H W)) (σ : QState (Basis G J)) (ρ : QState (P×Basis G J))
    (hp : IsPure ρ) (hm : partialTraceLeft ρ.val=σ.val) (shared : T≃C)
    {V₁ V₂ : Finset Λ} (h₁ : I₁⊆V₁) (h₂ : I₂⊆V₂) (v₁ : V₁⊆J) (v₂ : V₂⊆J)
    (K₁ : QChannel X (P×Basis G (V₁ \ p.C))) (K₂ : QChannel Y (P×Basis G (V₂ \ p.C)))
    (hl : (K₁.ancilla C).mapState (relabel ((overlapLeftCoordinates H L R).trans
      (shared.prodCongr (Equiv.refl X))) (restrictState hL η)) =
      relabel (sharedOutputCoordinates G P ((c₁).trans h₁)) (((restriction v₁).ancilla P).mapState ρ))
    (hr : (K₂.ancilla C).mapState (relabel ((overlapRightCoordinates H L R).trans
      (shared.prodCongr (Equiv.refl Y))) (restrictState hR η)) =
      relabel (sharedOutputCoordinates G P ((c₂).trans h₂)) (((restriction v₂).ancilla P).mapState ρ)) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates G)).mapState (p.reference G hj σ)) := by
  let ψ := p.pureReference G P hj ρ
  obtain ⟨ξ,hx,hy⟩ := exists_common_cut_inputs H L R hL hR η
  let ω := relabel (shared.prodCongr (Equiv.refl _)) ξ
  let a₁ := QChannel.reindex (leftReferenceWing G P p J)
  let a₂ := QChannel.reindex (rightReferenceWing G P p J)
  let e₁ := eraseWing G P h₁ p.C
  let e₂ := eraseWing G P h₂ p.C
  let ref₁ := (readBC.ancilla C).mapState (relabel swapAC ψ)
  let ref₂ := originalACD.mapState (relabel swapAC ψ)
  apply reverseExtendible_of_boundary_gluings _ ψ (p.pureReference_isPure G P hj ρ hp)
    (p.pureReference_marginal G P hj σ ρ hm) ω (a₁.comp (e₁.comp K₁)) (a₂.comp (e₂.comp K₂))
    {ref₁} {ref₂} Set.subsingleton_singleton Set.subsingleton_singleton
  · change ((a₁.comp (e₁.comp K₁)).ancilla C).mapState _=ref₁
    rw [QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp]
    have hx' := congrArg (relabel (shared.prodCongr (Equiv.refl X))) hx
    change (a₁.ancilla C).mapState ((e₁.ancilla C).mapState ((K₁.ancilla C).mapState _))=_
    have hh := congrArg (K₁.ancilla C).mapState hx'
    rw [show (K₁.ancilla C).mapState (((QChannel.traceRight X Y).ancilla C).mapState ω) = _
        from hh.trans hl]
    dsimp only [e₁]
    rw [eraseWing_on_purification G P h₁ c₁,restriction_comp_ancilla_state]
    dsimp only [ref₁,ψ]
    rw [finite_cap_reference_left]
    rw [←leftOutput_coordinates]
    apply QState.ext
    ext x y
    rfl
  · change ((a₂.comp (e₂.comp K₂)).ancilla C).mapState _=ref₂
    rw [QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp]
    have hy' := congrArg (relabel (shared.prodCongr (Equiv.refl Y))) hy
    have hh := congrArg (K₂.ancilla C).mapState hy'
    rw [show (K₂.ancilla C).mapState (((QChannel.traceLeft X Y).ancilla C).mapState ω) = _
        from hh.trans hr]
    dsimp only [e₂]
    rw [eraseWing_on_purification G P h₂ c₂,restriction_comp_ancilla_state]
    dsimp only [ref₂,ψ]
    rw [finite_cap_reference_right]
    rw [←rightOutput_coordinates]
    apply QState.ext
    ext x y
    rfl
  · rfl
  · rfl
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_containing_cap_readouts do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
