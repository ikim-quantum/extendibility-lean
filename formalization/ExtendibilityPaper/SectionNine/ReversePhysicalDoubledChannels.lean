import ExtendibilityPaper.SectionNine.ReversePhysicalExclusiveSites
import ExtendibilityPaper.SectionNine.BridgeGluing

/-! Assemble independently calculated physical cap channels from one
old bridge witness. The two tests use only the marginal for that cap
in original occurrence coordinates. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Matrix MarkovTensor LocalPurifiabilityEntropy ImmersedStateRecovery FiniteSystem ImmersedConstraints
variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (L R S₁ S₂ : Finset Ω) (h₁ : S₁⊆L \ R) (h₂ : S₂⊆R \ L)
variable {A B D E V₁ V₂ : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂]
local notation "C" => (Basis H (L∩R))
local notation "X" => (L \ R)
local notation "Y" => (R \ L)

/-- Reverse extendibility follows from the two individually protected
cap readouts. The joint state, both exclusive-wing channels, their
positive joint output, and its two marginals are constructed. -/
theorem reverse_of_marked_cap_readouts {W : Finset Ω} (hL : L⊆W) (hR : R⊆W)
    (η : QState (Basis H W)) (σ : QState (B × C × D × E)) (ψ : QState (A × B × C × D × E))
    (hp : IsPure ψ) (hm : partialTraceLeft ψ.val = σ.val)
    (Φ₁ : QChannel (Basis H S₁) V₁) (Φ₂ : QChannel (Basis H S₂) V₂)
    (out₁ : V₁×Basis H (X \ S₁)≃ B×A) (out₂ : V₂×Basis H (Y \ S₂)≃ A×D)
    (read₁ : (amplifyLeft Φ₁).mapState
      (relabel (seamSplit H L S₁ (h₁.trans Finset.sdiff_subset)) (restrictState hL η)) =
      relabel (seamCoordinates out₁.symm (untouchedSplit H L R S₁ h₁))
        ((readBC.ancilla C).mapState (relabel swapAC ψ)))
    (read₂ : (amplifyLeft Φ₂).mapState
      (relabel (seamSplit H R S₂ (h₂.trans Finset.sdiff_subset)) (restrictState hR η)) =
      relabel (seamCoordinates out₂.symm (rightUntouchedSplit H h₂))
        (originalACD.mapState (relabel swapAC ψ))) :
    ReverseExtendible σ := by
  obtain ⟨ω,hleft,hright⟩ := exists_common_cut_inputs H L R hL hR η
  let K₁ := wingChannel (seamSplit H X S₁ h₁) out₁ Φ₁
  let K₂ := wingChannel (seamSplit H Y S₂ h₂) out₂ Φ₂
  let ref₁ := (readBC.ancilla C).mapState (relabel swapAC ψ)
  let ref₂ := originalACD.mapState (relabel swapAC ψ)
  apply reverseExtendible_of_boundary_gluings σ ψ hp hm ω K₁ K₂ {ref₁} {ref₂}
    Set.subsingleton_singleton Set.subsingleton_singleton
  · change (K₁.ancilla C).mapState _ = ref₁
    rw [hleft]
    apply relabel_injective (seamCoordinates out₁.symm (untouchedSplit H L R S₁ h₁))
    exact (represented_by_exclusive_channel H L R S₁ h₁ out₁ Φ₁ _).trans read₁
  · change (K₂.ancilla C).mapState _ = ref₂
    rw [hright]
    apply relabel_injective (seamCoordinates out₂.symm (rightUntouchedSplit H h₂))
    exact (represented_by_right_exclusive_channel H h₂ out₂ Φ₂ _).trans read₂
  · rfl
  · rfl
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_marked_cap_readouts do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
