import ExtendibilityPaper.SectionNine.ReversePhysicalDoubledChannels
import ExtendibilityPaper.SectionNine.ReversePhysicalFiniteReference

/-! Compute reverse extendibility for the actual finite BCDE marginal,
with the bridge's common occurrence labels identified with physical C.
Each cap is tested against an ordinary physical restriction. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor ImmersedConstraints Matrix LocalPurifiabilityEntropy ImmersedStateRecovery

private theorem change_common {S C X Y : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : S≃C) (K : QChannel X Y) (ρ : QState (S×X)) :
    relabel (f.symm.prodCongr (Equiv.refl _))
        ((K.ancilla C).mapState (relabel (f.prodCongr (Equiv.refl _)) ρ)) =
      (K.ancilla S).mapState ρ := by
  apply QState.ext
  ext ⟨s,y⟩ ⟨t,z⟩
  change K.toLinearMap (fun x x' => ρ.val (f.symm (f s),x) (f.symm (f t),x')) y z = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

variable {Ω Λ : Type*} [DecidableEq Ω] [DecidableEq Λ]
variable (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (G : Λ → Type*) [∀i,Fintype (G i)] [∀i,DecidableEq (G i)]
variable (p : FiniteLocalAxioms.Configuration Λ) {J : Finset Λ} (hJ : p.support⊆J)
variable (P : Type*) [Fintype P] [DecidableEq P]
variable (L R S₁ S₂ : Finset Ω) (h₁ : S₁⊆L \ R) (h₂ : S₂⊆R \ L)
variable {Z₁ Z₂ : Type*} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]
local notation "S" => (Basis H (L∩R))
local notation "X" => (L \ R)
local notation "Y" => (R \ L)
local notation "A" => (P × Basis G (J \ p.support))
local notation "B" => (Basis G p.B)
local notation "C" => (Basis G p.C)
local notation "D" => (Basis G p.D)

/-- The two independent marked channels settle the actual finite
configuration when their ordinary physical GBC and GCD readouts agree. -/
theorem reverse_of_finite_cap_readouts {W : Finset Ω} (hL : L⊆W) (hR : R⊆W)
    (η : QState (Basis H W)) (σ : QState (Basis G J)) (ρ : QState (P × Basis G J))
    (hp : IsPure ρ) (hm : partialTraceLeft ρ.val=σ.val)
    (shared : S≃C) (Φ₁ : QChannel (Basis H S₁) Z₁) (Φ₂ : QChannel (Basis H S₂) Z₂)
    (out₁ : Z₁×Basis H (X \ S₁)≃ B×A) (out₂ : Z₂×Basis H (Y \ S₂)≃ A×D)
    (read₁ : (amplifyLeft Φ₁).mapState
      (relabel (seamSplit H L S₁ (h₁.trans Finset.sdiff_subset)) (restrictState hL η)) =
      relabel (((finiteCapLeftCoordinates G p P).trans (shared.symm.prodCongr (Equiv.refl _))).trans
        (seamCoordinates out₁.symm (untouchedSplit H L R S₁ h₁)))
        (((restriction (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hJ))).ancilla P).mapState ρ))
    (read₂ : (amplifyLeft Φ₂).mapState
      (relabel (seamSplit H R S₂ (h₂.trans Finset.sdiff_subset)) (restrictState hR η)) =
      relabel (((finiteCapRightCoordinates G p P).trans (shared.symm.prodCongr (Equiv.refl _))).trans
        (seamCoordinates out₂.symm (rightUntouchedSplit H h₂)))
        (((restriction (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hJ))).ancilla P).mapState ρ)) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates G)).mapState (p.reference G hJ σ)) := by
  let ψ := p.pureReference G P hJ ρ
  obtain ⟨ξ,hl,hr⟩ := exists_common_cut_inputs H L R hL hR η
  let ω := relabel (shared.prodCongr (Equiv.refl _)) ξ
  let K₁ := wingChannel (seamSplit H X S₁ h₁) out₁ Φ₁
  let K₂ := wingChannel (seamSplit H Y S₂ h₂) out₂ Φ₂
  let ref₁ := (readBC.ancilla C).mapState (relabel swapAC ψ)
  let ref₂ := originalACD.mapState (relabel swapAC ψ)
  apply reverseExtendible_of_boundary_gluings _ ψ (p.pureReference_isPure G P hJ ρ hp)
    (p.pureReference_marginal G P hJ σ ρ hm) ω K₁ K₂ {ref₁} {ref₂}
    Set.subsingleton_singleton Set.subsingleton_singleton
  · change (K₁.ancilla C).mapState _ = ref₁
    let u := seamCoordinates out₁.symm (untouchedSplit H L R S₁ h₁)
    apply relabel_injective ((shared.symm.prodCongr (Equiv.refl _)).trans u)
    have he := change_common shared K₁ (((QChannel.traceRight (Basis H X) (Basis H Y)).ancilla S).mapState ξ)
    have hh := congrArg (relabel u) he
    apply hh.trans
    rw [hl,represented_by_exclusive_channel,read₁]
    dsimp only [ref₁,ψ]
    rw [finite_cap_reference_left]
    rfl
  · change (K₂.ancilla C).mapState _ = ref₂
    let u := seamCoordinates out₂.symm (rightUntouchedSplit H h₂)
    apply relabel_injective ((shared.symm.prodCongr (Equiv.refl _)).trans u)
    have he := change_common shared K₂ (((QChannel.traceLeft (Basis H X) (Basis H Y)).ancilla S).mapState ξ)
    have hh := congrArg (relabel u) he
    apply hh.trans
    rw [hr,represented_by_right_exclusive_channel,read₂]
    dsimp only [ref₂,ψ]
    rw [finite_cap_reference_right]
    rfl
  · rfl
  · rfl
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_finite_cap_readouts do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
