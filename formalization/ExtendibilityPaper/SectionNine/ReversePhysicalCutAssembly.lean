import ExtendibilityPaper.SectionNine.ReversePhysicalSharedCoordinate
import ExtendibilityPaper.SectionNine.ReversePhysicalErasedDoubling

/-! Assemble the two Section 8 seam caps. Each input acts only on its
actual active subset, and its site's output parametrization is checked on
the shared partial trace. The larger protected physical regions may include
additional face spins. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2800000
set_option quotPrecheck false
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints LocalPurifiabilityEntropy ImmersedStateRecovery

section One
variable {S C A B X U T Y : Type*}
  [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
  [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]

def preservesSharedTrace (shared : S≃C) (untouched : T≃S×U) (physical : B×T≃C×Y) : Prop :=
  let full := (seamCoordinates (Equiv.refl (B×U)) untouched).trans physical
  ∀ M : Operator (S×B×U), partialTraceRight ((QChannel.reindex full).toLinearMap M)=
    (QChannel.reindex shared).toLinearMap (partialTraceRight M)

theorem exists_physical_seam_wing (shared : S≃C) (split : X≃A×U) (untouched : T≃S×U)
    (physical : B×T≃C×Y) (cap : QChannel A B) (trace : preservesSharedTrace shared untouched physical)
    (ρ : QState (S×X)) :
    ∃ (K : QChannel X Y), (K.ancilla C).mapState (relabel (shared.prodCongr (Equiv.refl _)) ρ) =
      relabel physical ((amplifyLeft cap).mapState (relabel (seamCoordinates split untouched) ρ)) := by
  let : Nonempty S := nonempty_shared_of_state ρ
  obtain ⟨wing,hwing⟩ := exists_wing_of_shared_restriction shared split untouched physical cap trace
  let K₀ := wingChannel split (Equiv.refl (B×U)) cap
  refine ⟨(QChannel.reindex wing).comp K₀,?_⟩
  rw [hwing ρ]
  apply QState.ext
  ext ⟨s,y⟩ ⟨t,z⟩
  rfl
end One

variable {Ω Λ : Type*} [DecidableEq Ω] [DecidableEq Λ]
variable (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (G : Λ → Type*) [∀i,Fintype (G i)] [∀i,DecidableEq (G i)]
variable (p : FiniteLocalAxioms.Configuration Λ) {J : Finset Λ} (hj : p.support⊆J)
variable (P : Type*) [Fintype P] [DecidableEq P]
variable (L R A₁ A₂ : Finset Ω) (a₁ : A₁⊆L \ R) (a₂ : A₂⊆R \ L)
local notation "S" => (Basis H (L∩R))
local notation "X" => (L \ R)
local notation "Y" => (R \ L)
local notation "C" => (Basis G p.C)
local notation "U" => (J \ p.support)
local notation "I₁" => (U∪(p.B∪p.C))
local notation "I₂" => (U∪(p.C∪p.D))
local notation "c₁" => (Finset.subset_union_right.trans (Finset.subset_union_right : p.B∪p.C⊆I₁))
local notation "c₂" => (Finset.subset_union_left.trans (Finset.subset_union_right : p.C∪p.D⊆I₂))
variable {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]

theorem reverse_of_two_seam_caps {W : Finset Ω} (hL : L⊆W) (hR : R⊆W)
    (η : QState (Basis H W)) (σ : QState (Basis G J)) (ρ : QState (P×Basis G J))
    (hp : IsPure ρ) (hm : partialTraceLeft ρ.val=σ.val) (shared : S≃C)
    {V₁ V₂ : Finset Λ} (h₁ : I₁⊆V₁) (h₂ : I₂⊆V₂) (v₁ : V₁⊆J) (v₂ : V₂⊆J)
    (cap₁ : QChannel (Basis H A₁) B₁) (cap₂ : QChannel (Basis H A₂) B₂)
    (phys₁ : B₁×Basis H (L \ A₁)≃C×P×Basis G (V₁ \ p.C))
    (phys₂ : B₂×Basis H (R \ A₂)≃C×P×Basis G (V₂ \ p.C))
    (t₁ : preservesSharedTrace shared (untouchedSplit H L R A₁ a₁) phys₁)
    (t₂ : preservesSharedTrace shared (rightUntouchedSplit H a₂) phys₂)
    (r₁ : relabel phys₁ ((amplifyLeft cap₁).mapState
      (relabel (seamSplit H L A₁ (a₁.trans Finset.sdiff_subset)) (restrictState hL η))) =
      relabel (sharedOutputCoordinates G P ((c₁).trans h₁)) (((restriction v₁).ancilla P).mapState ρ))
    (r₂ : relabel phys₂ ((amplifyLeft cap₂).mapState
      (relabel (seamSplit H R A₂ (a₂.trans Finset.sdiff_subset)) (restrictState hR η))) =
      relabel (sharedOutputCoordinates G P ((c₂).trans h₂)) (((restriction v₂).ancilla P).mapState ρ)) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates G)).mapState (p.reference G hj σ)) := by
  let left := relabel (overlapLeftCoordinates H L R) (restrictState hL η)
  let right := relabel (overlapRightCoordinates H L R) (restrictState hR η)
  obtain ⟨K₁,hK₁⟩ := exists_physical_seam_wing shared (seamSplit H X A₁ a₁)
    (untouchedSplit H L R A₁ a₁) phys₁ cap₁ t₁ left
  obtain ⟨K₂,hK₂⟩ := exists_physical_seam_wing shared (seamSplit H Y A₂ a₂)
    (rightUntouchedSplit H a₂) phys₂ cap₂ t₂ right
  apply reverse_of_containing_cap_readouts H G p hj P L R hL hR η σ ρ hp hm shared h₁ h₂ v₁ v₂ K₁ K₂
  · apply hK₁.trans
    apply Eq.trans _ r₁
    apply congrArg (relabel phys₁)
    apply congrArg (amplifyLeft cap₁).mapState
    exact congrArg (fun e => relabel e (restrictState hL η)) (original_split_factors H L R A₁ a₁)
  · apply hK₂.trans
    apply Eq.trans _ r₂
    apply congrArg (relabel phys₂)
    apply congrArg (amplifyLeft cap₂).mapState
    exact congrArg (fun e => relabel e (restrictState hR η)) (right_original_split_factors H a₂)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_of_two_seam_caps do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
     throwError "Unexpected axiom {ax}"
