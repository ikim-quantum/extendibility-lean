import ExtendibilityPaper.Quantum.DoubledFiniteSourceRecovery
import ExtendibilityPaper.SectionNine.Reverse

/-! The reference readouts in the two reverse cap equations are literal
GBC and GCD marginals of one finite purification.  All unused physical
sites remain in the common purifier G. -/
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Matrix MarkovTensor FiniteSystem LocalPurifiabilityEntropy ImmersedStateRecovery
open DoubledFiniteSourceRecovery
variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (p : FiniteLocalAxioms.Configuration Ω) {V : Finset Ω} (h : p.support⊆V)
variable (P : Type*) [Fintype P] [DecidableEq P]
def leftReferenceOrder (A B C : Type*) : (A×B×C)≃C×B×A where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv _ := rfl
  right_inv _ := rfl

def rightReferenceOrder (A C D : Type*) : (A×C×D)≃C×A×D where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

local notation "A" => (P × Basis H (V \ p.support))
local notation "B" => (Basis H p.B)
local notation "C" => (Basis H p.C)
local notation "D" => (Basis H p.D)

def finiteCapLeftCoordinates : P × Basis H ((V \ p.support) ∪ (p.B ∪ p.C)) ≃ C × B × A :=
  (originalLeftCoordinates (H:=H) P p V).trans (leftReferenceOrder A B C)

def finiteCapRightCoordinates : P × Basis H ((V \ p.support) ∪ (p.C ∪ p.D)) ≃ C × A × D :=
  (originalRightCoordinates (H:=H) P p V).trans (rightReferenceOrder A C D)

theorem finite_cap_reference_left (ρ : QState (P × Basis H V)) :
    (readBC.ancilla C).mapState (relabel swapAC (p.pureReference H P h ρ)) =
      relabel (finiteCapLeftCoordinates H p P)
        (((restriction (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans h))).ancilla P).mapState ρ) := by
  have he : (readBC.ancilla C).mapState (relabel swapAC (p.pureReference H P h ρ)) =
      relabel (leftReferenceOrder A B C) ((readBC.ancilla A).mapState (p.pureReference H P h ρ)) := by
    apply QState.ext
    ext ⟨c,b,a⟩ ⟨c',b',a'⟩
    rfl
  rw [he,pureReference_left]
  rfl

theorem finite_cap_reference_right (ρ : QState (P × Basis H V)) :
    originalACD.mapState (relabel swapAC (p.pureReference H P h ρ)) =
      relabel (finiteCapRightCoordinates H p P)
        (((restriction (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans h))).ancilla P).mapState ρ) := by
  have he : originalACD.mapState (relabel swapAC (p.pureReference H P h ρ)) =
      relabel (rightReferenceOrder A C D) (originalACD.mapState (p.pureReference H P h ρ)) := by
    apply QState.ext
    ext ⟨c,a,d⟩ ⟨c',a',d'⟩
    change originalACD.toLinearMap _ (c,a,d) (c',a',d') =
      originalACD.toLinearMap _ (a,c,d) (a',c',d')
    rw [originalACD_apply,originalACD_apply]
    rfl
  rw [he,pureReference_right]
  rfl
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.finite_cap_reference_left,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.finite_cap_reference_right] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
