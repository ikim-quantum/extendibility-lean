import ExtendibilityPaper.Quantum.DoubledReadoutRecovery
import ExtendibilityPaper.Quantum.GluedSource
import ExtendibilityPaper.Quantum.BoundaryGluingCollar

/-! A single positive bridge witness supplies both cut inputs.
The shared sites are the intersection of the two marked regions in the
original source. Distinct occurrences at coincident ambient points stay
distinct in this decomposition. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints DoubledReadoutRecovery

variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (L R : Finset Ω)
local notation "F" => (L ∩ R)
local notation "X" => (L \ R)
local notation "Y" => (R \ L)

/-- The exact three groups of old occurrence sites that feed the two caps. -/
def cutInputFactors : Factors H (Basis H F) (Basis H X) (Basis H Y) where
  shared := F
  left := X
  right := Y
  disjoint_shared_left := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 (Finset.mem_inter.mp h).2
  disjoint_shared_right := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 (Finset.mem_inter.mp h).1
  disjoint_left_right := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  sharedCoordinates := Equiv.refl _
  leftCoordinates := Equiv.refl _
  rightCoordinates := Equiv.refl _

local notation "f" => (cutInputFactors H L R)

private theorem input_left_eq : L=(f).leftSites := by
  ext i
  change _ ↔ i∈F∪X
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

private theorem input_right_eq : R=(f).rightSites := by
  ext i
  change _ ↔ i∈F∪Y
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

def overlapLeftCoordinates : Basis H L ≃ Basis H F × Basis H X :=
  (ImmersedConstraints.basisCast (input_left_eq H L R)).trans (f).leftCoordinates'

def overlapRightCoordinates : Basis H R ≃ Basis H F × Basis H Y :=
  (ImmersedConstraints.basisCast (input_right_eq H L R)).trans (f).rightCoordinates'

/-- Both retained states are marginals of one positive state, obtained by
restricting the original witness to the union of their site sets. -/
theorem exists_common_cut_inputs {W : Finset Ω} (hL : L⊆W) (hR : R⊆W)
    (η : QState (Basis H W)) :
    ∃ ω : QState (Basis H F × Basis H X × Basis H Y),
      ((QChannel.traceRight (Basis H X) (Basis H Y)).ancilla (Basis H F)).mapState ω =
        relabel (overlapLeftCoordinates H L R) (restrictState hL η) ∧
      ((QChannel.traceLeft (Basis H X) (Basis H Y)).ancilla (Basis H F)).mapState ω =
        relabel (overlapRightCoordinates H L R) (restrictState hR η) := by
  have hs : (f).support⊆W := by
    intro i hi
    change i∈(F∪X)∪Y at hi
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at hi
    rcases hi with (⟨hl,_⟩ | ⟨hl,_⟩) | ⟨hr,_⟩
    · exact hL hl
    · exact hL hl
    · exact hR hr
  let τ := restrictState hs η
  let ω := relabel ((f).coordinates.trans (Equiv.prodAssoc _ _ _)) τ
  refine ⟨ω,?_,?_⟩
  · apply QState.ext
    ext ⟨c,x⟩ ⟨c',x'⟩
    have h := congrFun (congrFun ((f).leftReadout_eq hs η.val).symm (c,x)) (c',x')
    apply h.trans
    change ((f).leftReadout hs).toLinearMap η.val (c,x) (c',x') = _
    have eq := DoubledReadoutRecovery.basisCast_restriction (H:=H) (input_left_eq H L R) hL
      ((f).left_subset.trans hs) η.val
    exact congrFun (congrFun eq.symm ((f).leftCoordinates'.symm (c,x))) ((f).leftCoordinates'.symm (c',x'))
  · apply QState.ext
    ext ⟨c,y⟩ ⟨c',y'⟩
    have h := congrFun (congrFun ((f).rightReadout_eq hs η.val).symm (c,y)) (c',y')
    apply h.trans
    change ((f).rightReadout hs).toLinearMap η.val (c,y) (c',y') = _
    have eq := DoubledReadoutRecovery.basisCast_restriction (H:=H) (input_right_eq H L R) hR
      ((f).right_subset.trans hs) η.val
    exact congrFun (congrFun eq.symm ((f).rightCoordinates'.symm (c,y))) ((f).rightCoordinates'.symm (c',y'))
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_common_cut_inputs do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
