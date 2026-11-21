import ExtendibilityPaper.SectionNine.ReversePhysicalCommonInputs
import ExtendibilityPaper.SectionNine.ReversePhysicalWing

/-! A cap supported on sites away from the opposite retained sheet is a
channel on its exclusive wing. The common factor and basis changes are
calculated solely from the original source occurrence sets. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints
variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable (L R A : Finset Ω) (hA : A⊆L \ R)
local notation "C" => (L∩R)
local notation "X" => (L \ R)
local notation "U" => (X \ A)
local notation "T" => (L \ A)

def seamSplit (h : A⊆L) : Basis H L ≃ Basis H A × Basis H T :=
  castSplit (by ext i; simp only [Finset.mem_union,Finset.mem_sdiff]; have ha := @h i; tauto)
    (Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi)

def untouchedSplit : Basis H T ≃ Basis H C × Basis H U :=
  castSplit (by
    ext i
    have ha : i∈A → i∈L ∧ i∉R := fun hi => Finset.mem_sdiff.mp (hA hi)
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto)
    (Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
      (Finset.mem_inter.mp hi).2)

/-- The abstract passage from common-first to seam-first coordinates is
the literal split on the original site set. -/
theorem original_split_factors :
    (overlapLeftCoordinates H L R).trans
      (seamCoordinates (seamSplit H X A hA) (untouchedSplit H L R A hA)) =
    seamSplit H L A (hA.trans Finset.sdiff_subset) := by
  apply Equiv.ext
  intro v
  apply Prod.ext
  · rfl
  · funext i
    simp [overlapLeftCoordinates,cutInputFactors,DoubledReadoutRecovery.Factors.leftCoordinates',
        seamCoordinates,commonToSeam,untouchedSplit,seamSplit,castSplit,basisCast,unionSplit]
    split <;> rfl

variable {Z B : Type*} [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
/-- The physical channel calculated on an original retained region is a
channel on its exclusive wing when the common sites are unchanged. -/
theorem represented_by_exclusive_channel (output : B×Basis H U≃Z)
    (cap : QChannel (Basis H A) B) (η : QState (Basis H L)) :
    let split := seamSplit H X A hA
    let unt := untouchedSplit H L R A hA
    relabel (seamCoordinates output.symm unt)
      (((wingChannel split output cap).ancilla (Basis H C)).mapState
        (relabel (overlapLeftCoordinates H L R) η)) =
    (amplifyLeft cap).mapState (relabel (seamSplit H L A (hA.trans Finset.sdiff_subset)) η) := by
  have h := wingChannel_preserves_common (seamSplit H X A hA) output (untouchedSplit H L R A hA) cap
    (relabel (overlapLeftCoordinates H L R) η)
  apply h.trans
  apply congrArg (amplifyLeft cap).mapState
  exact congrArg (fun e => relabel e η) (original_split_factors H L R A hA)
section Right
variable {L R A : Finset Ω} (h : A⊆R \ L)

/-- At the opposite cut the same shared occurrence group uses the same order. -/
def rightUntouchedSplit : Basis H (R \ A) ≃ Basis H (L∩R) × Basis H ((R \ L) \ A) :=
  (untouchedSplit H R L A h).trans
    (Equiv.prodCongr (basisCast (Finset.inter_comm R L)) (Equiv.refl _))

theorem right_original_split_factors :
    (overlapRightCoordinates H L R).trans
      (seamCoordinates (seamSplit H (R \ L) A h) (rightUntouchedSplit H h)) =
    seamSplit H R A (h.trans Finset.sdiff_subset) := by
  apply Equiv.ext
  intro v
  apply Prod.ext
  · rfl
  · funext i
    simp [overlapRightCoordinates,cutInputFactors,DoubledReadoutRecovery.Factors.rightCoordinates',
      seamCoordinates,commonToSeam,rightUntouchedSplit,untouchedSplit,seamSplit,castSplit,basisCast,unionSplit]
    split <;> rfl

theorem represented_by_right_exclusive_channel
    (output : B×Basis H ((R \ L) \ A)≃Z)
    (cap : QChannel (Basis H A) B) (η : QState (Basis H R)) :
    let split := seamSplit H (R \ L) A h
    let unt := rightUntouchedSplit H h
    relabel (seamCoordinates output.symm unt)
      (((wingChannel split output cap).ancilla (Basis H (L∩R))).mapState
        (relabel (overlapRightCoordinates H L R) η)) =
    (amplifyLeft cap).mapState (relabel (seamSplit H R A (h.trans Finset.sdiff_subset)) η) := by
  have heq := wingChannel_preserves_common (seamSplit H (R \ L) A h) output
    (rightUntouchedSplit H h) cap (relabel (overlapRightCoordinates H L R) η)
  apply heq.trans
  apply congrArg (amplifyLeft cap).mapState
  exact congrArg (fun e => relabel e η) (right_original_split_factors H h)
end Right
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.represented_by_exclusive_channel,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.represented_by_right_exclusive_channel] do
   for ax in ← Lean.collectAxioms decl do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
