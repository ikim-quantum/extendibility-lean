import ExtendibilityPaper.SectionEight.GluedExtensionCoordinates
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness

/-! The four occurrence blocks of the retained cut readout are a
specified permutation of physical sites after ordinary partial trace. -/
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight FiniteSystem MarkovTensor Matrix ImmersedConstraints Set
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source H X)
  {K : Set X} (hi : InjOn s.map K) {A B C T : Finset s.Occurrence}
  (q : FourParts (s.regionSites K) A B C T)
  (P : Type*) [Fintype P] [DecidableEq P]
local notation "𝔹" => Basis s.localBasis

def capPhysicalCoordinates (hb : Bornology.IsBounded (s.map '' K)) :
    P × H.RegionBasis (s.map '' K) hb ≃ (((P × 𝔹 A) × 𝔹 B) × 𝔹 C) × 𝔹 T :=
  (((Equiv.prodCongr (Equiv.refl P) (FiniteEmbeddedWitness.basisEquiv s hi hb).symm).trans
    (q.withSpectator s.localBasis P)).trans (Equiv.prodAssoc _ _ _).symm).trans (Equiv.prodAssoc _ _ _).symm

theorem capPhysicalReadout {D : Set E} (hD : Bornology.IsBounded D) (hd : s.map '' K⊆D)
    (ψ : QState (P × H.RegionBasis D hD)) :
    groupLeft (groupLeft (relabel (q.withSpectator s.localBasis P)
      (((FiniteEmbeddedWitness.toSource s hi hD hd).ancilla P).mapState ψ))) =
    relabel (capPhysicalCoordinates s hi q P (hD.subset hd))
      (((H.restriction (hD.subset hd) hD hd).ancilla P).mapState ψ) := by
  apply QState.ext
  ext p u
  rfl
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.capPhysicalReadout do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
