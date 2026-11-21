import ExtendibilityPaper.SectionNine.ReversePhysicalCollarReference

/-! The fixed-cap equality survives moving the physical exterior into
the purifier on both sides, including its joint correlations. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Set FiniteSystem Matrix ImmersedConstraints MarkovTensor
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source H X) (P : Type*) [Fintype P] [DecidableEq P]
  {O C T V : Set X}
def disjointSites {L R : Set X} (sep : Disjoint L R) : Disjoint (s.regionSites L) (s.regionSites R) :=
  Finset.disjoint_left.mpr fun i h k => Set.disjoint_left.mp sep
    ((s.mem_regionSites _ i).mp h) ((s.mem_regionSites _ i).mp k)

theorem extract_outer_union (ho : O⊆T) (hc : C⊆T) (sep : Disjoint O C)
    (γ : QState (P×s.RegionBasis T)) :
    withOuterSites s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hc)
      (disjointSites s sep) γ =
      relabel ((Equiv.prodCongr (Equiv.refl P) (regionSplit s (rfl : O∪C=O∪C) sep)).trans (Equiv.prodAssoc _ _ _).symm)
        (((s.restriction (union_subset ho hc)).ancilla P).mapState γ) := by
  let eq := s.regionSites_union O C
  let cast := basisCast (H:=s.localBasis) eq
  have he : relabel ((Equiv.refl P).prodCongr cast) (((s.restriction (union_subset ho hc)).ancilla P).mapState γ) =
      ((restriction (H:=s.localBasis) (Finset.union_subset (s.regionSites_mono ho) (s.regionSites_mono hc))).ancilla P).mapState γ := by
    apply QState.ext
    ext ⟨p,l⟩ ⟨p',r⟩
    exact congrFun (congrFun (DoubledReadoutRecovery.basisCast_restriction (H:=s.localBasis) eq
      (s.regionSites_mono (union_subset ho hc)) (Finset.union_subset (s.regionSites_mono ho) (s.regionSites_mono hc))
      (bipartiteBlock γ.val p p')) l) r
  exact congrArg (relabel (unionSplitAncilla P (disjointSites s sep))) he.symm

variable {D Q : Set E} (hD : Bornology.IsBounded D) (hQ : Bornology.IsBounded Q) (hQD : Q⊆D)
  (hi : InjOn s.map (O∪C)) (hd : s.map '' (O∪C)⊆D) (hCQ : s.map '' C⊆Q)
local notation "hbO" => (hD.subset ((image_mono (subset_union_left : O⊆O∪C)).trans hd))

/-- An actual ordinary protected cap density on O ∪ C gives the required
fixed-collar density for the positive witness with O as part of its spectator. -/
theorem promoted_cap_protection (exterior : H.regionSites D hD \ H.regionSites Q hQ = H.regionSites (s.map '' O) hbO)
    (ho : O⊆T) (hV : V⊆T) (hc : C⊆V) (sep : Disjoint O V)
    (γ : QState (P×s.RegionBasis T)) (ψ : QState (P×H.RegionBasis D hD))
    (hprot : ((s.restriction (union_subset ho (hc.trans hV))).ancilla P).mapState γ =
      ((FiniteEmbeddedWitness.toSource s hi hD hd).ancilla P).mapState ψ) :
    let eq := (basisCast (H:=H.siteBasis) exterior).trans
      (FiniteEmbeddedWitness.basisEquiv s (hi.mono (subset_union_left : O⊆O∪C)) hbO).symm
    let γ' := withOuterSites s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hV)
      (disjointSites s sep) γ
    let ψ' := relabel (collarPurificationCoordinates H.siteBasis P (H.regionSites_mono hQ hD hQD) eq) ψ
    ((s.restriction hc).ancilla (P×s.RegionBasis O)).mapState γ' =
      ((FiniteEmbeddedWitness.toSource s (hi.mono (subset_union_right : C⊆O∪C)) hQ hCQ).ancilla (P×s.RegionBasis O)).mapState ψ' := by
  have h₁ := withOuterSites_restrict s.localBasis P (s.regionSites_mono ho) (s.regionSites_mono hV)
    (disjointSites s sep) (s.regionSites_mono hc) γ
  apply h₁.trans
  rw [extract_outer_union s P ho (hc.trans hV) (sep.mono_right hc),hprot]
  exact pair_readout_on_inner_window s (sep.mono_right hc) hi hD hd P hQ hQD hCQ exterior ψ
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.promoted_cap_protection do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
