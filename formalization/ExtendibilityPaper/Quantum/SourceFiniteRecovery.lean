import ExtendibilityPaper.Quantum.SourceReadoutRecovery
import ExtendibilityPaper.Quantum.DoubledFiniteSourceRecovery

/-! # Finite-reference recovery from copies in an arbitrary compact host

Only the GBC and GCD copies need physical identification. No globally
physical-preserving bijection to a native doubled source is assumed.
The shared region is exactly the original window minus the configuration
support, including when the supplied density lives in a larger window.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Matrix
namespace ExtendibilityPaper.SourceFiniteRecovery
open FiniteSystem FiniteLocalAxioms ImmersedConstraints
open DoubledFiniteSourceRecovery SourceOccurrenceReadout
universe u v w
variable {F : Type u} [MetricSpace F] [ProperSpace F]
variable (Q : AmbientSpinSystem.{u,v} F)
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] (s : Source Q P)
variable (p : Configuration Q.Site) (W : Finset Q.Site)

/-- Only geometric copy data are supplied. The physical regions are fixed by
the original configuration, with G exactly the unused original sites. -/
structure CopyGeometry where
  leftDomain : Set F
  rightDomain : Set F
  leftMap : leftDomain → P
  rightMap : rightDomain → P
  leftPhysical : ∀ x, s.map (leftMap x) = x.val
  rightPhysical : ∀ x, s.map (rightMap x) = x.val
  left : ∀ i ∈ (W \ p.support) ∪ (p.B ∪ p.C), Q.position i ∈ leftDomain
  right : ∀ i ∈ (W \ p.support) ∪ (p.C ∪ p.D), Q.position i ∈ rightDomain
  shared : copySites Q s leftMap (W \ p.support) =
    copySites Q s rightMap (W \ p.support)
  disjoint_C : Disjoint (copySites Q s leftMap p.C)
    (copySites Q s rightMap p.C)

namespace CopyGeometry
variable (g : CopyGeometry Q s p W)

def regions : SourceReadoutRecovery.Regions Q s where
  leftDomain := g.leftDomain
  rightDomain := g.rightDomain
  leftMap := g.leftMap
  rightMap := g.rightMap
  leftPhysical := g.leftPhysical
  rightPhysical := g.rightPhysical
  G := W \ p.support
  B := p.B
  C := p.C
  D := p.D
  disjoint_G_BC := exterior_disjoint p.output_subset
  disjoint_G_CD := exterior_disjoint p.cd_subset
  disjoint_BC := p.disjoint_BC
  disjoint_CD := p.disjoint_CD
  left := g.left
  right := g.right
  shared := g.shared
  disjoint_copies := SourceReadoutRecovery.disjoint_copies_of_disjoint_C
    Q s g.leftMap g.rightMap p.B p.C p.D
    p.disjoint_BC p.disjoint_BD p.disjoint_CD g.disjoint_C

/-- The ungrouped literal GBC readout used in the final hypothesis. -/
def leftReadout : QChannel (s).FullBasis (Basis Q.siteBasis ((W \ p.support) ∪ (p.B ∪ p.C))) :=
  copyReadout Q s g.leftMap g.leftPhysical _ g.left

/-- The ungrouped literal GCD readout on the other C occurrence. -/
def rightReadout : QChannel (s).FullBasis (Basis Q.siteBasis ((W \ p.support) ∪ (p.C ∪ p.D))) :=
  copyReadout Q s g.rightMap g.rightPhysical _ g.right

variable (A : Type*) [Fintype A] [DecidableEq A]

omit [ProperSpace F] in
/-- The copy readout is put into the exact same GBC coordinates as the
original physical source, by the proven literal occurrence construction. -/
theorem leftJointReadout_eq (ρ : QState (A × (s).FullBasis)) :
    ((g.regions Q s p W).leftJointPhysicalReadout
      Q s).mapState ρ =
    (QChannel.reindex (originalLeftCoordinates (H:=Q.siteBasis) A p W)).mapState
      (((g.leftReadout Q s p W).ancilla A).mapState ρ) := by
  apply QState.ext
  ext ⟨⟨a,x⟩,b,c⟩ ⟨⟨a',x'⟩,b',c'⟩
  rfl

omit [ProperSpace F] in
theorem rightJointReadout_eq (ρ : QState (A × (s).FullBasis)) :
    ((g.regions Q s p W).rightJointPhysicalReadout
      Q s).mapState ρ =
    (QChannel.reindex (originalRightCoordinates (H:=Q.siteBasis) A p W)).mapState
      (((g.rightReadout Q s p W).ancilla A).mapState ρ) := by
  apply QState.ext
  ext ⟨⟨a,x⟩,c,d⟩ ⟨⟨a',x'⟩,c',d'⟩
  rfl

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- Literal physical GBC/GCD readout equalities for one positive host-source
state imply extendibility of the unchanged original configuration reference. -/
theorem extendible_of_readouts (hs : p.support ⊆ W)
    (σ : QState (Basis Q.siteBasis W))
    (ρphys : QState (A × Basis Q.siteBasis W))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = σ.val)
    (ρhost : QState (A × (s).FullBasis))
    (hleft : ((g.leftReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    p.Extendible Q.siteBasis (p.reference Q.siteBasis hs σ) := by
  let q := g.regions Q s p W
  apply (p.extendible_iff_doubled_on_finite_purification Q.siteBasis A hs σ ρphys hpure hm).mpr
  refine ⟨q.extract Q s ρhost, ?_, ?_⟩
  · have he := congrArg (QChannel.reindex
      (originalLeftCoordinates (H:=Q.siteBasis) A p W)).mapState hleft
    have hp := pureReference_left (H:=Q.siteBasis) (V:=W) A p hs ρphys
    have he2 := he.trans hp.symm
    have he3 := (g.leftJointReadout_eq Q s p W A ρhost).trans he2
    exact (q.extract_left Q s ρhost).trans he3
  · have he := congrArg (QChannel.reindex
      (originalRightCoordinates (H:=Q.siteBasis) A p W)).mapState hright
    have hp := pureReference_right (H:=Q.siteBasis) (V:=W) A p hs ρphys
    have he2 := he.trans hp.symm
    have he3 := (g.rightJointReadout_eq Q s p W A ρhost).trans he2
    exact (q.extract_right Q s ρhost).trans he3

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- The conclusion supplies an actual finite-site BE→BC CPTP map for the
original BCDE reference, with no change to its support or density matrix. -/
theorem exists_recovery_of_readouts (hs : p.support ⊆ W)
    (σ : QState (Basis Q.siteBasis W))
    (ρphys : QState (A × Basis Q.siteBasis W))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = σ.val)
    (ρhost : QState (A × (s).FullBasis))
    (hleft : ((g.leftReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    ∃ Φ : QChannel (Basis Q.siteBasis p.input) (Basis Q.siteBasis p.output),
      RecoveryFor (p.reference Q.siteBasis hs σ) (p.inputReadout Q.siteBasis)
        (p.outputReadout Q.siteBasis) Φ :=
  g.extendible_of_readouts Q s p W A hs σ ρphys hpure hm ρhost hleft hright

variable (U₀ : Finset Q.Site)

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- A positive host state comparing the original-window purifier gives recovery of
the unchanged larger-window reference. The shared region remains W minus
support, regardless of the size of U₀. -/
theorem extendible_of_window_readouts (hs : p.support ⊆ W) (hWU : W ⊆ U₀)
    (σU : QState (Basis Q.siteBasis U₀))
    (ρphys : QState (A × Basis Q.siteBasis W))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = (restrictState hWU σU).val)
    (ρhost : QState (A × s.FullBasis))
    (hleft : ((g.leftReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) (s:=W) (t:=(W \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) (s:=W) (t:=(W \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    p.Extendible Q.siteBasis (p.reference Q.siteBasis (hs.trans hWU) σU) := by
  have h : p.Extendible Q.siteBasis
      (p.reference Q.siteBasis hs (restrictState (H:=Q.siteBasis) hWU σU)) :=
    CopyGeometry.extendible_of_readouts Q s p W g A hs
      (restrictState (H:=Q.siteBasis) (s:=U₀) (t:=W) hWU σU)
      ρphys hpure hm ρhost hleft hright
  rw [p.reference_restrict Q.siteBasis hWU hs σU] at h
  exact h

omit [ProperSpace F] in
/-- The recovered channel acts on the configuration's actual BE/BC finite
systems and recovers precisely the reference of the supplied larger density. -/
theorem exists_recovery_of_window_readouts (hs : p.support ⊆ W) (hWU : W ⊆ U₀)
    (σU : QState (Basis Q.siteBasis U₀))
    (ρphys : QState (A × Basis Q.siteBasis W))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = (restrictState hWU σU).val)
    (ρhost : QState (A × s.FullBasis))
    (hleft : ((g.leftReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) (s:=W) (t:=(W \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q s p W).ancilla A).mapState ρhost =
      ((restriction (H:=Q.siteBasis) (s:=W) (t:=(W \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    ∃ Φ : QChannel (Basis Q.siteBasis p.input) (Basis Q.siteBasis p.output),
      RecoveryFor (p.reference Q.siteBasis (hs.trans hWU) σU)
        (p.inputReadout Q.siteBasis) (p.outputReadout Q.siteBasis) Φ :=
  extendible_of_window_readouts Q s p W g A U₀ hs hWU
    σU ρphys hpure hm ρhost hleft hright

end CopyGeometry
end ExtendibilityPaper.SourceFiniteRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.regions,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.leftJointReadout_eq,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.rightJointReadout_eq,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.extendible_of_readouts,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.exists_recovery_of_readouts,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.extendible_of_window_readouts,
      ``ExtendibilityPaper.SourceFiniteRecovery.CopyGeometry.exists_recovery_of_window_readouts] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
