import ExtendibilityPaper.Quantum.DoubledReadoutRecovery
import ExtendibilityPaper.Quantum.FiniteConfigurationPureReference

/-!
# Recovery for the unchanged finite configuration reference

A positive state on an actual doubled source is compared through literal
physical restrictions with an original finite pure state. All unused original
sites form G; the conclusion concerns exactly the original BCDE reference.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Matrix ExtendibilityPaper.FiniteSystem
open scoped BigOperators

namespace ExtendibilityPaper.DoubledFiniteSourceRecovery
open FiniteLocalAxioms DoubledReadoutRecovery

section Regroup
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {V P L : Finset Ω}
variable (A : Type*) [Fintype A] [DecidableEq A]

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [Fintype A] [DecidableEq A] in
theorem exterior_disjoint (hLP : L ⊆ P) : Disjoint (V \ P) L := by
  apply Finset.disjoint_left.mpr
  intro i hi hiL
  exact (Finset.mem_sdiff.mp hi).2 (hLP hiL)

/-- Retaining G together with a subregion L is the actual original finite
partial trace, even while G is grouped with the external system. -/
theorem regroup_joint_restriction (hPV : P ⊆ V) (hLP : L ⊆ P)
    (X : Operator (A × Basis H V)) :
    (QChannel.reindex (unionSplitAncilla A (exterior_disjoint (V:=V) hLP))).toLinearMap
      (((restriction (Finset.union_subset Finset.sdiff_subset (hLP.trans hPV))).ancilla A).toLinearMap X) =
    ((restriction hLP).ancilla (A × Basis H (V \ P))).toLinearMap
      ((QChannel.reindex (regroup (H:=H) A hPV)).toLinearMap X) := by
  have hv : V = (V \ P) ∪ P := (Finset.sdiff_union_of_subset hPV).symm
  let e : Basis H V ≃ Basis H ((V \ P) ∪ P) := basisCast hv
  let ea := Equiv.prodCongr (Equiv.refl A) e
  have hcoord : ea.trans (unionSplitAncilla A (exterior_disjoint (V:=V) (Finset.Subset.refl P))) =
      regroup (H:=H) A hPV := by
    apply Equiv.ext
    intro ψ
    rfl
  have hc : ((restriction (Finset.union_subset_union (Finset.Subset.refl (V \ P)) hLP)).ancilla A).toLinearMap
      ((QChannel.reindex ea).toLinearMap X) =
      ((restriction (Finset.union_subset Finset.sdiff_subset (hLP.trans hPV))).ancilla A).toLinearMap X := by
    ext ⟨a,x⟩ ⟨b,y⟩
    exact congrFun (congrFun (restriction_basisCast hv
      (Finset.union_subset Finset.sdiff_subset (hLP.trans hPV))
      (Finset.union_subset_union (Finset.Subset.refl _) hLP) (bipartiteBlock X a b)) x) y
  have hh := restriction_union_subregion_ancilla A
    (exterior_disjoint (V:=V) (Finset.Subset.refl P)) hLP
    ((QChannel.reindex ea).toLinearMap X)
  have he := congrArg (fun e => (QChannel.reindex e).toLinearMap X) hcoord
  exact (congrArg (QChannel.reindex (unionSplitAncilla A (exterior_disjoint (V:=V) hLP))).toLinearMap hc).symm.trans
    (hh.trans (congrArg ((restriction hLP).ancilla (A × Basis H (V \ P))).toLinearMap he))

variable (p : Configuration Ω)

/-- The whole original GBC readout in the coordinate order required by recovery. -/
def originalLeftCoordinates (W : Finset Ω) :
    A × Basis H ((W \ p.support) ∪ (p.B ∪ p.C)) ≃
      (A × Basis H (W \ p.support)) × (Basis H p.B × Basis H p.C) :=
  (unionSplitAncilla A (exterior_disjoint p.output_subset)).trans
    (Equiv.prodCongr (Equiv.refl _) (p.outputCoordinates H))

/-- The corresponding GCD readout retains the same full joint spectator. -/
def originalRightCoordinates (W : Finset Ω) :
    A × Basis H ((W \ p.support) ∪ (p.C ∪ p.D)) ≃
      (A × Basis H (W \ p.support)) × (Basis H p.C × Basis H p.D) :=
  (unionSplitAncilla A (exterior_disjoint p.cd_subset)).trans
    (Equiv.prodCongr (Equiv.refl _) (p.cdCoordinates H))

/-- The ABC readout of the regrouped pure reference is the literal GBC
restriction of the original finite source, in explicit product coordinates. -/
theorem pureReference_left (h : p.support ⊆ V) (ρ : QState (A × Basis H V)) :
    (readBC.ancilla (A × Basis H (V \ p.support))).mapState (p.pureReference H A h ρ) =
    (QChannel.reindex (originalLeftCoordinates (H:=H) A p V)).mapState
      (((restriction (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans h))).ancilla A).mapState ρ) := by
  rw [Configuration.pureReference_eq_reindex]
  apply QState.ext
  have hread := p.outputReadout_coordinates_ancilla H (A × Basis H (V \ p.support))
    ((QChannel.reindex (regroup (H:=H) A h)).toLinearMap ρ.val)
  have hsplit := regroup_joint_restriction (H:=H) A h p.output_subset ρ.val
  exact hread.trans (congrArg ((QChannel.reindex (p.outputCoordinates H)).ancilla
    (A × Basis H (V \ p.support))).toLinearMap hsplit).symm

/-- The ACD readout is exactly the original physical GCD restriction. -/
theorem pureReference_right (h : p.support ⊆ V) (ρ : QState (A × Basis H V)) :
    ImmersedStateRecovery.originalACD.mapState (p.pureReference H A h ρ) =
    (QChannel.reindex (originalRightCoordinates (H:=H) A p V)).mapState
      (((restriction (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans h))).ancilla A).mapState ρ) := by
  rw [Configuration.pureReference_eq_reindex]
  apply QState.ext
  have hread := p.originalACD_coordinates H (A × Basis H (V \ p.support))
    ((QChannel.reindex (regroup (H:=H) A h)).toLinearMap ρ.val)
  have hsplit := regroup_joint_restriction (H:=H) A h p.cd_subset ρ.val
  exact hread.trans (congrArg ((QChannel.reindex (p.cdCoordinates H)).ancilla
    (A × Basis H (V \ p.support))).toLinearMap hsplit).symm

end Regroup

namespace Actual
open DoubledOccurrenceReadout

universe u v
variable {F : Type u} [MetricSpace F] [ProperSpace F]
variable (Q : AmbientSpinSystem.{u,v} F) {U V S : Set F}
variable [CompactSpace U] [CompactSpace V]
variable (hS : IsClosed S) (hne : S.Nonempty) (hSU : S ⊆ U) (hSV : S ⊆ V)
variable (hrel : IsOpen ((Subtype.val : ↥(U ∩ V) → F) ⁻¹' S))
local instance doubledCompact : CompactSpace (Geometry.DoubledCompactSource.Source U V S) :=
  Geometry.DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
local notation "s" => source Q hS hne hSU hSV hrel
variable (p : Configuration Q.Site) (W : Finset Q.Site)

/-- Only geometric copy data are supplied. The physical regions are fixed by
the original configuration, with G exactly the unused original sites. -/
structure CopyGeometry where
  leftDomain : Set F
  rightDomain : Set F
  leftMap : leftDomain → Geometry.DoubledCompactSource.Source U V S
  rightMap : rightDomain → Geometry.DoubledCompactSource.Source U V S
  leftPhysical : ∀ x, Geometry.DoubledCompactSource.physical U V S (leftMap x) = x.val
  rightPhysical : ∀ x, Geometry.DoubledCompactSource.physical U V S (rightMap x) = x.val
  left : ∀ i ∈ (W \ p.support) ∪ (p.B ∪ p.C), Q.position i ∈ leftDomain
  right : ∀ i ∈ (W \ p.support) ∪ (p.C ∪ p.D), Q.position i ∈ rightDomain
  shared : copySites Q hS hne hSU hSV hrel leftMap (W \ p.support) =
    copySites Q hS hne hSU hSV hrel rightMap (W \ p.support)
  disjoint_C : Disjoint (copySites Q hS hne hSU hSV hrel leftMap p.C)
    (copySites Q hS hne hSU hSV hrel rightMap p.C)

omit [ProperSpace F] [CompactSpace U] [CompactSpace V] in
theorem CD_subset_support : p.C ∪ p.D ⊆ p.support := by
  apply Finset.union_subset
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)

namespace CopyGeometry
variable (g : CopyGeometry Q hS hne hSU hSV hrel p W)

def regions : DoubledReadoutRecovery.Actual.Regions Q hS hne hSU hSV hrel where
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
  disjoint_G_CD := exterior_disjoint (CD_subset_support Q p)
  disjoint_BC := p.disjoint_BC
  disjoint_CD := p.disjoint_CD
  left := g.left
  right := g.right
  shared := g.shared
  disjoint_copies := DoubledReadoutRecovery.Actual.disjoint_copies_of_disjoint_C
    Q hS hne hSU hSV hrel g.leftMap g.rightMap p.B p.C p.D
    p.disjoint_BC p.disjoint_BD p.disjoint_CD g.disjoint_C

/-- The ungrouped literal GBC readout used in the final hypothesis. -/
def leftReadout : QChannel (s).FullBasis (Basis Q.siteBasis ((W \ p.support) ∪ (p.B ∪ p.C))) :=
  copyReadout Q hS hne hSU hSV hrel g.leftMap g.leftPhysical _ g.left

/-- The ungrouped literal GCD readout on the other C occurrence. -/
def rightReadout : QChannel (s).FullBasis (Basis Q.siteBasis ((W \ p.support) ∪ (p.C ∪ p.D))) :=
  copyReadout Q hS hne hSU hSV hrel g.rightMap g.rightPhysical _ g.right

variable (A : Type*) [Fintype A] [DecidableEq A]

omit [ProperSpace F] in
/-- The copy readout is put into the exact same GBC coordinates as the
original physical source, by the proven literal occurrence construction. -/
theorem leftJointReadout_eq (ρ : QState (A × (s).FullBasis)) :
    ((g.regions Q hS hne hSU hSV hrel p W).leftJointPhysicalReadout
      Q hS hne hSU hSV hrel).mapState ρ =
    (QChannel.reindex (originalLeftCoordinates (H:=Q.siteBasis) A p W)).mapState
      (((g.leftReadout Q hS hne hSU hSV hrel p W).ancilla A).mapState ρ) := by
  apply QState.ext
  ext ⟨⟨a,x⟩,b,c⟩ ⟨⟨a',x'⟩,b',c'⟩
  rfl

omit [ProperSpace F] in
theorem rightJointReadout_eq (ρ : QState (A × (s).FullBasis)) :
    ((g.regions Q hS hne hSU hSV hrel p W).rightJointPhysicalReadout
      Q hS hne hSU hSV hrel).mapState ρ =
    (QChannel.reindex (originalRightCoordinates (H:=Q.siteBasis) A p W)).mapState
      (((g.rightReadout Q hS hne hSU hSV hrel p W).ancilla A).mapState ρ) := by
  apply QState.ext
  ext ⟨⟨a,x⟩,c,d⟩ ⟨⟨a',x'⟩,c',d'⟩
  rfl

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- Literal physical GBC/GCD readout equalities for one positive doubled-source
state imply extendibility of the unchanged original configuration reference. -/
theorem extendible_of_readouts (hs : p.support ⊆ W)
    (σ : QState (Basis Q.siteBasis W))
    (ρphys : QState (A × Basis Q.siteBasis W))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = σ.val)
    (ρdouble : QState (A × (s).FullBasis))
    (hleft : ((g.leftReadout Q hS hne hSU hSV hrel p W).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q hS hne hSU hSV hrel p W).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    p.Extendible Q.siteBasis (p.reference Q.siteBasis hs σ) := by
  let q := g.regions Q hS hne hSU hSV hrel p W
  apply (p.extendible_iff_doubled_on_finite_purification Q.siteBasis A hs σ ρphys hpure hm).mpr
  refine ⟨q.extract Q hS hne hSU hSV hrel ρdouble, ?_, ?_⟩
  · have he := congrArg (QChannel.reindex
      (originalLeftCoordinates (H:=Q.siteBasis) A p W)).mapState hleft
    have hp := pureReference_left (H:=Q.siteBasis) (V:=W) A p hs ρphys
    have he2 := he.trans hp.symm
    have he3 := (g.leftJointReadout_eq Q hS hne hSU hSV hrel p W A ρdouble).trans he2
    exact (q.extract_left Q hS hne hSU hSV hrel ρdouble).trans he3
  · have he := congrArg (QChannel.reindex
      (originalRightCoordinates (H:=Q.siteBasis) A p W)).mapState hright
    have hp := pureReference_right (H:=Q.siteBasis) (V:=W) A p hs ρphys
    have he2 := he.trans hp.symm
    have he3 := (g.rightJointReadout_eq Q hS hne hSU hSV hrel p W A ρdouble).trans he2
    exact (q.extract_right Q hS hne hSU hSV hrel ρdouble).trans he3

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- The conclusion supplies an actual finite-site BE→BC CPTP map for the
original BCDE reference, with no change to its support or density matrix. -/
theorem exists_recovery_of_readouts (hs : p.support ⊆ W)
    (σ : QState (Basis Q.siteBasis W))
    (ρphys : QState (A × Basis Q.siteBasis W))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = σ.val)
    (ρdouble : QState (A × (s).FullBasis))
    (hleft : ((g.leftReadout Q hS hne hSU hSV hrel p W).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q hS hne hSU hSV hrel p W).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) («s» := W) (t:=(W \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    ∃ Φ : QChannel (Basis Q.siteBasis p.input) (Basis Q.siteBasis p.output),
      RecoveryFor (p.reference Q.siteBasis hs σ) (p.inputReadout Q.siteBasis)
        (p.outputReadout Q.siteBasis) Φ :=
  g.extendible_of_readouts Q hS hne hSU hSV hrel p W A hs σ ρphys hpure hm ρdouble hleft hright

end CopyGeometry
end Actual
end ExtendibilityPaper.DoubledFiniteSourceRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.DoubledFiniteSourceRecovery.regroup_joint_restriction,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.originalLeftCoordinates,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.originalRightCoordinates,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.pureReference_left,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.pureReference_right,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.regions,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.leftReadout,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.rightReadout,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.leftJointReadout_eq,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.rightJointReadout_eq,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.extendible_of_readouts,
      ``ExtendibilityPaper.DoubledFiniteSourceRecovery.Actual.CopyGeometry.exists_recovery_of_readouts] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
