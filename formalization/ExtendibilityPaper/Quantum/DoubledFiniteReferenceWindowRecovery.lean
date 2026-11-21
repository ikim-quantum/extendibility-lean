import ExtendibilityPaper.Quantum.DoubledFiniteSourceRecovery

/-!
# Recovery from an original window inside a larger reference window

The doubled geometry retains G = W₀ \ support. The larger finite reference
supplies only the marginal purified on W₀. Nested physical restriction
identifies the recovered density with exactly its original configuration
reference in the larger window.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Matrix

namespace ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery
open FiniteSystem FiniteLocalAxioms

section FiniteRestriction
variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (p : Configuration Ω) {W₀ U₀ : Finset Ω}

/-- The configuration reference is unchanged when the original window is
first extracted from the larger finite data window. -/
theorem reference_restriction (hs : p.support ⊆ W₀) (hW₀U : W₀ ⊆ U₀)
    (σU : QState (Basis H U₀)) :
    p.reference H hs (restrictState hW₀U σU) =
      p.reference H (hs.trans hW₀U) σU :=
  p.reference_restrict H hW₀U hs σU

end FiniteRestriction

open DoubledOccurrenceReadout DoubledFiniteSourceRecovery.Actual
universe u v
variable {F : Type u} [MetricSpace F] [ProperSpace F]
variable (Q : AmbientSpinSystem.{u,v} F) {U V S : Set F}
variable [CompactSpace U] [CompactSpace V]
variable (hS : IsClosed S) (hne : S.Nonempty) (hSU : S ⊆ U) (hSV : S ⊆ V)
variable (hrel : IsOpen ((Subtype.val : ↥(U ∩ V) → F) ⁻¹' S))
local instance doubledCompact : CompactSpace (Geometry.DoubledCompactSource.Source U V S) :=
  Geometry.DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
local notation "doubleSource" => source Q hS hne hSU hSV hrel
variable (p : Configuration Q.Site) (W₀ U₀ : Finset Q.Site)
variable (g : CopyGeometry Q hS hne hSU hSV hrel p W₀)
variable (A : Type*) [Fintype A] [DecidableEq A]

omit [ProperSpace F] in
set_option maxHeartbeats 800000 in
/-- A doubled state comparing the original-window purifier gives recovery of
the unchanged larger-window reference. The shared region remains W₀ minus
support, regardless of the size of U₀. -/
theorem extendible_of_readouts (hs : p.support ⊆ W₀) (hW₀U : W₀ ⊆ U₀)
    (σU : QState (Basis Q.siteBasis U₀))
    (ρphys : QState (A × Basis Q.siteBasis W₀))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = (restrictState hW₀U σU).val)
    (ρdouble : QState (A × (doubleSource).FullBasis))
    (hleft : ((g.leftReadout Q hS hne hSU hSV hrel p W₀).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) (s:=W₀) (t:=(W₀ \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q hS hne hSU hSV hrel p W₀).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) (s:=W₀) (t:=(W₀ \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    p.Extendible Q.siteBasis (p.reference Q.siteBasis (hs.trans hW₀U) σU) := by
  have h : p.Extendible Q.siteBasis
      (p.reference Q.siteBasis hs (restrictState (H:=Q.siteBasis) hW₀U σU)) :=
    CopyGeometry.extendible_of_readouts Q hS hne hSU hSV hrel p W₀ g A hs
      (restrictState (H:=Q.siteBasis) (s:=U₀) (t:=W₀) hW₀U σU)
      ρphys hpure hm ρdouble hleft hright
  rw [reference_restriction Q.siteBasis p hs hW₀U σU] at h
  exact h

omit [ProperSpace F] in
/-- The recovered channel acts on the configuration's actual BE/BC finite
systems and recovers precisely the reference of the supplied larger density. -/
theorem exists_recovery_of_readouts (hs : p.support ⊆ W₀) (hW₀U : W₀ ⊆ U₀)
    (σU : QState (Basis Q.siteBasis U₀))
    (ρphys : QState (A × Basis Q.siteBasis W₀))
    (hpure : LocalPurifiabilityEntropy.IsPure ρphys)
    (hm : partialTraceLeft ρphys.val = (restrictState hW₀U σU).val)
    (ρdouble : QState (A × (doubleSource).FullBasis))
    (hleft : ((g.leftReadout Q hS hne hSU hSV hrel p W₀).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) (s:=W₀) (t:=(W₀ \ p.support) ∪ (p.B ∪ p.C))
        (Finset.union_subset Finset.sdiff_subset (p.output_subset.trans hs))).ancilla A).mapState ρphys)
    (hright : ((g.rightReadout Q hS hne hSU hSV hrel p W₀).ancilla A).mapState ρdouble =
      ((restriction (H:=Q.siteBasis) (s:=W₀) (t:=(W₀ \ p.support) ∪ (p.C ∪ p.D))
        (Finset.union_subset Finset.sdiff_subset (p.cd_subset.trans hs))).ancilla A).mapState ρphys) :
    ∃ Φ : QChannel (Basis Q.siteBasis p.input) (Basis Q.siteBasis p.output),
      RecoveryFor (p.reference Q.siteBasis (hs.trans hW₀U) σU)
        (p.inputReadout Q.siteBasis) (p.outputReadout Q.siteBasis) Φ :=
  extendible_of_readouts Q hS hne hSU hSV hrel p W₀ U₀ g A hs hW₀U
    σU ρphys hpure hm ρdouble hleft hright

end ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery.reference_restriction,
      ``ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery.extendible_of_readouts,
      ``ExtendibilityPaper.DoubledFiniteReferenceWindowRecovery.exists_recovery_of_readouts] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
