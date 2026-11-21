import ExtendibilityPaper.SectionNine.Reverse
import ExtendibilityPaper.Quantum.MergingFromBridge

/-! # The two merging equations

A single channel must preserve the AB marginal together with the purifying
system, and must reproduce the BC marginal of the reference. Only the first
readout carries the spectator. Ball and fixed-boundary annulus uniqueness
identify the two readouts of the glued state after the final partial trace.
-/

noncomputable section
open Matrix
namespace ExtendibilityPaper.SectionNine
open MarkovTensor LocalPurifiabilityEntropy
variable {A B C D E X Z K : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
variable [Fintype Z] [DecidableEq Z] [Fintype K] [DecidableEq K]

/-- Conditions `eq:merging` on the actual physical reference for one fixed
channel. The correlated AB readout uses the canonical purification test. -/
def Merges (σ : QState (B × C × D × E)) (T : QChannel (B × E) (B × C)) : Prop :=
  RecoveryFor σ readBE ((QChannel.traceRight B C).comp readBC)
    ((QChannel.traceRight B C).comp T) ∧ T.mapState (readBE.mapState σ) = readBC.mapState σ

theorem merges_iff_on_purification (σ : QState (B × C × D × E))
    (ψ : QState (A × B × C × D × E)) (hp : IsPure ψ) (hm : partialTraceLeft ψ.val = σ.val)
    (T : QChannel (B × E) (B × C)) :
    Merges σ T ↔
      ((QChannel.traceRight B C).ancilla A).mapState
        ((T.ancilla A).mapState ((readBE.ancilla A).mapState ψ)) =
      ((QChannel.traceRight B C).ancilla A).mapState ((readBC.ancilla A).mapState ψ) ∧
      T.mapState (readBE.mapState σ) = readBC.mapState σ := by
  unfold Merges
  rw [PureReferenceRecovery.recoveryFor_iff_on_pure_extension _ _ _ _ ψ hp hm]
  simp only [QChannel.mapState_ancilla_comp]

/-- Local extendibility supplies both merging conditions with the same channel. -/
theorem exists_merging_of_extendible (σ : QState (B × C × D × E)) (hσ : LocallyExtendible σ) :
    ∃ T : QChannel (B × E) (B × C), Merges σ T := by
  obtain ⟨T,hT⟩ := hσ
  have he := (recoveryFor_iff_on_purification σ readBE readBC T).mp hT
  refine ⟨T, (recoveryFor_iff_on_purification _ _ _ _).mpr ?_, ?_⟩
  · simp only [QChannel.mapState_ancilla_comp, he]
  · have h := congrArg (fun w => partialTraceLeft w.val) he
    apply QState.ext
    change partialTraceLeft ((T.ancilla _).toLinearMap
      ((readBE.ancilla _).toLinearMap (canonicalPurification σ))) =
      partialTraceLeft ((readBC.ancilla _).toLinearMap (canonicalPurification σ)) at h
    rw [FiniteSystem.ancilla_traceLeft,FiniteSystem.ancilla_traceLeft,
      FiniteSystem.ancilla_traceLeft,canonicalPurification_marginal] at h
    exact h

/-- The quantum last step of `thm:merging_standard`. The channel J first
removes the holes and attaches the bridge, giving the intermediate region K.
The ball X and relative annulus AZ have singleton admissible fibers. The
readout equations identify the relevant subregions of those larger regions. -/
theorem merges_of_glued_singletons (σ : QState (B × C × D × E))
    (ψ : QState (A × B × C × D × E)) (hp : IsPure ψ) (hm : partialTraceLeft ψ.val = σ.val)
    (J : QChannel (B × E) K) (erase : QChannel K (B × C))
    (ball : QChannel K X) (bc : QChannel X (B × C))
    (annulus : QChannel K Z) (b : QChannel Z B)
    (hbc : erase = bc.comp ball) (hb : (QChannel.traceRight B C).comp erase = b.comp annulus)
    (Xref : QState X) (AZref : QState (A × Z))
    (SB : Set (QState X)) (SZ : Set (QState (A × Z)))
    (hX : SB.Subsingleton) (hZ : SZ.Subsingleton)
    (hXg : ball.mapState (J.mapState (readBE.mapState σ)) ∈ SB) (hXr : Xref ∈ SB)
    (hZg : (annulus.ancilla A).mapState
      ((J.ancilla A).mapState ((readBE.ancilla A).mapState ψ)) ∈ SZ) (hZr : AZref ∈ SZ)
    (hmX : bc.mapState Xref = readBC.mapState σ)
    (hmZ : (b.ancilla A).mapState AZref =
      ((QChannel.traceRight B C).ancilla A).mapState ((readBC.ancilla A).mapState ψ)) :
    Merges σ (erase.comp J) := by
  apply (merges_iff_on_purification σ ψ hp hm _).mpr
  constructor
  · rw [QChannel.mapState_ancilla_comp, ← QChannel.mapState_ancilla_comp, hb,
      QChannel.mapState_ancilla_comp, hZ hZg hZr, hmZ]
  · rw [QChannel.mapState_comp,hbc,QChannel.mapState_comp,hX hXg hXr,hmX]

end ExtendibilityPaper.SectionNine
