import ExtendibilityPaper.Quantum.SupportRecovery
import ExtendibilityPaper.Quantum.Marginals

/-!
# The manuscript's BE → BC recovery

Definition `def:loc_extend` and Proposition `prop:extendible-match`, with
actual partial traces on B, C, D, E and an arbitrary correlated spectator A.
No full-rank or commutativity assumption is imposed.
-/

noncomputable section

namespace ExtendibilityPaper

variable {A B C D E : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype E] [DecidableEq E]

/-- The BE marginal of a state on BCDE: discard C and D. -/
def readBE : QChannel (B × (C × (D × E))) (B × E) :=
  ((QChannel.traceLeft D E).comp (QChannel.traceLeft C (D × E))).ancilla B

/-- The BC marginal of a state on BCDE: discard D and E. -/
def readBC : QChannel (B × (C × (D × E))) (B × C) :=
  (QChannel.traceRight (B × C) (D × E)).comp
    (QChannel.reindex (Equiv.prodAssoc B C (D × E)).symm)

/-- Manuscript Definition `def:loc_extend`: recover BC from BE on a
purification of the full BCDE reference state. -/
def LocallyExtendible (σ : QState (B × (C × (D × E)))) : Prop :=
  LocallyRecoverable σ readBE readBC

/-- Manuscript Proposition `prop:extendible-match`: two extensions of the
same extendible BCDE reference that agree on ABE also agree on ABC. -/
theorem locallyExtendible_match {σ : QState (B × (C × (D × E)))}
    (h : LocallyExtendible σ)
    (ρ τ : QState (A × (B × (C × (D × E)))))
    (hρ : Matrix.partialTraceLeft ρ.val = σ.val)
    (hτ : Matrix.partialTraceLeft τ.val = σ.val)
    (hABE : (readBE.ancilla A).mapState ρ = (readBE.ancilla A).mapState τ) :
    (readBC.ancilla A).mapState ρ = (readBC.ancilla A).mapState τ :=
  LocallyRecoverable.outputs_eq h ρ τ hρ hτ hABE

/-- Local extendibility passes to every state supported on the reference's
support subspace, as in Proposition `prop:extendibility-mixture`. -/
theorem LocallyExtendible.of_supported
    {σ τ : QState (B × (C × (D × E)))}
    (h : LocallyExtendible σ) (hs : τ.SupportedBy σ) : LocallyExtendible τ :=
  LocallyRecoverable.of_supported h hs

end ExtendibilityPaper
