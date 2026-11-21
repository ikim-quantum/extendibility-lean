import ExtendibilityPaper.Quantum.Basic

/-! Physical marginal channels and tensor-factor relabelings. -/
noncomputable section
open Matrix
namespace ExtendibilityPaper
namespace QChannel
variable {A B : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def reindex (e : A ≃ B) : QChannel A B where
  toLinearMap := equivReindexMap e
  cptp := equivReindexMap_isKrausCPTP e

def traceRight (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] : QChannel (A × B) A where
  toLinearMap := partialTraceRightLM
  cptp := partialTraceRightLM_isKrausCPTP

def traceLeft (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] : QChannel (A × B) B :=
  (traceRight B A).comp (reindex (Equiv.prodComm A B))

@[simp] theorem traceLeft_apply (X : Operator (A × B)) :
    (traceLeft A B).toLinearMap X = partialTraceLeft X := by
  ext i j
  simp [traceLeft, traceRight, comp, reindex, equivReindexMap,
    partialTraceRightLM, partialTraceRight, partialTraceLeft,
    Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

end QChannel
end ExtendibilityPaper
