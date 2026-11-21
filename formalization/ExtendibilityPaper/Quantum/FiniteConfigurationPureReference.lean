import ExtendibilityPaper.Quantum.FiniteConfigurationCoordinates
import ExtendibilityPaper.Quantum.FinitePureSourceRecovery

/-!
# The actual finite-source purifier in BCDE coordinates

Unused physical sites form G = V \ (B ∪ C ∪ D ∪ E). They stay jointly
correlated with the external purifier, while the reference is exactly the
original full BCDE marginal. The doubled-state test is therefore a test of
the finite configuration's actual local extendibility.
-/

noncomputable section
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.FiniteLocalAxioms.Configuration
open FiniteSystem Matrix LocalPurifiabilityEntropy

variable {Ω : Type*} [DecidableEq Ω]
variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (p : Configuration Ω) {V : Finset Ω}
variable (A : Type*) [Fintype A] [DecidableEq A]

/-- Reorder the whole finite source, retaining every unused site in G. -/
def pureReferenceCoordinates (h : p.support ⊆ V) :
    A × Basis H V ≃ (A × Basis H (V \ p.support)) ×
      (Basis H p.B × (Basis H p.C × (Basis H p.D × Basis H p.E))) :=
  (FiniteSystem.regroup (H:=H) A h).trans
    (Equiv.prodCongr (Equiv.refl _) (supportCoordinates H p))

def pureReference (h : p.support ⊆ V) (ρ : QState (A × Basis H V)) :
    QState ((A × Basis H (V \ p.support)) ×
      (Basis H p.B × (Basis H p.C × (Basis H p.D × Basis H p.E)))) :=
  (QChannel.reindex (pureReferenceCoordinates H p A h)).mapState ρ

theorem pureReference_eq_reindex (h : p.support ⊆ V) (ρ : QState (A × Basis H V)) :
    pureReference H p A h ρ =
      ((QChannel.reindex (supportCoordinates H p)).ancilla (A × Basis H (V \ p.support))).mapState
        ((QChannel.reindex (FiniteSystem.regroup (H:=H) A h)).mapState ρ) := by
  apply QState.ext
  ext x y
  rfl

theorem pureReference_isPure (h : p.support ⊆ V) (ρ : QState (A × Basis H V))
    (hρ : IsPure ρ) : IsPure (pureReference H p A h ρ) :=
  hρ.relabel (pureReferenceCoordinates H p A h)

/-- The BCDE density is the original full-support marginal of the supplied
finite source. Discarding G and the original purifier is a literal trace. -/
theorem pureReference_marginal (h : p.support ⊆ V) (σ : QState (Basis H V))
    (ρ : QState (A × Basis H V)) (hm : partialTraceLeft ρ.val = σ.val) :
    partialTraceLeft (pureReference H p A h ρ).val =
      ((QChannel.reindex (supportCoordinates H p)).mapState (p.reference H h σ)).val := by
  rw [pureReference_eq_reindex]
  change partialTraceLeft
      (((QChannel.reindex (supportCoordinates H p)).ancilla (A × Basis H (V \ p.support))).toLinearMap
        ((QChannel.reindex (FiniteSystem.regroup (H:=H) A h)).toLinearMap ρ.val)) = _
  rw [FiniteSystem.ancilla_traceLeft,FiniteSystem.regroup_physical_marginal,hm]
  rfl

/-- The actual finite source purification may be used directly in the
doubled-copy criterion, without a canonical-purifier identification. -/
theorem extendible_iff_doubled_on_finite_purification (h : p.support ⊆ V)
    (σ : QState (Basis H V)) (ρ : QState (A × Basis H V))
    (hρ : IsPure ρ) (hm : partialTraceLeft ρ.val = σ.val) :
    p.Extendible H (p.reference H h σ) ↔
      ∃ τ : QState ((A × Basis H (V \ p.support)) ×
          (Basis H p.B × (Basis H p.C × (Basis H p.C × Basis H p.D)))),
        ImmersedStateRecovery.doubledABC.mapState τ =
          (readBC.ancilla (A × Basis H (V \ p.support))).mapState (pureReference H p A h ρ) ∧
        ImmersedStateRecovery.doubledACD.mapState τ =
          ImmersedStateRecovery.originalACD.mapState (pureReference H p A h ρ) := by
  exact (extendible_iff_coordinates H p (p.reference H h σ)).trans
    (PureReferenceRecovery.locallyExtendible_iff_doubled_of_purification
      _ (pureReference H p A h ρ) (pureReference_isPure H p A h ρ hρ)
      (pureReference_marginal H p A h σ ρ hm))

end ExtendibilityPaper.FiniteLocalAxioms.Configuration

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReferenceCoordinates,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReference_eq_reindex,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReference_isPure,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.pureReference_marginal,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.extendible_iff_doubled_on_finite_purification] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
