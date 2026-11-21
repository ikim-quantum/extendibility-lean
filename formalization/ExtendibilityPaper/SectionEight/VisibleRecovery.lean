import ExtendibilityPaper.Quantum.BoundaryGluingAbstract
import ExtendibilityPaper.Quantum.Ancilla
import ExtendibilityPaper.Quantum.Marginals

/-!
# Recovery from the visible half of a gluing collar

For Theorem 8.6 one must be able to start with the visible state on
`AB`. The merging lemma itself takes the extended state on `ABC`.
The first Petz channel below reconstructs `C` from `B` and depends only
on the shared marginal. The second attaches `D`. Both channels can thus
be fixed before the left parent or its spectator is specified.
-/

noncomputable section

namespace ExtendibilityPaper.MarkovGluing

open MarkovTensor Matrix

variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The trace-preserving completion of the Petz map for a two-factor state. -/
private def referenceChannel (η : QState (B × C)) : QChannel B (B × C) where
  toLinearMap := partialTraceRightPetzChannel η.val η.positive
  cptp := partialTraceRightPetzChannel_isKrausCPTP η.val η.positive η.trace_one

/-- Petz recovery in precisely the finite bases used by `rightRecovery`,
with only its two-factor reference as input. -/
def petzFromMarginal (σ : QState (B × C)) : QChannel B (B × C) :=
  let η := relabel ((Fintype.equivFin B).prodCongr (Fintype.equivFin C)) σ
  decodeProductChannel (referenceChannel η)

theorem rightRecovery_eq_petzFromMarginal (ρ : QState (A × B × C)) :
    rightRecovery ρ = petzFromMarginal (marginalBC ρ) := by
  change decodeProductChannel (referenceChannel (marginalBC (encodeTripartiteState ρ))) =
    decodeProductChannel (referenceChannel _)
  apply congrArg (fun η => decodeProductChannel (referenceChannel η))
  exact QState.ext (traceA_encodeTripartite ρ.val)

/-- A single local channel fixed by the right parent takes the left visible
state to a glued state with both prescribed marginals and both Markov
equalities. The spectator type `A` may include an external ancilla. -/
theorem glue_from_visible_left (σ : QState (B × C × D))
    (hσ : conditionalMutualInfo σ = 0) :
    ∃ Φ : QChannel B (B × C × D),
      ∀ (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × B × C)),
        marginalBC ρ = marginalAB σ → conditionalMutualInfo ρ = 0 →
        let τ := (Φ.ancilla A).mapState (marginalAB ρ)
        retainABCChannelTypes.mapState τ = ρ ∧ discardLeftChannel.mapState τ = σ ∧
        conditionalMutualInfo τ = 0 ∧ conditionalMutualInfo (groupLeft τ) = 0 := by
  refine ⟨((rightRecovery σ).ancilla B).comp (petzFromMarginal (marginalAB σ)), ?_⟩
  intro A _ _ ρ hag hρ
  have hrec : ((rightRecovery ρ).ancilla A).mapState (marginalAB ρ) = ρ :=
    QState.ext (rightRecovery_recovers ρ ((conditionalMutualInfo_eq_zero_iff ρ).mp hρ))
  rw [rightRecovery_eq_petzFromMarginal, hag] at hrec
  dsimp only
  rw [QChannel.mapState_ancilla_comp, hrec]
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := gluing_petz ρ σ (congrArg QState.val hag) hρ hσ
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Encode a left Petz channel using only its prescribed AB marginal. -/
def petzFromLeftMarginal (σ : QState (A × B)) : QChannel B (A × B) :=
  let ab := (Fintype.equivFin A).prodCongr (Fintype.equivFin B)
  let swap := Equiv.prodComm (Fin (Fintype.card A)) (Fin (Fintype.card B))
  decodeProductChannel ((QChannel.reindex swap.symm).comp (referenceChannel (relabel (ab.trans swap) σ)))

theorem leftRecovery_eq_petzFromLeftMarginal (ρ : QState (A × B × C)) :
    leftRecovery ρ = petzFromLeftMarginal (marginalAB ρ) := by
  let ab := (Fintype.equivFin A).prodCongr (Fintype.equivFin B)
  let swap := Equiv.prodComm (Fin (Fintype.card A)) (Fin (Fintype.card B))
  let core (η : QState (Fin (Fintype.card B) × Fin (Fintype.card A))) : QChannel B (A × B) :=
    decodeProductChannel ((QChannel.reindex swap.symm).comp (referenceChannel η))
  change core (marginalBC (reverseState (encodeTripartiteState ρ))) =
    core (relabel (ab.trans swap) (marginalAB ρ))
  apply congrArg core
  apply QState.ext
  change traceA_ABC (reverseTripartite (encodeTripartite ρ.val)) = _
  rw [traceA_reverseTripartite, traceC_encodeTripartite]
  rfl

/-- The channel from the visible right side and the one from the visible
left side produce exactly the same state. Each channel uses only the other
parent's Markov extension; once its visible shared marginal is known the
channel is independent of the input extension. -/
theorem glue_from_both_visible (ρ : QState (A × B × C)) (σ : QState (B × C × D))
    (hag : marginalBC ρ = marginalAB σ)
    (hρ : conditionalMutualInfo ρ = 0) (hσ : conditionalMutualInfo σ = 0) :
    let forward := ((rightRecovery σ).ancilla B).comp (petzFromMarginal (marginalAB σ))
    let backward := (amplifyLeft (C := C) (leftRecovery ρ)).comp (petzFromLeftMarginal (marginalBC ρ))
    let τ := (forward.ancilla A).mapState (marginalAB ρ)
    retainABCChannelTypes.mapState τ = ρ ∧ discardLeftChannel.mapState τ = σ ∧
      groupLeft (groupLeft τ) = (amplifyLeft (C := D) backward).mapState (marginalBC σ) := by
  have hF := rightRecovery_recovers ρ ((conditionalMutualInfo_eq_zero_iff ρ).mp hρ)
  have hB := leftRecovery_recovers σ ((conditionalMutualInfo_eq_zero_iff σ).mp hσ)
  rw [rightRecovery_eq_petzFromMarginal, hag] at hF
  rw [leftRecovery_eq_petzFromLeftMarginal, ← hag] at hB
  change tensorMapIdLM (petzFromLeftMarginal (marginalBC ρ)).toLinearMap (marginalBC σ).val = (groupLeft σ).val at hB
  dsimp only
  rw [QChannel.mapState_ancilla_comp, show ((petzFromMarginal (marginalAB σ)).ancilla A).mapState
      (marginalAB ρ) = ρ from QState.ext hF]
  obtain ⟨h₁,h₂,_,_,h₅⟩ := gluing_petz ρ σ (congrArg QState.val hag) hρ hσ
  refine ⟨h₁,h₂,?_⟩
  apply QState.ext
  change ((groupLeft (gluedStateTypes (rightRecovery σ) ρ)).val).submatrix _ _ =
    tensorMapIdLM (((amplifyLeft (C := C) (leftRecovery ρ)).toLinearMap).comp
      (petzFromLeftMarginal (marginalBC ρ)).toLinearMap) (marginalBC σ).val
  rw [h₅, tensorMapIdLM_comp, LinearMap.comp_apply, hB]
  ext ⟨⟨ab,c⟩,d⟩ ⟨⟨ab',c'⟩,d'⟩
  rfl

/-- Given the uniform collar reconstruction from either inner half, both
channels can be selected directly from the *visible* AB and CD marginals.
No choice of a compatible three-register extension enters their definitions. -/
theorem glue_with_visible_parent_channels
    (fromB : QChannel B (B × C)) (fromC : QChannel C (B × C))
    (ρ : QState (A × B × C)) (σ : QState (B × C × D))
    (hag : marginalBC ρ = marginalAB σ)
    (hB : fromB.mapState (discardLeftChannel.mapState (marginalAB ρ)) = marginalBC ρ)
    (hC : fromC.mapState (discardRightChannel.mapState (marginalBC σ)) = marginalAB σ)
    (hρ : conditionalMutualInfo ρ = 0) (hσ : conditionalMutualInfo σ = 0) :
    let ab := marginalAB ρ
    let cd := marginalBC σ
    let forward := ((petzFromMarginal cd).ancilla B).comp
      (petzFromMarginal (fromC.mapState (discardRightChannel.mapState cd)))
    let backward := (amplifyLeft (C := C) (petzFromLeftMarginal ab)).comp
      (petzFromLeftMarginal (fromB.mapState (discardLeftChannel.mapState ab)))
    let τ := (forward.ancilla A).mapState ab
    retainABCChannelTypes.mapState τ = ρ ∧ discardLeftChannel.mapState τ = σ ∧
      groupLeft (groupLeft τ) = (amplifyLeft (C := D) backward).mapState cd := by
  dsimp only
  rw [hC, hB, ← rightRecovery_eq_petzFromMarginal, ← leftRecovery_eq_petzFromLeftMarginal]
  exact glue_from_both_visible ρ σ hag hρ hσ

end ExtendibilityPaper.MarkovGluing
