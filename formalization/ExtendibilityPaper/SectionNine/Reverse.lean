import ExtendibilityPaper.Quantum.PureReferenceRecovery

/-! # Reverse local extendibility

The purifier is the output of the recovery channel. Changing that purifier
therefore changes the output channel as well. The two marginal equations
below use the order CBA₁ and CA₂D for the two faces of the immersed bridge.
-/

noncomputable section
open Matrix
open scoped ComplexOrder
namespace ExtendibilityPaper.SectionNine
open MarkovTensor LocalPurifiabilityEntropy ImmersedStateRecovery

variable {A A' B C D E : Type*}
variable [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

/-- Exchange the spectator C and the purifying system A. -/
def swapAC : (A × B × C × D × E) ≃ (C × B × A × D × E) where
  toFun x := (x.2.2.1, x.2.1, x.1, x.2.2.2)
  invFun x := (x.2.2.1, x.2.1, x.1, x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The CBE input and CBA target in the reverse recovery equation. -/
def ReverseRecoveryOn (ψ : QState (A × B × C × D × E)) : Prop :=
  ∃ Φ : QChannel (B × E) (B × A),
    (Φ.ancilla C).mapState ((readBE.ancilla C).mapState (relabel swapAC ψ)) =
      (readBC.ancilla C).mapState (relabel swapAC ψ)

/-- Definition `def:rev_loc_extend`, tested on the canonical purification. -/
def ReverseExtendible (σ : QState (B × C × D × E)) : Prop :=
  ReverseRecoveryOn σ.purification

/-- Reverse recovery on a pure reference is equivalent to existence of a
single density matrix on the two copies of A, with both required marginals. -/
theorem reverseRecoveryOn_iff_doubled (ψ : QState (A × B × C × D × E))
    (hp : IsPure ψ) :
    ReverseRecoveryOn ψ ↔
      ∃ τ : QState (C × B × A × A × D),
        doubledABC.mapState τ = (readBC.ancilla C).mapState (relabel swapAC ψ) ∧
        doubledACD.mapState τ = originalACD.mapState (relabel swapAC ψ) :=
  recovery_iff_doubled (relabel swapAC ψ) (hp.relabel swapAC)

private theorem input_entry (ψ : QState (A × B × C × D × E))
    (c c' : C) (b b' : B) (e e' : E) :
    ((readBE.ancilla C).mapState (relabel swapAC ψ)).val (c,b,e) (c',b',e') =
      ∑ d : D, partialTraceLeft ψ.val (b,c,d,e) (b',c',d,e') := by
  simp [readBE, QChannel.comp, QChannel.ancilla, QChannel.mapState,
    idTensorMapLM_apply, idTensorMap_apply, bipartiteBlock_apply,
    partialTraceLeft_apply, relabel, equivReindexMap,
    Matrix.reindex_apply, Matrix.submatrix_apply, swapAC]

private def swapABC : (A × B × C) ≃ (C × B × A) where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem target_eq (ψ : QState (A × B × C × D × E)) :
    (readBC.ancilla C).mapState (relabel swapAC ψ) =
      relabel swapABC ((readBC.ancilla A).mapState ψ) := by
  apply QState.ext
  ext ⟨c,b,a⟩ ⟨c',b',a'⟩
  rfl

private theorem target_channel (Λ : QChannel A A') (ψ : QState (A × B × C × D × E)) :
    (readBC.ancilla C).mapState (relabel swapAC ((amplifyLeft Λ).mapState ψ)) =
      ((Λ.ancilla B).ancilla C).mapState
        ((readBC.ancilla C).mapState (relabel swapAC ψ)) := by
  rw [target_eq, target_eq, PureReferenceRecovery.ancilla_amplifyLeft]
  apply QState.ext
  ext ⟨c,b,a⟩ ⟨c',b',a'⟩
  rfl

private theorem transport_purifier (ψ : QState (A × B × C × D × E))
    (φ : QState (A' × B × C × D × E)) (hp : IsPure ψ) (hp' : IsPure φ)
    (hm : partialTraceLeft ψ.val = partialTraceLeft φ.val)
    (h : ReverseRecoveryOn ψ) : ReverseRecoveryOn φ := by
  obtain ⟨Λ,hΛ⟩ := PureReferenceRecovery.exists_left_channel_between_purifications
    ψ φ hp hp' hm
  have hin : (readBE.ancilla C).mapState (relabel swapAC ψ) =
      (readBE.ancilla C).mapState (relabel swapAC φ) := by
    apply QState.ext
    ext ⟨c,b,e⟩ ⟨c',b',e'⟩
    rw [input_entry, input_entry, hm]
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨(Λ.ancilla B).comp Φ, ?_⟩
  rw [QChannel.mapState_ancilla_comp, ← hin, hΦ, ← hΛ, target_channel]

/-- The reverse recovery condition is independent of the dimension and the
choice of the purification. -/
theorem reverseExtendible_iff_on_purification (σ : QState (B × C × D × E))
    (ψ : QState (A × B × C × D × E)) (hp : IsPure ψ)
    (hm : partialTraceLeft ψ.val = σ.val) :
    ReverseExtendible σ ↔ ReverseRecoveryOn ψ := by
  have hp₀ : IsPure σ.purification :=
    ⟨purificationVector (σ.positive.isHermitian.cfc Real.sqrt), rfl⟩
  have h := hm.trans (canonicalPurification_marginal σ).symm
  exact ⟨transport_purifier _ _ hp₀ hp h.symm, transport_purifier _ _ hp hp₀ h⟩

/-- Corollary `thm:immersion2` for any actual purification of BCDE. -/
theorem reverseExtendible_iff_doubled (σ : QState (B × C × D × E))
    (ψ : QState (A × B × C × D × E)) (hp : IsPure ψ)
    (hm : partialTraceLeft ψ.val = σ.val) :
    ReverseExtendible σ ↔
      ∃ τ : QState (C × B × A × A × D),
        doubledABC.mapState τ = (readBC.ancilla C).mapState (relabel swapAC ψ) ∧
        doubledACD.mapState τ = originalACD.mapState (relabel swapAC ψ) :=
  (reverseExtendible_iff_on_purification σ ψ hp hm).trans
    (reverseRecoveryOn_iff_doubled ψ hp)

end ExtendibilityPaper.SectionNine
