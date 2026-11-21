import ExtendibilityPaper.SectionNine.ConditionalRecovery
import ExtendibilityPaper.SectionNine.BridgeCompactness
import QICLean.Analysis.TraceNormContractivity

/-! # Trace-norm error on recovered bridge patches -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
namespace ExtendibilityPaper.SectionNine
open MarkovTensor Recovery
variable {n : ℕ}

private theorem traceNorm_cross (P Q : Operator (Fin n)) :
    traceNorm (Pᴴ * Q) ≤ Real.sqrt ((Pᴴ * P).trace.re) * Real.sqrt ((Qᴴ * Q).trace.re) := by
  obtain ⟨V,hV,h⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (Pᴴ * Q)
  have hv : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  have ht : ((P * V)ᴴ * (P * V)).trace = (Pᴴ * P).trace := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hv, Matrix.one_mul]
  have hh := norm_trace_conjTranspose_mul_le_sqrt Q (P * V)
  rw [ht, ← Matrix.mul_assoc, ← Matrix.conjTranspose_conjTranspose P, ← Matrix.conjTranspose_mul] at hh
  simpa only [Matrix.conjTranspose_conjTranspose, h, Complex.norm_of_nonneg (traceNorm_nonneg _),
    mul_comm] using hh

/-- A dimension-independent trace-norm estimate with the rate needed by the
hairpin construction. Both states may be singular. -/
theorem traceNorm_sub_le_of_fidelity (ρ σ : QState (Fin n)) :
    traceNorm (ρ.val - σ.val) ≤ 2 * Real.sqrt (2 - 2 * fidelity ρ.val σ.val) := by
  let P := CFC.sqrt ρ.val
  let S := CFC.sqrt σ.val
  obtain ⟨U,hU,h⟩ := exists_mem_unitaryGroup_trace_conjTranspose_mul_eq (P * S)
  let Q := U * S
  have hP : Pᴴ = P := conjTranspose_cfc_sqrt _
  have hS : Sᴴ = S := conjTranspose_cfc_sqrt _
  have hPP : Pᴴ * P = ρ.val := by rw [hP]; exact CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg
  have hQQ : Qᴴ * Q = σ.val := by
    have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
    change (U * S)ᴴ * (U * S) = _
    rw [conjTranspose_mul, hS, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U S, hu, Matrix.one_mul]
    exact CFC.sqrt_mul_sqrt_self _ σ.positive.nonneg
  have hPQ : (Pᴴ * Q).trace = (fidelity ρ.val σ.val : ℂ) := by
    rw [conjTranspose_mul, hS, hP] at h
    change (Pᴴ * (U * S)).trace = _
    rwa [hP, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hQP : (Qᴴ * P).trace = (fidelity ρ.val σ.val : ℂ) := by
    have he := congrArg star hPQ
    simpa only [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal] using he
  have hdiff : ((P-Q)ᴴ * (P-Q)).trace.re = 2 - 2 * fidelity ρ.val σ.val := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hPP, hQQ, hPQ, hQP,
      ρ.trace_one, σ.trace_one]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    ring
  have hsplit : ρ.val - σ.val = (P-Q)ᴴ * P + Qᴴ * (P-Q) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hPP, hQQ]
    abel
  have hfirst := traceNorm_cross (P-Q) P
  have hsecond := traceNorm_cross Q (P-Q)
  rw [hdiff, hPP, ρ.trace_one, Complex.one_re, Real.sqrt_one, mul_one] at hfirst
  rw [hdiff, hQQ, σ.trace_one, Complex.one_re, Real.sqrt_one, one_mul] at hsecond
  rw [hsplit]
  exact (traceNorm_add_le _ _).trans (by linarith)

variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D]

/-- Applying any further physical channel, in particular partial trace or
bridge shortening, contracts the trace-norm error. -/
theorem traceError_channel (T : QChannel A B) (ρ σ : QState A) :
    traceError (T.mapState ρ).val (T.mapState σ).val ≤ traceError ρ.val σ.val := by
  let e := Fintype.equivFin A
  let f := Fintype.equivFin B
  let Φ := QChannel.relabel e f T
  let ρ' := (QChannel.reindex e).mapState ρ
  let σ' := (QChannel.reindex e).mapState σ
  have h := traceNorm_map_sub_map_le_of_positive_of_tracePreserving
    (T := Φ.toLinearMap) (fun _ hx => Φ.cptp.map_posSemidef hx) Φ.cptp.trace_map
    ρ'.positive σ'.positive ρ'.trace_one σ'.trace_one
  change traceNorm ((Φ.mapState ρ').val - (Φ.mapState σ').val) ≤ _ at h
  have he (ω : QState A) : Φ.mapState ((QChannel.reindex e).mapState ω) =
      (QChannel.reindex f).mapState (T.mapState ω) := by
    simp only [Φ,QChannel.relabel,QChannel.mapState_comp,QChannel.reindex_symm_mapState]
  dsimp only [ρ', σ'] at h
  rw [he, he] at h
  exact h

/-- A channel on B recovers all readouts of ABC simultaneously with a common
trace-norm error. The readout can include tube shortening and patch restriction. -/
theorem conditional_recovery_trace [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : QState (A × B × C)) :
    ∃ T : QChannel B (B × C),
      ∀ (out : Type*) [Fintype out] [DecidableEq out] (K : QChannel (A × B × C) out),
        traceError (K.mapState ρ).val
          (K.mapState ((T.ancilla A).mapState (marginalAB ρ))).val ≤
            2 * Real.sqrt (2 - 2 * Real.exp (-conditionalMutualInfo ρ / 2)) := by
  let e := Fintype.equivFin (A × B × C)
  obtain ⟨T,hT⟩ := conditional_recovery ρ e
  let τ := (T.ancilla A).mapState (marginalAB ρ)
  refine ⟨T,fun out _ _ K => (traceError_channel K ρ τ).trans ?_⟩
  have h := traceNorm_sub_le_of_fidelity ((QChannel.reindex e).mapState ρ)
    ((QChannel.reindex e).mapState τ)
  apply h.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  change 2 - 2 * fidelity (ρ.val.submatrix e.symm e.symm) (τ.val.submatrix e.symm e.symm) ≤ _
  linarith

end ExtendibilityPaper.SectionNine
