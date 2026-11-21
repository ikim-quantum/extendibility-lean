import ExtendibilityPaper.Recovery.WildeFamily
import ExtendibilityPaper.Recovery.SchattenInterpolation
import ExtendibilityPaper.Recovery.ChannelCompactness
import ExtendibilityPaper.Quantum.Basic

/-! # Full-rank quantitative recoverability for a partial trace

Wilde's two boundary values and Schatten interpolation bound the fidelity
attainable by a channel that exactly recovers the reference. The reference
constraint is kept when taking the compact maximum.
-/

noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Matrix Complex.HadamardThreeLines
namespace ExtendibilityPaper.SectionNine
open Recovery
variable {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Nonempty B] [Nonempty C] {n : ℕ}
variable {ρ σ : Operator (B × C)} (hρ : ρ.PosDef) (hσ : σ.PosDef)
include hρ hσ

/-- Any common upper bound on the fidelity of the rotated Petz family is at
least the exponential of minus one half the relative entropy loss. -/
theorem exp_neg_gap_le_of_rotatedPetz_bound (h₁ : ρ.trace = 1) (e : B × C ≃ Fin n)
    {M : ℝ}
    (hM : ∀ t : ℝ, fidelity (ρ.submatrix e.symm e.symm)
      ((rotatedPetz hσ t (partialTraceRight ρ)).submatrix e.symm e.symm) ≤ M) :
    Real.exp (-(relEntGap ρ σ) / 2) ≤ M := by
  have hnon : 0 ≤ M := (fidelity_nonneg _ _).trans (hM 0)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hpos : 0 < M + ε := by linarith
  have hlog := neg_two_mul_log_le_relEntGap hρ hσ h₁ e hpos (by
    intro θ hθ hθ'
    let G := fun z : ℂ => (wildeFamily hρ hσ z).submatrix e.symm e.symm
    have hd : ∀ i j, DiffContOnCl ℂ (fun z => G z i j) (verticalStrip 0 1) :=
      fun i j => (differentiable_wildeFamily_entry hρ hσ (e.symm i) (e.symm j)).diffContOnCl
    obtain ⟨K,hK⟩ := exists_norm_wildeFamily_entry_le hρ hσ
    have hb : ∃ K : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ∀ i j, ‖G z i j‖ ≤ K :=
      ⟨K, fun z hz i j => hK z hz.1 hz.2 _ _⟩
    have hleft : ∀ t : ℝ, schattenNorm 2 (G (t * Complex.I)) ≤ 1 :=
      fun t => (schattenNorm_two_wildeFamily_imag hρ hσ h₁ e t).le
    have hright : ∀ t : ℝ, schattenNorm 1 (G (1 + t * Complex.I)) ≤ M + ε := by
      intro t
      rw [schattenNorm_one]
      exact (traceNorm_wildeFamily_one_add hρ hσ e t).le.trans
        ((hM (-t)).trans (by linarith))
    simpa only [Real.one_rpow, one_mul] using
      schattenNorm_interpolation hd hb hleft hright hθ hθ')
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  linarith

/-- Quantitative recoverability of a full-rank pair. One CPTP map both
recovers σ exactly and meets the fidelity lower bound for ρ. -/
theorem exists_reference_preserving_recovery (h₁ : ρ.trace = 1) (e : B × C ≃ Fin n) :
    ∃ T : QChannel B (B × C), T.toLinearMap (partialTraceRight σ) = σ ∧
      Real.exp (-(relEntGap ρ σ) / 2) ≤ fidelity (ρ.submatrix e.symm e.symm)
        ((T.toLinearMap (partialTraceRight ρ)).submatrix e.symm e.symm) := by
  let S := {T : Operator B →ₗ[ℂ] Operator (B × C) | IsKrausCPTP T} ∩
    {T | T (partialTraceRight σ) = σ}
  let J := fun T : Operator B →ₗ[ℂ] Operator (B × C) =>
    fidelity (ρ.submatrix e.symm e.symm) ((T (partialTraceRight ρ)).submatrix e.symm e.symm)
  have hK : IsCompact S := isCompact_krausCPTP.inter_right
    (isClosed_eq (continuous_linearMap_apply _) continuous_const)
  have ht (t : ℝ) : rotatedPetz hσ t ∈ S :=
    ⟨rotatedPetz_isKrausCPTP hσ t, rotatedPetz_recovers_sigma hσ t⟩
  have hJ : ContinuousOn J S :=
    (continuousOn_fidelity_channel e (ρ.submatrix e.symm e.symm)
      (partialTraceRight ρ) hρ.posSemidef.partialTraceRight).mono Set.inter_subset_left
  obtain ⟨T,hT,hmax⟩ := hK.exists_isMaxOn ⟨_,ht 0⟩ hJ
  exact ⟨⟨T,hT.1⟩,hT.2,exp_neg_gap_le_of_rotatedPetz_bound hρ hσ h₁ e
    (fun t => hmax (ht t))⟩

end ExtendibilityPaper.SectionNine
