import ExtendibilityPaper.Quantum.LocalRecovery
import QICLean.Algebra.MatrixAux

/-!
# Recovery inherited by supported states

The support part of Proposition `prop:extendibility-mixture`. The very same
channel recovers every density matrix supported by the reference density.
-/

noncomputable section
open scoped ComplexOrder
open Matrix
namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Inclusion in the reference support, expressed without choosing a basis. -/
def QState.SupportedBy (τ σ : QState A) : Prop :=
  σ.positive.supportProj * τ.val = τ.val

theorem QState.SupportedBy.supportProj_left {τ σ : QState A}
    (h : τ.SupportedBy σ) :
    σ.positive.supportProj * τ.positive.supportProj = τ.positive.supportProj := by
  obtain ⟨W, hW⟩ := τ.positive.exists_supportProj_eq_mul
  rw [hW, ← Matrix.mul_assoc, h]

theorem QState.SupportedBy.supportProj_right {τ σ : QState A}
    (h : τ.SupportedBy σ) :
    τ.positive.supportProj * σ.positive.supportProj = τ.positive.supportProj := by
  have hh := congrArg Matrix.conjTranspose h.supportProj_left
  simpa only [conjTranspose_mul, σ.positive.supportProj_isHermitian.eq,
    τ.positive.supportProj_isHermitian.eq] using hh

/-- Support containment preserves recovery with the original channel. -/
theorem RecoveryFor.of_supported {σ τ : QState A} {input : QChannel A B}
    {output : QChannel A C} {R : QChannel B C}
    (h : RecoveryFor σ input output R) (hs : τ.SupportedBy σ) :
    RecoveryFor τ input output R := by
  apply (purification_test_iff_support τ _ _).mpr
  intro X hX
  apply (purification_test_iff_support σ _ _).mp h
  calc
    σ.positive.supportProj * X * σ.positive.supportProj =
        σ.positive.supportProj *
          (τ.positive.supportProj * X * τ.positive.supportProj) *
          σ.positive.supportProj := by rw [hX]
    _ = (σ.positive.supportProj * τ.positive.supportProj) * X *
        (τ.positive.supportProj * σ.positive.supportProj) := by
          simp only [Matrix.mul_assoc]
    _ = X := by rw [hs.supportProj_left, hs.supportProj_right, hX]

theorem LocallyRecoverable.of_supported {σ τ : QState A} {input : QChannel A B}
    {output : QChannel A C} (h : LocallyRecoverable σ input output)
    (hs : τ.SupportedBy σ) : LocallyRecoverable τ input output := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, hR.of_supported hs⟩

/-- Every positive-weight component of a finite mixture lies in its support.
The normalization of the weights follows from the state equation and is not
needed separately for the support argument. -/
theorem QState.supportedBy_of_mixture {I : Type*} [Fintype I]
    (σ : QState A) (τ : I → QState A) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hmix : ∑ i, p i • (τ i).val = σ.val)
    (i : I) (hi : 0 < p i) : (τ i).SupportedBy σ := by
  have hker : ∀ v : A → ℂ, σ.val *ᵥ v = 0 → (τ i).val *ᵥ v = 0 := by
    intro v hv
    have hh := Matrix.PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero
      (fun j => (τ j).positive.smul (hp j)) (by rwa [hmix]) i
    rw [Matrix.smul_mulVec] at hh
    exact (smul_eq_zero.mp hh).resolve_left (ne_of_gt hi)
  have hr := σ.positive.isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le hker
  change (τ i).val * σ.positive.supportProj = (τ i).val at hr
  have hl := congrArg Matrix.conjTranspose hr
  simpa only [QState.SupportedBy, conjTranspose_mul, σ.positive.supportProj_isHermitian.eq,
    (τ i).positive.isHermitian.eq] using hl

/-- All positive-weight mixture components use one and the same recovery map. -/
theorem RecoveryFor.of_mixture {I : Type*} [Fintype I]
    {σ : QState A} {input : QChannel A B} {output : QChannel A C}
    {R : QChannel B C} (h : RecoveryFor σ input output R)
    (τ : I → QState A) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hmix : ∑ i, p i • (τ i).val = σ.val) (i : I) (hi : 0 < p i) :
    RecoveryFor (τ i) input output R :=
  h.of_supported (QState.supportedBy_of_mixture σ τ p hp hmix i hi)

end ExtendibilityPaper
