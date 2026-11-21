import ExtendibilityPaper.Quantum.Basic
import QICLean.Analysis.MatrixSqrt
import QICLean.Channel.MarginalSupportAbsorption
import Mathlib.Data.Matrix.Basis

/-!
# Purification tests and arbitrary correlated extensions

Source: manuscript Lemma `lem:supp_puri` and the paragraph immediately after
Definition `def:loc_extend`. We test a linear map on the vectorization of the
positive square root. This determines its action on the entire support corner,
and hence on every block of every positive extension of the reference state.
-/

noncomputable section
open scoped ComplexOrder Matrix Kronecker
open Matrix

namespace ExtendibilityPaper

variable {A B D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype D] [DecidableEq D]

/-- Vectorization, with the purifying factor first and physical factor second. -/
def purificationVector (S : Operator A) : A × A → ℂ := fun p => S p.2 p.1

def purificationProjector (S : Operator A) : Operator (A × A) :=
  vecMulVec (purificationVector S) (star (purificationVector S))

/-- A block of the vectorized projector is a conjugated matrix unit. -/
theorem purificationProjector_block (S : Operator A) (i j : A) :
    bipartiteBlock (purificationProjector S) i j =
      S * single i j 1 * S.conjTranspose := by
  ext a b
  simp only [bipartiteBlock_apply, purificationProjector, vecMulVec_apply,
    Pi.star_apply, purificationVector, mul_apply, conjTranspose_apply]
  simp [single, ite_and]

omit [Fintype B] [DecidableEq B] in
/-- Testing one vectorized projector determines the map on its entire matrix corner. -/
theorem purification_test_iff_corner (S : Operator A)
    (Φ Ψ : Operator A →ₗ[ℂ] Operator B) :
    idTensorMap Φ (purificationProjector S) = idTensorMap Ψ (purificationProjector S) ↔
      ∀ X : Operator A, Φ (S * X * S.conjTranspose) = Ψ (S * X * S.conjTranspose) := by
  constructor
  · intro h X
    have hunit (i j : A) :
        Φ (S * single i j 1 * S.conjTranspose) =
          Ψ (S * single i j 1 * S.conjTranspose) := by
      ext a b
      have hij := congrArg (fun M => M (i, a) (j, b)) h
      simpa only [idTensorMap_apply, purificationProjector_block] using hij
    conv_lhs => rw [matrix_eq_sum_single X]
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [Matrix.mul_sum, Matrix.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he : single i j (X i j) = (X i j) • single i j (1 : ℂ) := by
      simp
    rw [he, Matrix.mul_smul, Matrix.smul_mul, map_smul, map_smul, hunit]
  · intro h
    ext ⟨i, a⟩ ⟨j, b⟩
    simpa only [idTensorMap_apply, purificationProjector_block] using
      congrArg (fun M => M a b) (h (single i j 1))

def canonicalPurification (σ : QState A) : Operator (A × A) :=
  purificationProjector (σ.positive.isHermitian.cfc Real.sqrt)

theorem canonicalPurification_positive (σ : QState A) :
    (canonicalPurification σ).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem canonicalPurification_marginal (σ : QState A) :
    partialTraceLeft (canonicalPurification σ) = σ.val := by
  have he (S : Operator A) : partialTraceLeft (purificationProjector S) =
      S * S.conjTranspose := by
    ext i j
    simp [partialTraceLeft, purificationProjector, vecMulVec_apply,
      purificationVector, mul_apply, conjTranspose_apply]
  rw [canonicalPurification, he, σ.positive.cfc_sqrt_isHermitian.eq,
    σ.positive.cfc_sqrt_mul_self]

theorem canonicalPurification_trace (σ : QState A) :
    (canonicalPurification σ).trace = 1 := by
  rw [← trace_partialTraceLeft, canonicalPurification_marginal, σ.trace_one]

/-- The tested operator is an actual normalized pure-state density matrix. -/
def QState.purification (σ : QState A) : QState (A × A) where
  val := canonicalPurification σ
  positive := canonicalPurification_positive σ
  trace_one := canonicalPurification_trace σ

omit [Fintype B] [DecidableEq B] in
/-- The purification test implies equality on every operator in the support corner. -/
theorem agree_on_support_of_purification (σ : QState A)
    (Φ Ψ : Operator A →ₗ[ℂ] Operator B)
    (h : idTensorMap Φ (canonicalPurification σ) =
      idTensorMap Ψ (canonicalPurification σ)) (X : Operator A) :
    Φ (σ.positive.supportProj * X * σ.positive.supportProj) =
      Ψ (σ.positive.supportProj * X * σ.positive.supportProj) := by
  have hcorner := (purification_test_iff_corner _ Φ Ψ).mp h
    (σ.positive.supportInvSqrt * X * σ.positive.supportInvSqrt)
  rw [σ.positive.cfc_sqrt_isHermitian.eq] at hcorner
  have he : σ.positive.isHermitian.cfc Real.sqrt *
      (σ.positive.supportInvSqrt * X * σ.positive.supportInvSqrt) *
      σ.positive.isHermitian.cfc Real.sqrt =
      (σ.positive.isHermitian.cfc Real.sqrt * σ.positive.supportInvSqrt) * X *
      (σ.positive.supportInvSqrt * σ.positive.isHermitian.cfc Real.sqrt) := by
    simp only [Matrix.mul_assoc]
  rw [he, σ.positive.cfc_sqrt_mul_supportInvSqrt,
    σ.positive.supportInvSqrt_mul_cfc_sqrt] at hcorner
  exact hcorner

/-- Each block of a positive extension lies in the support of its marginal. -/
theorem extension_block_supported (σ : QState A) (ρ : Operator (D × A))
    (hρ : ρ.PosSemidef) (hmargin : partialTraceLeft ρ = σ.val) (i j : D) :
    σ.positive.supportProj * bipartiteBlock ρ i j * σ.positive.supportProj =
      bipartiteBlock ρ i j := by
  have hL := hρ.rightKroneckerEmbed_supportProj_mul_self
  have hR := hρ.mul_rightKroneckerEmbed_supportProj_self
  have hP : (hρ.partialTraceLeft).isHermitian.supportProj = σ.positive.supportProj := by
    congr 1
  rw [hP] at hL hR
  have hleft : σ.positive.supportProj * bipartiteBlock ρ i j =
      bipartiteBlock ρ i j := by
    ext a b
    have hh := congrArg (fun M => M (i, a) (j, b)) hL
    simpa [rightKroneckerEmbed_apply, mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using hh
  have hright : bipartiteBlock ρ i j * σ.positive.supportProj =
      bipartiteBlock ρ i j := by
    ext a b
    have hh := congrArg (fun M => M (i, a) (j, b)) hR
    simpa [rightKroneckerEmbed_apply, mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using hh
  rw [hleft, hright]

omit [Fintype B] [DecidableEq B] in
/-- A single purification test works for every finite correlated extension. -/
theorem purification_test_on_extension (σ : QState A)
    (Φ Ψ : Operator A →ₗ[ℂ] Operator B)
    (h : idTensorMap Φ (canonicalPurification σ) =
      idTensorMap Ψ (canonicalPurification σ))
    (ρ : Operator (D × A)) (hρ : ρ.PosSemidef)
    (hmargin : partialTraceLeft ρ = σ.val) :
    idTensorMap Φ ρ = idTensorMap Ψ ρ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hb := agree_on_support_of_purification σ Φ Ψ h (bipartiteBlock ρ i j)
  rw [extension_block_supported σ ρ hρ hmargin i j] at hb
  exact congrArg (fun M => M a b) hb

omit [Fintype B] [DecidableEq B] in
/-- An exact support-corner characterization, valid without full rank. -/
theorem purification_test_iff_support (σ : QState A)
    (Φ Ψ : Operator A →ₗ[ℂ] Operator B) :
    idTensorMap Φ (canonicalPurification σ) = idTensorMap Ψ (canonicalPurification σ) ↔
      ∀ X : Operator A, σ.positive.supportProj * X * σ.positive.supportProj = X →
        Φ X = Ψ X := by
  constructor
  · intro h X hX
    have hh := agree_on_support_of_purification σ Φ Ψ h X
    rwa [hX] at hh
  · intro h
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrArg (fun M => M a b) (h _ (extension_block_supported σ
      (canonicalPurification σ) (canonicalPurification_positive σ)
      (canonicalPurification_marginal σ) i j))

end ExtendibilityPaper
