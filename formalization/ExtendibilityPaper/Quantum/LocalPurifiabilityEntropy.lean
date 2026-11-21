import ExtendibilityPaper.Quantum.ConditionalInformation
import ExtendibilityPaper.Quantum.MarkovRecoveryTypes
import QICLean.Entropy.ProductMarginals

/-!
# Pure-state entropy identities for local purifiability

The complement identities below hold for arbitrary finite factors, including
singular reduced states. They support the equivalence between A0 and exact
factorization of the separated marginal in Definition `def:loc_puri`.
-/

noncomputable section

open Matrix ExtendibilityPaper.MarkovTensor
open scoped ComplexOrder Matrix Kronecker

namespace ExtendibilityPaper.LocalPurifiabilityEntropy

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Purity expressed by an actual vector projector, without a rank hypothesis. -/
def IsPure (ρ : QState A) : Prop :=
  ∃ v : A → ℂ, ρ.val = vecMulVec v (star v)

theorem IsPure.relabel {ρ : QState A} (hρ : IsPure ρ) (e : A ≃ B) :
    IsPure (relabel e ρ) := by
  obtain ⟨v, hv⟩ := hρ
  refine ⟨v ∘ e.symm, ?_⟩
  ext i j
  simp [hv, vecMulVec_apply]

/-- The entropy of a normalized pure state is zero. -/
theorem IsPure.entropy_eq_zero {ρ : QState A} (hρ : IsPure ρ) :
    entropy ρ = 0 := by
  apply vonNeumannEntropy_eq_zero_of_rank_le_one ρ.positive ρ.trace_one
  obtain ⟨v, hv⟩ := hρ
  rw [hv]
  exact rank_vecMulVec_le _ _

/-- Complementary reductions of a pure state have equal entropy. -/
theorem IsPure.entropy_complementary {ρ : QState (A × B)} (hρ : IsPure ρ) :
    entropy (discardRightChannel.mapState ρ) =
      entropy (discardLeftChannel.mapState ρ) := by
  obtain ⟨v, hv⟩ := hρ
  let M : Matrix A B ℂ := fun a b => v (a,b)
  have hright : partialTraceRight ρ.val = M * M.conjTranspose := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [hv, partialTraceRight_apply, vecMulVec_apply,
      M]
  have hleft : partialTraceLeft ρ.val =
      (M.conjTranspose * M).map (starRingEnd ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [hv, partialTraceLeft_apply, vecMulVec_apply,
      M, map_sum, mul_comm]
  change vonNeumannEntropy (partialTraceRight ρ.val) _ =
    vonNeumannEntropy (partialTraceLeft ρ.val) _
  calc
    _ = vonNeumannEntropy (M * M.conjTranspose)
        (posSemidef_self_mul_conjTranspose M).isHermitian :=
      vonNeumannEntropy_congr hright _ _
    _ = vonNeumannEntropy (M.conjTranspose * M)
        (posSemidef_conjTranspose_mul_self M).isHermitian :=
      vonNeumannEntropy_mul_comm _ _ _ _
    _ = vonNeumannEntropy ((M.conjTranspose * M).map (starRingEnd ℂ)) _ :=
      (vonNeumannEntropy_map_conj _ _).symm
    _ = _ := vonNeumannEntropy_congr hleft.symm _ _

/-- Exchange the first two factors, keeping the separated endpoints together. -/
def middleFirst : (A × B × C) ≃ (B × A × C) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The joint marginal on the two outer tensor factors. -/
def marginalAC (ρ : QState (A × B × C)) : QState (A × C) :=
  discardLeftChannel.mapState (relabel middleFirst ρ)

/-- Mutual information using the actual two marginals of a bipartite state. -/
def mutualInfo (ρ : QState (A × B)) : ℝ :=
  entropy (discardRightChannel.mapState ρ) +
    entropy (discardLeftChannel.mapState ρ) - entropy ρ

theorem marginalAC_left (ρ : QState (A × B × C)) :
    discardRightChannel.mapState (marginalAC ρ) =
      discardRightChannel.mapState ρ := by
  apply QState.ext
  ext i j
  change (∑ c, ∑ b, ρ.val (i,b,c) (j,b,c)) =
    ∑ bc, ρ.val (i,bc) (j,bc)
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem marginalAC_right (ρ : QState (A × B × C)) :
    discardLeftChannel.mapState (marginalAC ρ) =
      discardLeftChannel.mapState (marginalBC ρ) := by
  apply QState.ext
  ext i j
  change (∑ a, ∑ b, ρ.val (a,b,i) (a,b,j)) =
    ∑ b, ∑ a, ρ.val (a,b,i) (a,b,j)
  exact Finset.sum_comm

theorem middleFirst_left (ρ : QState (A × B × C)) :
    discardRightChannel.mapState (relabel middleFirst ρ) = marginalB ρ := by
  apply QState.ext
  ext i j
  change (∑ ac : A × C, ρ.val (ac.1,i,ac.2) (ac.1,j,ac.2)) =
    ∑ a, ∑ c, ρ.val (a,i,c) (a,j,c)
  exact Fintype.sum_prod_type _

theorem groupLeft_right (ρ : QState (A × B × C)) :
    discardLeftChannel.mapState (groupLeft ρ) =
      discardLeftChannel.mapState (marginalBC ρ) := by
  apply QState.ext
  ext i j
  change (∑ ab : A × B, ρ.val (ab.1,ab.2,i) (ab.1,ab.2,j)) =
    ∑ b, ∑ a, ρ.val (a,b,i) (a,b,j)
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- For a pure tripartite state, conditional mutual information equals the
mutual information of the two separated endpoints. -/
theorem IsPure.conditionalMutualInfo_eq_mutualInfo {ρ : QState (A × B × C)}
    (hρ : IsPure ρ) :
    conditionalMutualInfo ρ = mutualInfo (marginalAC ρ) := by
  have hA := hρ.entropy_complementary
  have hC := (hρ.relabel (Equiv.prodAssoc A B C).symm).entropy_complementary
  have hB := (hρ.relabel (middleFirst (A := A) (B := B) (C := C))).entropy_complementary
  change entropy (marginalAB ρ) =
    entropy (discardLeftChannel.mapState (groupLeft ρ)) at hC
  change entropy (discardRightChannel.mapState ρ) = entropy (marginalBC ρ) at hA
  rw [groupLeft_right] at hC
  change entropy (discardRightChannel.mapState (MarkovTensor.relabel middleFirst ρ)) =
    entropy (marginalAC ρ) at hB
  rw [middleFirst_left] at hB
  unfold conditionalMutualInfo mutualInfo
  rw [marginalAC_left, marginalAC_right, hρ.entropy_eq_zero]
  linarith

def insertMiddleUnit : (A × B) ≃ (A × Unit × B) where
  toFun x := (x.1, (), x.2)
  invFun x := (x.1, x.2.2)
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a, ⟨⟩, b⟩; rfl

def appendUnit : A ≃ (A × Unit) where
  toFun x := (x, ())
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a, ⟨⟩⟩; rfl

def prependUnit : A ≃ (Unit × A) where
  toFun x := ((), x)
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨⟨⟩, a⟩; rfl

theorem entropy_unit (ρ : QState Unit) : entropy ρ = 0 := by
  apply vonNeumannEntropy_eq_zero_of_rank_le_one ρ.positive ρ.trace_one
  simpa using ρ.val.rank_le_card_width

theorem marginalAB_insertMiddleUnit (ρ : QState (A × B)) :
    marginalAB (relabel insertMiddleUnit ρ) =
      relabel appendUnit (discardRightChannel.mapState ρ) := by
  apply QState.ext
  ext ⟨a, ⟨⟩⟩ ⟨a', ⟨⟩⟩
  rfl

theorem marginalBC_insertMiddleUnit (ρ : QState (A × B)) :
    marginalBC (relabel insertMiddleUnit ρ) =
      relabel prependUnit (discardLeftChannel.mapState ρ) := by
  apply QState.ext
  ext ⟨⟨⟩, b⟩ ⟨⟨⟩, b'⟩
  rfl

theorem conditionalMutualInfo_insertMiddleUnit (ρ : QState (A × B)) :
    conditionalMutualInfo (relabel insertMiddleUnit ρ) = mutualInfo ρ := by
  unfold conditionalMutualInfo mutualInfo
  rw [marginalAB_insertMiddleUnit, marginalBC_insertMiddleUnit,
    entropy_relabel, entropy_relabel, entropy_relabel, entropy_unit, sub_zero]

/-- Zero mutual information forces the full joint state to factorize. This
uses completed Petz recovery for a one-dimensional middle system and therefore
needs no invertibility of either marginal. -/
theorem eq_product_of_mutualInfo_eq_zero (ρ : QState (A × B))
    (h : mutualInfo ρ = 0) :
    ρ.val = partialTraceRight ρ.val ⊗ₖ partialTraceLeft ρ.val := by
  let τ := relabel (insertMiddleUnit (A := A) (B := B)) ρ
  have hτ : IsMarkov τ.val τ.positive.isHermitian :=
    (conditionalMutualInfo_eq_zero_iff τ).mp
      ((conditionalMutualInfo_insertMiddleUnit ρ).trans h)
  let Φ := rightRecovery τ
  have hrec := rightRecovery_recovers τ hτ
  let β : Operator B := fun b b' => Φ.toLinearMap (1 : Operator Unit) ((), b) ((), b')
  have hfactor (a a' : A) (b b' : B) :
      ρ.val (a,b) (a',b') = partialTraceRight ρ.val a a' * β b b' := by
    have hb : bipartiteBlock
        (partialTraceRight (τ.val.submatrix (Equiv.prodAssoc A Unit B)
          (Equiv.prodAssoc A Unit B))) a a' =
        (partialTraceRight ρ.val a a') • (1 : Operator Unit) := by
      ext ⟨⟩ ⟨⟩
      simp only [bipartiteBlock_apply, partialTraceRight_apply,
        Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        ite_true, smul_eq_mul, mul_one]
      rfl
    have he := congrArg (fun X => X (a, (), b) (a', (), b')) hrec
    change Φ.toLinearMap
      (bipartiteBlock
        (partialTraceRight (τ.val.submatrix (Equiv.prodAssoc A Unit B)
          (Equiv.prodAssoc A Unit B))) a a') ((), b) ((), b') =
      ρ.val (a,b) (a',b') at he
    rw [hb, map_smul] at he
    exact he.symm
  have hβ : β = partialTraceLeft ρ.val := by
    ext b b'
    simp only [partialTraceLeft_apply, hfactor, ← Finset.sum_mul]
    have ht : (∑ a, partialTraceRight ρ.val a a) = 1 :=
      (trace_partialTraceRight ρ.val).trans ρ.trace_one
    rw [ht, one_mul]
  ext ⟨a,b⟩ ⟨a',b'⟩
  simpa only [kroneckerMap_apply, hβ] using hfactor a a' b b'

/-- Exact product characterization of zero mutual information for arbitrary
finite density matrices, without full-rank assumptions. -/
theorem mutualInfo_eq_zero_iff_product (ρ : QState (A × B)) :
    mutualInfo ρ = 0 ↔
      ρ.val = partialTraceRight ρ.val ⊗ₖ partialTraceLeft ρ.val := by
  constructor
  · exact eq_product_of_mutualInfo_eq_zero ρ
  · intro h
    have hd := quantumRelativeEntropy_product_marginals ρ.positive
    rw [← h, quantumRelativeEntropy_self] at hd
    exact hd.symm

/-- In a pure tripartite state, equality in strong subadditivity is exactly
factorization of its separated outer marginal. -/
theorem IsPure.isMarkov_iff_product_marginalAC {ρ : QState (A × B × C)}
    (hρ : IsPure ρ) :
    IsMarkov ρ.val ρ.positive.isHermitian ↔
      (marginalAC ρ).val =
        partialTraceRight (marginalAC ρ).val ⊗ₖ partialTraceLeft (marginalAC ρ).val := by
  rw [← conditionalMutualInfo_eq_zero_iff, hρ.conditionalMutualInfo_eq_mutualInfo,
    mutualInfo_eq_zero_iff_product]

/-- The A0 expression of the right two-factor state is the conditional mutual
information of any purification. -/
theorem IsPure.conditionalMutualInfo_eq_A0 {ρ : QState (A × B × C)}
    (hρ : IsPure ρ) :
    conditionalMutualInfo ρ = entropy (marginalBC ρ) +
      entropy (discardLeftChannel.mapState (marginalBC ρ)) - entropy (marginalB ρ) := by
  have hC := (hρ.relabel (Equiv.prodAssoc A B C).symm).entropy_complementary
  change entropy (marginalAB ρ) =
    entropy (discardLeftChannel.mapState (groupLeft ρ)) at hC
  rw [groupLeft_right] at hC
  unfold conditionalMutualInfo
  rw [hρ.entropy_eq_zero]
  linarith

/-- A0 vanishes exactly when the purifying system and the inner system are
independent. This holds for every purification, including singular states. -/
theorem IsPure.A0_eq_zero_iff_product_marginalAC {ρ : QState (A × B × C)}
    (hρ : IsPure ρ) :
    entropy (marginalBC ρ) +
        entropy (discardLeftChannel.mapState (marginalBC ρ)) - entropy (marginalB ρ) = 0 ↔
      (marginalAC ρ).val =
        partialTraceRight (marginalAC ρ).val ⊗ₖ partialTraceLeft (marginalAC ρ).val := by
  rw [← hρ.conditionalMutualInfo_eq_A0, conditionalMutualInfo_eq_zero_iff,
    hρ.isMarkov_iff_product_marginalAC]

end ExtendibilityPaper.LocalPurifiabilityEntropy
