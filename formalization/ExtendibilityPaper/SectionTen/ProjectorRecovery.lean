import QICLean.Channel.PetzRecovery
import ExtendibilityPaper.Quantum.MarkovTensor
import ExtendibilityPaper.Quantum.SupportRecovery
import QICLean.Algebra.CommutingOverlappingDecomp
import QICLean.Channel.MarginalSupportAbsorption

/-!
# Petz recovery for overlapping commuting constraints (Lemma 10.15)

The reference on BC can be any density matrix. For the paper, take the
normalized local ground projector. All maps act on B with A a spectator.
-/

noncomputable section
set_option maxHeartbeats 1200000
open Matrix
open scoped ComplexOrder Kronecker

namespace ExtendibilityPaper.SectionTen

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- The support-completed Petz channel of a normalized reference on BC. -/
def localPetz (η : QState (B × C)) : QChannel B (B × C) where
  toLinearMap := partialTraceRightPetzChannel η.val η.positive
  cptp := partialTraceRightPetzChannel_isKrausCPTP η.val η.positive η.trace_one

private theorem block_mul {K L : Type*} [Fintype K] [Fintype L]
    (P X : Operator (K × L)) (i j : K) :
    bipartiteBlock (P * X) i j = ∑ k, bipartiteBlock P i k * bipartiteBlock X k j := by
  ext b b'
  simp [Matrix.sum_apply, bipartiteBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type]

private theorem commute_partialTrace_of_slices (T : Operator B) (η : Operator (B × C))
    (h : ∀ k k', Commute T (rightMiddleSlice η k k')) :
    Commute T (partialTraceRight η) := by
  have he : partialTraceRight η = ∑ k, rightMiddleSlice η k k := by
    ext i j
    simp [Matrix.sum_apply, partialTraceRight_apply, rightMiddleSlice]
  rw [he]
  change T * _ = _ * T
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => (h k k).eq)

private theorem commute_lift_of_slices (T : Operator B) (η : Operator (B × C))
    (h : ∀ k k', Commute T (rightMiddleSlice η k k')) :
    Commute (leftKroneckerEmbed (n := C) T) η := by
  change _ * _ = _ * _
  ext ⟨i,k⟩ ⟨j,l⟩
  have he := congrArg (fun X : Operator B => X i j) (h k l).eq
  simpa [leftKroneckerEmbed_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    rightMiddleSlice, Matrix.one_apply] using he

/-- A middle-factor coefficient of the left constraint can pass through the
raw Petz channel whenever it commutes with every coefficient of the right reference. -/
private theorem petzMap_mul (η : QState (B × C)) (T X : Operator B)
    (h : ∀ k k', Commute T (rightMiddleSlice η.val k k')) :
    partialTraceRightPetzMap η.val η.positive (T * X) =
      leftKroneckerEmbed (n := C) T * partialTraceRightPetzMap η.val η.positive X := by
  have ht := commute_partialTrace_of_slices T η.val h
  have hl := commute_lift_of_slices T η.val h
  have hroot : Commute (leftKroneckerEmbed (n := C) T) (η.positive.isHermitian.cfc Real.sqrt) := by
    rw [← η.positive.isHermitian.cfc_eq]
    exact (IsSelfAdjoint.commute_cfc (isHermitian_iff_isSelfAdjoint.mp η.positive.isHermitian)
      hl.symm Real.sqrt).symm
  have hinv : Commute T η.positive.partialTraceRight.supportInvSqrt := by
    rw [PosSemidef.supportInvSqrt, ← η.positive.partialTraceRight.isHermitian.cfc_eq]
    exact (IsSelfAdjoint.commute_cfc (isHermitian_iff_isSelfAdjoint.mp
      η.positive.partialTraceRight.isHermitian) ht.symm _).symm
  let I := η.positive.partialTraceRight.supportInvSqrt
  have hi : I * (T * X) * I = T * (I * X * I) := by
    calc I * (T * X) * I = (I * T) * X * I := by simp [mul_assoc]
         _ = T * (I * X * I) := by rw [← hinv.eq]; simp [I, mul_assoc]
  simp only [partialTraceRightPetzMap_apply]
  rw [hi, map_mul]
  simp only [← mul_assoc]
  rw [← hroot.eq]

private theorem supported_blocks {ρ : QState (A × B)} {τ : QState B}
    (hs : (MarkovTensor.discardLeftChannel.mapState ρ).SupportedBy τ) (i j : A) :
    τ.positive.supportProj * bipartiteBlock ρ.val i j * τ.positive.supportProj =
      bipartiteBlock ρ.val i j := by
  let Q := (MarkovTensor.discardLeftChannel.mapState ρ).positive.supportProj
  let P := τ.positive.supportProj
  have hQP : Q * P = Q := hs.supportProj_right
  have hPQ : P * Q = Q := hs.supportProj_left
  have hl : rightKroneckerEmbed (m := A) Q * ρ.val = ρ.val :=
    ρ.positive.rightKroneckerEmbed_supportProj_mul_self
  have hr : ρ.val * rightKroneckerEmbed (m := A) Q = ρ.val :=
    ρ.positive.mul_rightKroneckerEmbed_supportProj_self
  have hl' : rightKroneckerEmbed (m := A) P * ρ.val = ρ.val := by
    calc _ = rightKroneckerEmbed P * (rightKroneckerEmbed Q * ρ.val) := by rw [hl]
         _ = ρ.val := by rw [← mul_assoc, ← map_mul, hPQ, hl]
  have hr' : ρ.val * rightKroneckerEmbed (m := A) P = ρ.val := by
    calc _ = (ρ.val * rightKroneckerEmbed Q) * rightKroneckerEmbed P := by rw [hr]
         _ = ρ.val := by rw [mul_assoc, ← map_mul, hQP, hr]
  ext b b'
  have entry := congrArg (fun X : Operator (A × B) => X (i,b) (j,b'))
    (show rightKroneckerEmbed P * ρ.val * rightKroneckerEmbed P = ρ.val by rw [hl', hr'])
  simpa [Matrix.mul_apply, rightKroneckerEmbed_apply, Matrix.one_apply,
    Fintype.sum_prod_type, bipartiteBlock_apply] using entry

/-- The AB constraint in the same A(BC) ordering as the recovered state. -/
def onFirstTwo (P : Operator (A × B)) : Operator (A × B × C) :=
  (leftOverlappingLift (c := C) P).submatrix (Equiv.prodAssoc A B C).symm
    (Equiv.prodAssoc A B C).symm

private theorem block_firstTwo (P : Operator (A × B)) (i j : A) :
    bipartiteBlock (onFirstTwo (C := C) P) i j =
      leftKroneckerEmbed (n := C) (bipartiteBlock P i j) := rfl

/-- Lemma 10.15, in tensor-factor coordinates. The normalized BC ground
projector is a possible reference η. More generally its support is the BC
constraint, and commutation with η itself suffices for the left constraint.
The output is stabilized by *both* constraints, including for singular η. -/
theorem petz_recovers_commuting_constraints (P : Operator (A × B))
    (η : QState (B × C)) (ρ : QState (A × B))
    (hcomm : Commute (leftOverlappingLift (c := C) P) (rightOverlappingLift (a := A) η.val))
    (hP : P * ρ.val = ρ.val)
    (hs : (MarkovTensor.discardLeftChannel.mapState ρ).SupportedBy
      (MarkovTensor.discardRightChannel.mapState η)) :
    let τ := ((localPetz η).ancilla A).mapState ρ
    onFirstTwo P * τ.val = τ.val ∧
      rightKroneckerEmbed (m := A) η.positive.supportProj * τ.val = τ.val := by
  let τ := ((localPetz η).ancilla A).mapState ρ
  let F := partialTraceRightPetzMap η.val η.positive
  have hout (i j : A) : bipartiteBlock τ.val i j = F (bipartiteBlock ρ.val i j) := by
    calc bipartiteBlock τ.val i j = partialTraceRightPetzChannel η.val η.positive
            (bipartiteBlock ρ.val i j) := by ext u v; rfl
         _ = _ := partialTraceRightPetzChannel_apply_of_supported η.val η.positive _
           (supported_blocks (ρ := ρ) (τ := MarkovTensor.discardRightChannel.mapState η) hs i j)
  have hcoeff (i k : A) (c c' : C) :
      Commute (bipartiteBlock P i k) (rightMiddleSlice η.val c c') :=
    middleSlices_commute_of_overlappingLifts_commute P η.val hcomm.eq i k c c'
  constructor
  · change onFirstTwo P * τ.val = τ.val
    ext ⟨i, u⟩ ⟨j, v⟩
    change bipartiteBlock (onFirstTwo P * τ.val) i j u v = bipartiteBlock τ.val i j u v
    rw [block_mul, hout]
    have hsum : (∑ k, bipartiteBlock P i k * bipartiteBlock ρ.val k j) =
        bipartiteBlock ρ.val i j := by rw [← block_mul, hP]
    have hblocks : (∑ k, bipartiteBlock (onFirstTwo (C := C) P) i k * bipartiteBlock τ.val k j) =
        F (bipartiteBlock ρ.val i j) := by
      calc _ = ∑ k, F (bipartiteBlock P i k * bipartiteBlock ρ.val k j) := by
             apply Finset.sum_congr rfl
             intro k _
             rw [block_firstTwo, hout, petzMap_mul _ _ _ (hcoeff i k)]
           _ = F (bipartiteBlock ρ.val i j) := by rw [← map_sum, hsum]
    exact congrArg (fun X : Operator (B × C) => X u v) hblocks
  · change rightKroneckerEmbed (m := A) η.positive.supportProj * τ.val = τ.val
    ext ⟨i,u⟩ ⟨j,v⟩
    have hb : η.positive.supportProj * bipartiteBlock τ.val i j = bipartiteBlock τ.val i j := by
      rw [hout]
      dsimp only [F]
      rw [partialTraceRightPetzMap_apply]
      have hroot : η.positive.supportProj * η.positive.isHermitian.cfc Real.sqrt =
          η.positive.isHermitian.cfc Real.sqrt := η.positive.supportProj_mul_cfc_sqrt
      simp only [← mul_assoc, hroot]
    have he := congrArg (fun X : Operator (B × C) => X u v) hb
    simpa [rightKroneckerEmbed_apply, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, bipartiteBlock_apply] using he

end ExtendibilityPaper.SectionTen
