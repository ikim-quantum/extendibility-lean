import ExtendibilityPaper.SectionTen.SequentialGrowth
import ExtendibilityPaper.SectionTen.SiteObservables

/-! Embedded ground projectors commute when the Hamiltonian terms commute
on their common window. The proof also applies to singular Hamiltonians. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen.LocalHamiltonian
open Matrix FiniteSystem

variable {Ω ι : Type*} [DecidableEq Ω] [Fintype ι]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι) {U V W : Finset Ω}

theorem commute_embedded_groundProjector (hUW : U ⊆ W) (T : Operator (Basis H W))
    (hc : Commute T (embedObservable hUW (K.operatorOn U))) :
    Commute T (embedObservable hUW (K.groundProjector U)) := by
  let φ := embedObservable (H := H) hUW
  let d := K.operatorOn_positive U
  let D := φ (K.operatorOn U)
  let P := φ (K.groundProjector U)
  let Z := φ d.supportInv
  have hl : Z * D = 1 - P := by
    dsimp only [Z, D, P, groundProjector]
    rw [← map_mul, d.supportInv_mul_self, map_sub, map_one, sub_sub_cancel]
    rfl
  have hr : D * Z = 1 - P := by
    dsimp only [Z, D, P, groundProjector]
    rw [← map_mul, d.self_mul_supportInv, map_sub, map_one, sub_sub_cancel]
    rfl
  have hDP : D * P = 0 := by
    dsimp only [D, P, groundProjector]
    rw [← map_mul, mul_sub, mul_one, d.mul_supportProj_self, sub_self, map_zero]
  have hPD : P * D = 0 := by
    dsimp only [D, P, groundProjector]
    rw [← map_mul, sub_mul, one_mul, d.supportProj_mul_self, sub_self, map_zero]
  change Commute T D at hc
  have h₁ : (1 - P) * (T * P) = 0 := by
    rw [← hl, mul_assoc, ← mul_assoc D, ← hc.eq, mul_assoc T, hDP, mul_zero, mul_zero]
  have h₂ : (P * T) * (1 - P) = 0 := by
    rw [← hr, ← mul_assoc, mul_assoc P, hc.eq, ← mul_assoc P, hPD, zero_mul, zero_mul]
  simp only [sub_mul, one_mul, sub_eq_zero] at h₁
  simp only [mul_sub, mul_one, sub_eq_zero] at h₂
  exact h₁.trans ((mul_assoc P T P).symm.trans h₂.symm)

theorem embed_operatorOn (hUW : U ⊆ W) :
    embedObservable hUW (K.operatorOn U) =
      ∑ i : {j // K.support j ⊆ U},
        (1 - embedObservable (i.property.trans hUW) (K.Q i.val)) := by
  simp only [operatorOn, map_sum, ← embedObservable_eq_adjoint, embedObservable_trans, map_sub, map_one]

theorem commuting_groundProjectors (hUW : U ⊆ W) (hVW : V ⊆ W)
    (hc : K.CommutingOn W) :
    Commute (embedObservable hUW (K.groundProjector U)) (embedObservable hVW (K.groundProjector V)) := by
  apply K.commute_embedded_groundProjector
  apply Commute.symm
  apply K.commute_embedded_groundProjector
  rw [K.embed_operatorOn, K.embed_operatorOn]
  apply Commute.sum_left
  intro j _
  apply Commute.sum_right
  intro i _
  exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (hc _ _ _ _))

end ExtendibilityPaper.SectionTen.LocalHamiltonian
