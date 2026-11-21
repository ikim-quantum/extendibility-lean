import ExtendibilityPaper.Quantum.Basic
import ExtendibilityPaper.Quantum.MarkovEntropy
import QICLean.Entropy.MarkovChain

/-!
# Endpoint channels preserve quantum Markov states

This proves stability under an arbitrary completely positive trace-preserving
channel on the right endpoint by transporting the Hayashi–HJPW decomposition.
The statement allows singular density matrices and dimension-changing channels.
-/

noncomputable section

open scoped Matrix ComplexOrder
open Matrix Finset

namespace ExtendibilityPaper

variable {dA dB dC dD : ℕ}

/-- Apply a channel to the right endpoint of a right-associated triple. -/
def rightEndpointMap
    (β : Matrix (Fin dC) (Fin dC) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ) :
    Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ →ₗ[ℂ]
      Matrix (Fin dA × Fin dB × Fin dD) (Fin dA × Fin dB × Fin dD) ℂ :=
  Matrix.idTensorMapLM (Matrix.idTensorMapLM β)

@[simp]
theorem rightEndpointMap_apply
    (β : Matrix (Fin dC) (Fin dC) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ)
    (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ)
    (a a' : Fin dA) (b b' : Fin dB) (c c' : Fin dD) :
    rightEndpointMap β ρ (a,b,c) (a',b',c') =
      β (fun x y ↦ ρ (a,b,x) (a',b',y)) c c' := rfl

theorem rightEndpointMap_isKrausCPTP
    (β : Matrix (Fin dC) (Fin dC) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ)
    (hβ : IsKrausCPTP β) :
    IsKrausCPTP (rightEndpointMap (dA := dA) (dB := dB) β) :=
  Matrix.idTensorMapLM_isKrausCPTP (Matrix.idTensorMapLM_isKrausCPTP hβ)

/-- A CPTP map on the right endpoint preserves an HJPW decomposition. -/
theorem exists_quantumMarkovDecomposition_rightEndpointMap
    (β : Matrix (Fin dC) (Fin dC) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ)
    (hβ : IsKrausCPTP β)
    (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ)
    (hMarkov : Nonempty (Entropy.QuantumMarkovDecomposition ρ)) :
    Nonempty (Entropy.QuantumMarkovDecomposition (rightEndpointMap β ρ)) := by
  obtain ⟨H⟩ := hMarkov
  refine ⟨{
    m := H.m
    dL := H.dL
    dR := H.dR
    decompB := H.decompB
    U_B := H.U_B
    p := H.p
    hp_nonneg := H.hp_nonneg
    hp_sum := H.hp_sum
    ρ_left := H.ρ_left
    ρ_right := fun j ↦ Matrix.idTensorMapLM β (H.ρ_right j)
    hρ_left_dm := H.hρ_left_dm
    hρ_right_dm := by
      intro j
      have h := Matrix.idTensorMapLM_isKrausCPTP (δ := Fin (H.dR j)) hβ
      exact ⟨h.map_posSemidef (H.hρ_right_dm j).1,
        (h.trace_map _).trans (H.hρ_right_dm j).2⟩
    h_state := ?_ }⟩
  classical
  ext x y
  rcases x with ⟨a, ⟨⟨j, lr⟩, c⟩⟩
  rcases y with ⟨a', ⟨⟨j', lr'⟩, c'⟩⟩
  rw [HayashiMarkov.blockState_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  change
    (HayashiMarkov.liftB (dA := dA) (dC := dD)
        (H.U_B : Matrix (Fin dB) (Fin dB) ℂ) *
        rightEndpointMap β ρ *
        (HayashiMarkov.liftB (dA := dA) (dC := dD)
          (H.U_B : Matrix (Fin dB) (Fin dB) ℂ))ᴴ)
      (a, H.decompB.symm ⟨j, lr⟩, c) (a', H.decompB.symm ⟨j', lr'⟩, c') = _
  rw [HayashiMarkov.liftB_conj_apply]
  simp only [rightEndpointMap_apply]
  let U := (H.U_B : Matrix (Fin dB) (Fin dB) ℂ)
  let R (b b' : Fin dB) : Matrix (Fin dC) (Fin dC) ℂ :=
    fun x y ↦ ρ (a,b,x) (a',b',y)
  have hstate :
      (∑ b : Fin dB, ∑ b' : Fin dB,
        (U (H.decompB.symm ⟨j,lr⟩) b *
          star (U (H.decompB.symm ⟨j',lr'⟩) b')) • R b b') =
      if h : j = j' then
        ((H.p j : ℂ) * H.ρ_left j (a,lr.1) (a',h ▸ lr'.1)) •
          Matrix.bipartiteBlock (H.ρ_right j) lr.2 (h ▸ lr'.2)
      else 0 := by
    ext x y
    have hx := congrArg
      (fun M ↦ M (a,⟨j,lr⟩,x) (a',⟨j',lr'⟩,y)) H.h_state
    rw [Matrix.reindex_apply, Matrix.submatrix_apply] at hx
    change
      (HayashiMarkov.liftB (dA := dA) (dC := dC) U * ρ *
        (HayashiMarkov.liftB (dA := dA) (dC := dC) U)ᴴ)
        (a,H.decompB.symm ⟨j,lr⟩,x) (a',H.decompB.symm ⟨j',lr'⟩,y) = _ at hx
    rw [HayashiMarkov.liftB_conj_apply, HayashiMarkov.blockState_apply] at hx
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    convert hx using 1
    · apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro b' hb'
      dsimp [R]
      ring
    · split <;> simp_all [Matrix.smul_apply, smul_eq_mul, Matrix.bipartiteBlock_apply]
  have hout := congrArg (fun M ↦ β M c c') hstate
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hout
  convert hout using 1
  · apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro b' hb'
    dsimp [U, R]
    ring
  · split <;> simp_all [Matrix.idTensorMapLM_apply, Matrix.idTensorMap_apply]

/-- Strong-subadditivity equality is preserved by every CPTP map on its
right endpoint. There are no invertibility or faithful-state assumptions. -/
theorem isSSAEquality_rightEndpointMap
    (β : Matrix (Fin dC) (Fin dC) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ)
    (hβ : IsKrausCPTP β)
    (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1)
    (hSSA : IsSSAEquality ρ hρ.1.isHermitian) :
    IsSSAEquality (rightEndpointMap β ρ)
      ((rightEndpointMap_isKrausCPTP β hβ).map_posSemidef hρ.1).isHermitian := by
  apply Entropy.isSSAEquality_of_quantumMarkovDecomposition
  · exact ⟨(rightEndpointMap_isKrausCPTP β hβ).map_posSemidef hρ.1,
      ((rightEndpointMap_isKrausCPTP β hβ).trace_map ρ).trans hρ.2⟩
  · exact exists_quantumMarkovDecomposition_rightEndpointMap β hβ ρ
      (Entropy.exists_quantumMarkovDecomposition_of_ssaEquality ρ hρ hSSA)

/-- Apply a channel to the left endpoint of a right-associated triple. -/
def leftEndpointMap
    (α : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ) :
    Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ →ₗ[ℂ]
      Matrix (Fin dD × Fin dB × Fin dC) (Fin dD × Fin dB × Fin dC) ℂ :=
  Matrix.tensorMapIdLM α

theorem leftEndpointMap_isKrausCPTP
    (α : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ)
    (hα : IsKrausCPTP α) :
    IsKrausCPTP (leftEndpointMap (dB := dB) (dC := dC) α) :=
  Matrix.tensorMapIdLM_isKrausCPTP hα

/-- Reversal converts a right endpoint operation into a left endpoint operation. -/
theorem reverse_rightEndpointMap_reverse
    (α : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ)
    (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ) :
    reverseTripartite (rightEndpointMap α (reverseTripartite ρ)) =
      leftEndpointMap α ρ := rfl

/-- Strong-subadditivity equality is preserved by every CPTP map on its
left endpoint, including channels which enlarge that endpoint. -/
theorem isSSAEquality_leftEndpointMap
    (α : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin dD) (Fin dD) ℂ)
    (hα : IsKrausCPTP α)
    (ρ : Matrix (Fin dA × Fin dB × Fin dC) (Fin dA × Fin dB × Fin dC) ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1)
    (hSSA : IsSSAEquality ρ hρ.1.isHermitian) :
    IsSSAEquality (leftEndpointMap α ρ)
      ((leftEndpointMap_isKrausCPTP α hα).map_posSemidef hρ.1).isHermitian := by
  have hrev : (reverseTripartite ρ).PosSemidef ∧ (reverseTripartite ρ).trace = 1 := by
    constructor
    · exact hρ.1.submatrix (reverseEndpoints (Fin dA) (Fin dB) (Fin dC))
    · exact (Matrix.trace_submatrix_equiv
        (reverseEndpoints (Fin dA) (Fin dB) (Fin dC)) ρ).trans hρ.2
  have h := isSSAEquality_rightEndpointMap α hα (reverseTripartite ρ) hrev
    (isSSAEquality_reverseTripartite ρ hρ.1.isHermitian hSSA)
  have hout := isSSAEquality_reverseTripartite
    (rightEndpointMap α (reverseTripartite ρ))
    ((rightEndpointMap_isKrausCPTP α hα).map_posSemidef hrev.1).isHermitian h
  exact hout

end ExtendibilityPaper
