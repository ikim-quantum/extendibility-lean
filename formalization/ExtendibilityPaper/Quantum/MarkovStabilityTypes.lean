import ExtendibilityPaper.Quantum.MarkovStability

/-!
# Quantum Markov states on arbitrary finite tensor factors

QICLean states its entropy and SSA theorems for `Fin` tensor factors. This file
uses an explicit bijection to those bases, and transports its proven endpoint
stability theorem back to arbitrary finite types. Composite endpoints such as
`C × D` therefore require no dimension assumptions or additional axioms.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ExtendibilityPaper

variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Canonical finite bases for three independent tensor factors. -/
def tripartiteFiniteBasis (A B C : Type*) [Fintype A] [Fintype B] [Fintype C] :
    (Fin (Fintype.card A) × Fin (Fintype.card B) × Fin (Fintype.card C)) ≃
      (A × B × C) :=
  (Fintype.equivFin A).symm.prodCongr
    ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm)

/-- The same operator in the canonical finite bases of its three factors. -/
def encodeTripartite (ρ : Operator (A × B × C)) :
    Operator (Fin (Fintype.card A) × Fin (Fintype.card B) × Fin (Fintype.card C)) :=
  ρ.submatrix (tripartiteFiniteBasis A B C) (tripartiteFiniteBasis A B C)

/-- Equality in strong subadditivity, allowing arbitrary finite factor types.
This is exactly QICLean's entropy equality after bijective basis relabeling. -/
def IsMarkov (ρ : Operator (A × B × C)) (hρ : ρ.IsHermitian) : Prop :=
  IsSSAEquality (encodeTripartite ρ) (hρ.submatrix (tripartiteFiniteBasis A B C))

/-- Encoding preserves the density matrix conditions. -/
theorem encodeTripartite_density (ρ : Operator (A × B × C))
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1) :
    (encodeTripartite ρ).PosSemidef ∧ (encodeTripartite ρ).trace = 1 :=
  ⟨hρ.1.submatrix _, (Matrix.trace_submatrix_equiv _ ρ).trans hρ.2⟩

/-- A channel expressed in canonical finite input and output bases. -/
def encodeFiniteMap (β : Operator C →ₗ[ℂ] Operator D) :
    Operator (Fin (Fintype.card C)) →ₗ[ℂ] Operator (Fin (Fintype.card D)) :=
  Matrix.equivReindexMap (Fintype.equivFin D) ∘ₗ β ∘ₗ
    Matrix.equivReindexMap (Fintype.equivFin C).symm

@[simp]
theorem encodeFiniteMap_apply (β : Operator C →ₗ[ℂ] Operator D)
    (X : Operator (Fin (Fintype.card C))) (i j : Fin (Fintype.card D)) :
    encodeFiniteMap β X i j =
      β (X.submatrix (Fintype.equivFin C) (Fintype.equivFin C))
        ((Fintype.equivFin D).symm i) ((Fintype.equivFin D).symm j) := rfl

theorem encodeFiniteMap_isKrausCPTP (β : Operator C →ₗ[ℂ] Operator D)
    (hβ : IsKrausCPTP β) : IsKrausCPTP (encodeFiniteMap β) :=
  isKrausCPTP_comp
    (isKrausCPTP_comp (Matrix.equivReindexMap_isKrausCPTP (Fintype.equivFin C).symm) hβ)
    (Matrix.equivReindexMap_isKrausCPTP (Fintype.equivFin D))

/-- Apply a channel to the right endpoint, with arbitrary finite factor types. -/
def rightEndpointMapTypes (β : Operator C →ₗ[ℂ] Operator D) :
    Operator (A × B × C) →ₗ[ℂ] Operator (A × B × D) :=
  Matrix.idTensorMapLM (Matrix.idTensorMapLM β)

theorem rightEndpointMapTypes_isKrausCPTP (β : Operator C →ₗ[ℂ] Operator D)
    (hβ : IsKrausCPTP β) :
    IsKrausCPTP (rightEndpointMapTypes (A := A) (B := B) β) :=
  Matrix.idTensorMapLM_isKrausCPTP (Matrix.idTensorMapLM_isKrausCPTP hβ)

/-- Encoding commutes with an endpoint channel. -/
theorem encodeTripartite_rightEndpointMapTypes
    (β : Operator C →ₗ[ℂ] Operator D) (ρ : Operator (A × B × C)) :
    encodeTripartite (rightEndpointMapTypes β ρ) =
      rightEndpointMap (encodeFiniteMap β) (encodeTripartite ρ) := by
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  simp [encodeTripartite, tripartiteFiniteBasis, rightEndpointMapTypes,
    rightEndpointMap, Matrix.idTensorMapLM_apply, Matrix.idTensorMap_apply,
    encodeFiniteMap, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.bipartiteBlock]
  apply congrArg (fun X : Operator C ↦ β X
    ((Fintype.equivFin D).symm c) ((Fintype.equivFin D).symm c'))
  ext x y
  change ρ ((Fintype.equivFin A).symm a, (Fintype.equivFin B).symm b, x)
      ((Fintype.equivFin A).symm a', (Fintype.equivFin B).symm b', y) =
    ρ ((Fintype.equivFin A).symm a, (Fintype.equivFin B).symm b,
        (Fintype.equivFin C).symm (Fintype.equivFin C x))
      ((Fintype.equivFin A).symm a', (Fintype.equivFin B).symm b',
        (Fintype.equivFin C).symm (Fintype.equivFin C y))
  simp only [Equiv.symm_apply_apply]

/-- Every channel on the right endpoint preserves equality in SSA. -/
theorem isMarkov_rightEndpointMap (β : Operator C →ₗ[ℂ] Operator D)
    (hβ : IsKrausCPTP β) (ρ : Operator (A × B × C))
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (hM : IsMarkov ρ hρ.1.isHermitian) :
    IsMarkov (rightEndpointMapTypes β ρ)
      ((rightEndpointMapTypes_isKrausCPTP β hβ).map_posSemidef hρ.1).isHermitian := by
  have h := isSSAEquality_rightEndpointMap (encodeFiniteMap β)
    (encodeFiniteMap_isKrausCPTP β hβ) (encodeTripartite ρ)
    (encodeTripartite_density ρ hρ) hM
  unfold IsMarkov
  simpa only [encodeTripartite_rightEndpointMapTypes] using h

/-- Apply a channel to the left endpoint, with arbitrary finite factor types. -/
def leftEndpointMapTypes (α : Operator A →ₗ[ℂ] Operator D) :
    Operator (A × B × C) →ₗ[ℂ] Operator (D × B × C) :=
  Matrix.tensorMapIdLM α

theorem leftEndpointMapTypes_isKrausCPTP (α : Operator A →ₗ[ℂ] Operator D)
    (hα : IsKrausCPTP α) :
    IsKrausCPTP (leftEndpointMapTypes (B := B) (C := C) α) :=
  Matrix.tensorMapIdLM_isKrausCPTP hα

/-- Encoding commutes with an endpoint channel. -/
theorem encodeTripartite_leftEndpointMapTypes
    (α : Operator A →ₗ[ℂ] Operator D) (ρ : Operator (A × B × C)) :
    encodeTripartite (leftEndpointMapTypes α ρ) =
      leftEndpointMap (encodeFiniteMap α) (encodeTripartite ρ) := by
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  simp [encodeTripartite, tripartiteFiniteBasis, leftEndpointMapTypes,
    leftEndpointMap, Matrix.tensorMapIdLM_apply, Matrix.tensorMapId_apply,
    encodeFiniteMap, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  apply congrArg (fun X : Operator A ↦ α X
    ((Fintype.equivFin D).symm a) ((Fintype.equivFin D).symm a'))
  ext x y
  change ρ (x, (Fintype.equivFin B).symm b, (Fintype.equivFin C).symm c)
      (y, (Fintype.equivFin B).symm b', (Fintype.equivFin C).symm c') =
    ρ ((Fintype.equivFin A).symm (Fintype.equivFin A x),
        (Fintype.equivFin B).symm b, (Fintype.equivFin C).symm c)
      ((Fintype.equivFin A).symm (Fintype.equivFin A y),
        (Fintype.equivFin B).symm b', (Fintype.equivFin C).symm c')
  simp only [Equiv.symm_apply_apply]

/-- Every channel on the left endpoint preserves equality in SSA. -/
theorem isMarkov_leftEndpointMap (α : Operator A →ₗ[ℂ] Operator D)
    (hα : IsKrausCPTP α) (ρ : Operator (A × B × C))
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (hM : IsMarkov ρ hρ.1.isHermitian) :
    IsMarkov (leftEndpointMapTypes α ρ)
      ((leftEndpointMapTypes_isKrausCPTP α hα).map_posSemidef hρ.1).isHermitian := by
  have h := isSSAEquality_leftEndpointMap (encodeFiniteMap α)
    (encodeFiniteMap_isKrausCPTP α hα) (encodeTripartite ρ)
    (encodeTripartite_density ρ hρ) hM
  unfold IsMarkov
  simpa only [encodeTripartite_leftEndpointMapTypes] using h

/-- The generic predicate agrees with QICLean on its original finite bases. -/
theorem isMarkov_of_isSSAEquality {dA dB dC : ℕ}
    (ρ : Operator (Fin dA × Fin dB × Fin dC)) (hρ : ρ.IsHermitian)
    (h : IsSSAEquality ρ hρ) : IsMarkov ρ hρ :=
  isSSAEquality_submatrix_prodEquiv ρ hρ
    (Fintype.equivFin (Fin dA)).symm (Fintype.equivFin (Fin dB)).symm
    (Fintype.equivFin (Fin dC)).symm h

/-- Markov equality is unchanged by equality of the underlying operators. -/
theorem isMarkov_congr {ρ σ : Operator (A × B × C)} (h : ρ = σ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    IsMarkov ρ hρ ↔ IsMarkov σ hσ := by
  subst σ
  rfl

/-- On `Fin` factors the encoded predicate is equivalent to the original SSA equality. -/
theorem isSSAEquality_of_isMarkov {dA dB dC : ℕ}
    (ρ : Operator (Fin dA × Fin dB × Fin dC)) (hρ : ρ.IsHermitian)
    (h : IsMarkov ρ hρ) : IsSSAEquality ρ hρ := by
  have h' := isSSAEquality_submatrix_prodEquiv (encodeTripartite ρ)
    (hρ.submatrix (tripartiteFiniteBasis _ _ _))
    (Fintype.equivFin (Fin dA)) (Fintype.equivFin (Fin dB))
    (Fintype.equivFin (Fin dC)) h
  let e := (Fintype.equivFin (Fin dA)).prodCongr
    ((Fintype.equivFin (Fin dB)).prodCongr (Fintype.equivFin (Fin dC)))
  have he : (encodeTripartite ρ).submatrix e e = ρ := by
    ext ⟨a,b,c⟩ ⟨a',b',c'⟩
    simp [e, encodeTripartite, tripartiteFiniteBasis, Matrix.submatrix_apply]
  change IsSSAEquality ((encodeTripartite ρ).submatrix e e) _ at h'
  simpa only [he] using h'

theorem isMarkov_iff_isSSAEquality {dA dB dC : ℕ}
    (ρ : Operator (Fin dA × Fin dB × Fin dC)) (hρ : ρ.IsHermitian) :
    IsMarkov ρ hρ ↔ IsSSAEquality ρ hρ :=
  ⟨isSSAEquality_of_isMarkov ρ hρ, isMarkov_of_isSSAEquality ρ hρ⟩

/-- Reverse the endpoint systems while retaining the conditioning system. -/
def reverseTripartiteTypes (ρ : Operator (A × B × C)) : Operator (C × B × A) :=
  ρ.submatrix (reverseEndpoints A B C) (reverseEndpoints A B C)

@[simp]
theorem reverseTripartiteTypes_reverseTripartiteTypes (ρ : Operator (A × B × C)) :
    reverseTripartiteTypes (reverseTripartiteTypes ρ) = ρ := rfl

/-- Reversal of endpoint labels preserves Markov equality for arbitrary finite types. -/
theorem isMarkov_reverseTripartiteTypes (ρ : Operator (A × B × C))
    (hρ : ρ.IsHermitian) (hM : IsMarkov ρ hρ) :
    IsMarkov (reverseTripartiteTypes ρ) (hρ.submatrix (reverseEndpoints A B C)) := by
  have h := isSSAEquality_reverseTripartite (encodeTripartite ρ)
    (hρ.submatrix (tripartiteFiniteBasis A B C)) hM
  exact h

end ExtendibilityPaper
