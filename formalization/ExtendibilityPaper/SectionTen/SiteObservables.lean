import ExtendibilityPaper.SectionTen.SphericalCompletion
import QICLean.Analysis.CfcConjugation

/-! Identity extension of a local observable, its trace-pairing relation
to partial trace, and exact commutation on disjoint supports. -/

noncomputable section
open Matrix
open scoped ComplexOrder Kronecker
namespace ExtendibilityPaper.SectionTen
open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {S T U V W : Finset Ω}

/-- Extend an observable on `S` by identity to `T`. -/
def embedObservable (h : S ⊆ T) : Operator (Basis H S) →⋆ₐ[ℂ] Operator (Basis H T) :=
  (reindexStarAlgHom (split (H := H) h).symm).comp leftKroneckerEmbed

private theorem reindex_trace_pair {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] (e : M ≃ N) (P : Operator N) (X : Operator M) :
    ((reindexStarAlgHom e.symm P) * X).trace = (P * (reindexStarAlgHom e X)).trace := by
  have hX : ((X.submatrix e.symm e.symm).submatrix e e) = X := by ext; simp
  calc
    _ = (P.submatrix e e * ((X.submatrix e.symm e.symm).submatrix e e)).trace := by rw [hX]; rfl
    _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.trace_submatrix_equiv]; rfl

theorem embedObservable_eq_adjoint (h : S ⊆ T) (P : Operator (Basis H S)) :
    embedObservable h P = traceAdjointMap (restriction h).toLinearMap P := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [trace_traceAdjointMap_mul]
  change ((reindexStarAlgHom (split h).symm (leftKroneckerEmbed P)) * X).trace = _
  rw [reindex_trace_pair, trace_leftKroneckerEmbed_mul]
  rfl

theorem embedObservable_trans (hUT : U ⊆ T) (hTW : T ⊆ W) (P : Operator (Basis H U)) :
    embedObservable hTW (embedObservable hUT P) = embedObservable (hUT.trans hTW) P := by
  simp only [embedObservable_eq_adjoint, ← restriction_comp_linearMap hTW hUT, traceAdjointMap_comp,
    LinearMap.comp_apply]

theorem embedObservable_fixes_iff (h : S ⊆ W) (P : Operator (Basis H S))
    (hp : IsStarProjection P) (ρ : QState (Basis H W)) :
    embedObservable h P * ρ.val = ρ.val ↔ P * (restrictState h ρ).val = (restrictState h ρ).val := by
  have he : energy (1 - embedObservable h P) ρ = energy (1 - P) (restrictState h ρ) := by
    rw [← map_one (embedObservable (H := H) h), ← map_sub, embedObservable_eq_adjoint]
    exact congrArg Complex.re (trace_traceAdjointMap_mul _ _ _)
  have h1 := energy_zero_iff_mul_zero _ (LocalHamiltonian.penalty_positive (hp.map (embedObservable h))) ρ
  have h2 := energy_zero_iff_mul_zero _ (LocalHamiltonian.penalty_positive hp) (restrictState h ρ)
  rw [he] at h1
  simpa only [sub_mul, one_mul, sub_eq_zero, eq_comm (a := ρ.val),
    eq_comm (a := (restrictState h ρ).val)] using h1.symm.trans h2

theorem embed_union_left (hd : Disjoint U V) (P : Operator (Basis H U)) :
    embedObservable (H := H) (Finset.subset_union_left : U ⊆ U ∪ V) P =
      reindexStarAlgHom (unionSplit hd).symm (leftKroneckerEmbed P) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [embedObservable_eq_adjoint, trace_traceAdjointMap_mul, restriction_union_left hd,
    reindex_trace_pair, trace_leftKroneckerEmbed_mul]
  rfl

theorem embed_union_right (hd : Disjoint U V) (P : Operator (Basis H V)) :
    embedObservable (H := H) (Finset.subset_union_right : V ⊆ U ∪ V) P =
      reindexStarAlgHom (unionSplit hd).symm (rightKroneckerEmbed P) := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [embedObservable_eq_adjoint, trace_traceAdjointMap_mul, restriction_union_right hd,
    reindex_trace_pair, trace_rightKroneckerEmbed_mul]
  rfl

theorem embedObservable_commute_disjoint (hU : U ⊆ W) (hV : V ⊆ W) (hd : Disjoint U V)
    (P : Operator (Basis H U)) (Q : Operator (Basis H V)) :
    Commute (embedObservable hU P) (embedObservable hV Q) := by
  have hUV : U ∪ V ⊆ W := Finset.union_subset hU hV
  rw [← embedObservable_trans Finset.subset_union_left hUV P,
    ← embedObservable_trans Finset.subset_union_right hUV Q, embed_union_left hd, embed_union_right hd]
  apply Commute.map
  apply Commute.map
  change (P ⊗ₖ (1 : Operator (Basis H V))) * ((1 : Operator (Basis H U)) ⊗ₖ Q) =
    ((1 : Operator (Basis H U)) ⊗ₖ Q) * (P ⊗ₖ (1 : Operator (Basis H V)))
  simp [← Matrix.mul_kronecker_mul]

namespace LocalHamiltonian
variable {ι : Type*} (K : LocalHamiltonian H ι)

/-- All interaction projectors inside the window commute as physical
operators on its whole tensor product. -/
def CommutingOn (A : Finset Ω) : Prop :=
  ∀ i (hi : K.support i ⊆ A) j (hj : K.support j ⊆ A),
    Commute (embedObservable hi (K.Q i)) (embedObservable hj (K.Q j))

end LocalHamiltonian
end ExtendibilityPaper.SectionTen
