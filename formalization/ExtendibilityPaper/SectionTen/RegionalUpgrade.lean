import ExtendibilityPaper.SectionTen.SiteObservables
import ExtendibilityPaper.SectionTen.CommutingCompletion

/-! The commuting spherical completion upgrade for the actual site-indexed
Hamiltonian. The new boundary term acts only on the enlarged collar. -/

noncomputable section
open Matrix
open scoped ComplexOrder
namespace ExtendibilityPaper.SectionTen
open FiniteSystem

private theorem jointProjection_map {C T I : Type*} [Fintype C] [DecidableEq C]
    [Fintype T] [DecidableEq T] [Fintype I] (E : Operator C →⋆ₐ[ℂ] Operator T)
    (P : I → Operator C) (hp : ∀ i, IsStarProjection (P i)) :
    E (jointProjection P hp) = jointProjection (fun i => E (P i)) (fun i => (hp i).map E) := by
  let D := ∑ i, (1 - P i)
  have hd : D.PosSemidef := posSemidef_sum Finset.univ fun i _ => LocalHamiltonian.penalty_positive (hp i)
  let R := jointProjection P hp
  let J := jointProjection (fun i => E (P i)) (fun i => (hp i).map E)
  have hr := jointProjection_isProjection P hp
  have hj := jointProjection_isProjection (fun i => E (P i)) (fun i => (hp i).map E)
  have hP := (jointProjection_fixes_iff P hp R).mp (isStarProjection_iff'.mp hr).1
  have hQ := (jointProjection_fixes_iff (fun i => E (P i)) _ J).mp (isStarProjection_iff'.mp hj).1
  have hJR : J * E R = E R := by
    apply (jointProjection_fixes_iff (fun i => E (P i)) _ _).mpr
    intro i
    rw [← map_mul, hP i]
  have hDJ : E D * J = 0 := by
    simp only [D, map_sum, map_sub, map_one, Matrix.sum_mul, sub_mul, one_mul, hQ, sub_self, Finset.sum_const_zero]
  have hRJ : E R * J = J := by
    change E (1 - hd.isHermitian.supportProj) * J = J
    rw [← hd.supportInv_mul_self, map_sub, map_one, map_mul, sub_mul, one_mul,
      Matrix.mul_assoc, hDJ, mul_zero, sub_zero]
  have hRherm : (E R).conjTranspose = E R := (isStarProjection_iff'.mp (hr.map E)).2
  have hJherm : J.conjTranspose = J := (isStarProjection_iff'.mp hj).2
  have hJR' : J * E R = J := by
    simpa only [conjTranspose_mul, hRherm, hJherm] using congrArg Matrix.conjTranspose hRJ
  exact hJR.symm.trans hJR'

variable {Ω ι : Type*} [DecidableEq Ω] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι)

namespace LocalHamiltonian

/-- The added cap commutes with every original local term and the originals
commute with one another. -/
def SphericalCompletion.IsCommuting {A B V : Finset Ω} (c : K.SphericalCompletion A B V) : Prop :=
  (K.addCap A (B ∪ V) c.cap c.cap_projection).CommutingOn (B ∪ A)

/-- Proposition `prop:spherical_completion_commuting_upgrade`. The range
bound is expressed by its exact support consequence: every original term
meeting `V` lies inside the enlarged collar `U`. The cap is computed in
that collar and the old and new joint ground-state spaces are equal. -/
theorem upgrade_spherical_completion [Fintype ι] {A B V U : Finset Ω}
    (c : K.SphericalCompletion A B V) (hK : K.CommutingOn A) (hVU : V ⊆ U) (hUA : U ⊆ A)
    (hrange : ∀ i, K.support i ⊆ A → K.Q i ≠ 1 → ¬ Disjoint (K.support i) V → K.support i ⊆ U) :
    ∃ c' : K.SphericalCompletion A B U, c'.IsCommuting K ∧
      ∀ (W : Finset Ω), B ∪ U ⊆ W → ∀ ρ : QState (Basis H W),
        (K.addCap A (B ∪ U) c'.cap c'.cap_projection).ZeroEnergy ρ ↔
          (K.addCap A (B ∪ V) c.cap c.cap_projection).ZeroEnergy ρ := by
  let Active := {i : ι // K.support i ⊆ A ∧ K.Q i ≠ 1 ∧ ¬ Disjoint (K.support i) V}
  letI : Fintype Active := Fintype.ofFinite _
  let oldNew : B ∪ V ⊆ B ∪ U := Finset.union_subset_union (Finset.Subset.refl B) hVU
  let newAll : B ∪ U ⊆ B ∪ A := Finset.union_subset_union (Finset.Subset.refl B) hUA
  let phys : A ⊆ B ∪ A := Finset.subset_union_right
  let inside (i : Active) : K.support i.val ⊆ B ∪ U :=
    (hrange i.val i.property.1 i.property.2.1 i.property.2.2).trans Finset.subset_union_right
  let P : Option Active → Operator (Basis H (B ∪ U))
    | none => embedObservable oldNew c.cap
    | some i => embedObservable (inside i) (K.Q i.val)
  have hp : ∀ i, IsStarProjection (P i)
    | none => c.cap_projection.map _
    | some i => (K.projection i.val).map _
  let R := jointProjection P hp
  have hR := jointProjection_isProjection P hp
  have hfixed (W : Finset Ω) (hW : B ∪ U ⊆ W) (ρ : QState (Basis H W)) :
      (K.addCap A (B ∪ U) R hR).ZeroEnergy ρ ↔ (K.addCap A (B ∪ V) c.cap c.cap_projection).ZeroEnergy ρ := by
    constructor
    · intro hn j hj
      cases j with
      | some i => exact hn (some i) hj
      | none =>
        have hRρ := hn none hW
        change R * (restrictState hW ρ).val = (restrictState hW ρ).val at hRρ
        have hc := (jointProjection_fixes_iff P hp _).mp hRρ none
        have hh := (embedObservable_fixes_iff oldNew c.cap c.cap_projection _).mp hc
        rw [restrictState_trans hW oldNew ρ] at hh
        exact hh
    · intro ho j hj
      cases j with
      | some i => exact ho (some i) hj
      | none =>
        change R * (restrictState hW ρ).val = (restrictState hW ρ).val
        apply (jointProjection_fixes_iff P hp _).mpr
        rintro (_ | i)
        · apply (embedObservable_fixes_iff oldNew c.cap c.cap_projection _).mpr
          rw [restrictState_trans hW oldNew ρ]
          exact ho none (oldNew.trans hW)
        · apply (embedObservable_fixes_iff (inside i) (K.Q i.val) (K.projection i.val) _).mpr
          rw [restrictState_trans hW (inside i) ρ]
          exact ho (some ⟨i.val, i.property.1⟩) ((inside i).trans hW)
  let c' : K.SphericalCompletion A B U := ⟨c.disjoint, hUA, R, hR, by
    obtain ⟨ρ, hz, hu⟩ := c.unique_ground
    exact ⟨ρ, (hfixed _ newAll ρ).mpr hz, fun τ hτ => hu τ ((hfixed _ newAll τ).mp hτ)⟩⟩
  have physical (i : ι) (hi : K.support i ⊆ A) (j : ι) (hj : K.support j ⊆ A) :
      Commute (embedObservable (hi.trans phys) (K.Q i)) (embedObservable (hj.trans phys) (K.Q j)) := by
    rw [← embedObservable_trans hi phys, ← embedObservable_trans hj phys]
    exact (hK i hi j hj).map _
  have commutes (i : ι) (hi : K.support i ⊆ A) :
      Commute (embedObservable (hi.trans phys) (K.Q i)) (embedObservable newAll R) := by
    by_cases hone : K.Q i = 1
    · rw [hone, map_one]; exact Commute.one_left _
    by_cases hsep : Disjoint (K.support i) V
    · change Commute _ (embedObservable newAll (jointProjection P hp))
      rw [jointProjection_map]
      apply commute_jointProjection
      rintro (_ | j)
      · change Commute _ (embedObservable newAll (embedObservable oldNew c.cap))
        rw [embedObservable_trans]
        exact embedObservable_commute_disjoint _ _
          (Finset.disjoint_union_right.mpr ⟨c.disjoint.symm.mono_left hi, hsep⟩) _ _
      · change Commute _ (embedObservable newAll (embedObservable (inside j) (K.Q j.val)))
        rw [embedObservable_trans]
        exact physical i hi j.val j.property.1
    · let j : Active := ⟨i, hi, hone, hsep⟩
      have h1 := (jointProjection_fixes_iff P hp R).mp (isStarProjection_iff'.mp hR).1 (some j)
      have hPH : (P (some j)).conjTranspose = P (some j) := (isStarProjection_iff'.mp (hp (some j))).2
      have hRH : R.conjTranspose = R := (isStarProjection_iff'.mp hR).2
      have h2 : R * P (some j) = R := by
        simpa only [conjTranspose_mul, hPH, hRH] using congrArg Matrix.conjTranspose h1
      have hcomm : Commute (P (some j)) R := h1.trans h2.symm
      have result := hcomm.map (embedObservable newAll)
      change Commute (embedObservable newAll (embedObservable (inside j) (K.Q i))) _ at result
      rwa [embedObservable_trans] at result
  refine ⟨c', ?_, hfixed⟩
  rintro (_ | i) _ (_ | j) _
  · exact Commute.refl _
  · exact (commutes j.val j.property).symm
  · exact commutes i.val i.property
  · exact physical i.val i.property j.val j.property

end LocalHamiltonian
end ExtendibilityPaper.SectionTen
