import ExtendibilityPaper.SectionTen.LocalHamiltonian
import QICLean.Analysis.HermitianIntertwiner

/-! The projector construction in the commuting spherical completion upgrade.
The new cap lives on the union of the old cap and the local terms meeting it.
All tensor identities below allow the other terms to straddle this union. -/

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
namespace ExtendibilityPaper.SectionTen

variable {A C I J : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- The projection onto the simultaneous fixed space of a finite family. -/
def jointProjection [Fintype I] (Q : I → Operator C) (hp : ∀ i, IsStarProjection (Q i)) :
    Operator C :=
  1 - (posSemidef_sum Finset.univ fun i _ => LocalHamiltonian.penalty_positive (hp i)).supportProj

theorem jointProjection_isProjection [Fintype I] (Q : I → Operator C)
    (hp : ∀ i, IsStarProjection (Q i)) : IsStarProjection (jointProjection Q hp) := by
  let h := posSemidef_sum Finset.univ fun i _ => LocalHamiltonian.penalty_positive (hp i)
  exact isStarProjection_iff'.mpr ⟨h.isHermitian.one_sub_supportProj_idem,
    h.isHermitian.one_sub_supportProj_isHermitian.eq⟩

theorem jointProjection_fixes_iff [Fintype I] (Q : I → Operator C)
    (hp : ∀ i, IsStarProjection (Q i)) (X : Operator C) :
    jointProjection Q hp * X = X ↔ ∀ i, Q i * X = X := by
  let D := ∑ i, (1 - Q i)
  have hd : D.PosSemidef :=
    posSemidef_sum Finset.univ fun i _ => LocalHamiltonian.penalty_positive (hp i)
  have hk : D * jointProjection Q hp = 0 := by
    change D * (1 - hd.supportProj) = 0
    rw [mul_sub, mul_one, hd.mul_supportProj_self, sub_self]
  constructor
  · intro he i
    have hDX : D * X = 0 := by
      calc
        D * X = D * (jointProjection Q hp * X) := by rw [he]
        _ = 0 := by rw [← Matrix.mul_assoc, hk, zero_mul]
    have hzero : (1 - Q i) * X = 0 := by
      rw [Matrix.ext_iff_mulVec]
      intro v
      rw [zero_mulVec, ← mulVec_mulVec]
      apply Matrix.PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero
        (fun j => LocalHamiltonian.penalty_positive (hp j)) _ i
      rw [mulVec_mulVec, show (∑ j, (1 - Q j)) * X = 0 from hDX, zero_mulVec]
    exact (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using hzero)).symm
  · intro he
    have hDX : D * X = 0 := by
      simp only [D, Matrix.sum_mul, sub_mul, one_mul, he, sub_self, Finset.sum_const_zero]
    change (1 - hd.isHermitian.supportProj) * X = X
    rw [sub_mul, one_mul, ← hd.supportInv_mul_self, Matrix.mul_assoc, hDX, mul_zero, sub_zero]

theorem commute_jointProjection [Fintype I] (Q : I → Operator C)
    (hp : ∀ i, IsStarProjection (Q i)) (T : Operator C) (hc : ∀ i, Commute T (Q i)) :
    Commute T (jointProjection Q hp) := by
  let D := ∑ i, (1 - Q i)
  have hd : D.PosSemidef :=
    posSemidef_sum Finset.univ fun i _ => LocalHamiltonian.penalty_positive (hp i)
  have hTD : Commute T D := Commute.sum_right _ _ _ fun i _ => (Commute.one_right T).sub_right (hc i)
  change Commute T (1 - hd.isHermitian.supportProj)
  rw [← hd.supportInv_mul_self]
  exact (Commute.one_right T).sub_right ((hd.commute_supportInv T hTD).mul_right hTD)

private theorem block_left (P : Operator C) (X : Operator (A × C)) (a b : A) :
    bipartiteBlock (((1 : Operator A) ⊗ₖ P) * X) a b = P * bipartiteBlock X a b := by
  ext i j
  simp [bipartiteBlock_apply, mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

private theorem block_right (P : Operator C) (X : Operator (A × C)) (a b : A) :
    bipartiteBlock (X * ((1 : Operator A) ⊗ₖ P)) a b = bipartiteBlock X a b * P := by
  ext i j
  simp [bipartiteBlock_apply, mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

private theorem fixed_embedded_iff (P : Operator C) (X : Operator (A × C)) :
    ((1 : Operator A) ⊗ₖ P) * X = X ↔
      ∀ a b, P * bipartiteBlock X a b = bipartiteBlock X a b := by
  constructor
  · intro h a b
    rw [← block_left, h]
  · intro h
    ext ⟨a,i⟩ ⟨b,j⟩
    exact congrFun (congrFun ((block_left P X a b).trans (h a b)) i) j

private theorem commute_embedded_iff (P : Operator C) (X : Operator (A × C)) :
    Commute X ((1 : Operator A) ⊗ₖ P) ↔ ∀ a b, Commute (bipartiteBlock X a b) P := by
  constructor
  · intro h a b
    change _ * _ = _ * _
    rw [← block_right, ← block_left, h.eq]
  · intro h
    ext ⟨a,i⟩ ⟨b,j⟩
    exact congrFun (congrFun ((block_right P X a b).trans
      ((h a b).eq.trans (block_left P X a b).symm)) i) j

/-- Finite tensor form of the upgrade in `prop:spherical_completion_commuting_upgrade`.
`Q none` is the old cap and `Q (some i)` are the terms meeting it. Their supports
are inside the enlarged collar `C`. Every remaining term `T j` commutes with
these operators. The single new projector on `C` commutes with all original
terms and preserves their simultaneous fixed space with the old cap. -/
theorem commuting_completion_upgrade [Fintype I] (Q : Option I → Operator C)
    (hp : ∀ i, IsStarProjection (Q i)) (T : J → Operator (A × C))
    (hc : ∀ j i, Commute (T j) ((1 : Operator A) ⊗ₖ Q i)) :
    ∃ R : Operator C, IsStarProjection R ∧
      (∀ i : I, Commute (Q (some i)) R) ∧
      (∀ j, Commute (T j) ((1 : Operator A) ⊗ₖ R)) ∧
      (∀ X : Operator (A × C), ((1 : Operator A) ⊗ₖ R) * X = X ↔
        ∀ i, ((1 : Operator A) ⊗ₖ Q i) * X = X) := by
  let R := jointProjection Q hp
  have hR := jointProjection_isProjection Q hp
  have hfix := (jointProjection_fixes_iff Q hp R).mp (isStarProjection_iff'.mp hR).1
  refine ⟨R, hR, ?_, ?_, ?_⟩
  · intro i
    have h := congrArg Matrix.conjTranspose (hfix (some i))
    have hRherm : R.conjTranspose = R := (isStarProjection_iff'.mp hR).2
    have hQherm : (Q (some i)).conjTranspose = Q (some i) := (isStarProjection_iff'.mp (hp _)).2
    have hr : R * Q (some i) = R := by
      simpa only [conjTranspose_mul, hRherm, hQherm] using h
    exact (hfix _).trans hr.symm
  · intro j
    apply (commute_embedded_iff _ _).mpr
    intro a b
    exact commute_jointProjection Q hp _ fun i => (commute_embedded_iff _ _).mp (hc j i) a b
  · intro X
    constructor
    · intro h i
      apply (fixed_embedded_iff _ _).mpr
      intro a b
      exact (jointProjection_fixes_iff Q hp _).mp ((fixed_embedded_iff _ _).mp h a b) i
    · intro h
      apply (fixed_embedded_iff _ _).mpr
      intro a b
      exact (jointProjection_fixes_iff Q hp _).mpr fun i => (fixed_embedded_iff _ _).mp (h i) a b

end ExtendibilityPaper.SectionTen
