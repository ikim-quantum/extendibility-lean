import ExtendibilityPaper.Quantum.FiniteSystem

/-! Explicit tensor factorizations of disjoint finite regions. -/

noncomputable section
open scoped BigOperators
open Matrix

namespace ExtendibilityPaper.FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {s t : Finset Ω}

/-- Tensor-factor separation for two disjoint finite regions. -/
def unionSplit (h : Disjoint s t) : Basis H (s ∪ t) ≃ Basis H s × Basis H t where
  toFun x := (fun i => x ⟨i.val, Finset.mem_union_left t i.property⟩,
    fun i => x ⟨i.val, Finset.mem_union_right s i.property⟩)
  invFun p := fun i => if hi : i.val ∈ s then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
  left_inv x := by
    funext i
    dsimp only
    split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      have hi : i.val ∉ s := fun his => Finset.disjoint_left.mp h his i.property
      simp [hi]

/-- Identify the complementary coordinates with the other disjoint region. -/
def unionDiscard (h : Disjoint s t) : Basis H ((s ∪ t) \ s) ≃ Basis H t where
  toFun z := fun i => z ⟨i.val, Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_right s i.property,
      fun his => Finset.disjoint_left.mp h his i.property⟩⟩
  invFun z := fun i => z ⟨i.val,
    (Finset.mem_union.mp (Finset.mem_sdiff.mp i.property).1).resolve_left
      (Finset.mem_sdiff.mp i.property).2⟩
  left_inv _z := rfl
  right_inv _z := rfl

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem unionSplit_symm (h : Disjoint s t) (x : Basis H s) (z : Basis H t) :
    (unionSplit h).symm (x, z) =
      paste Finset.subset_union_left x ((unionDiscard h).symm z) := by
  funext i
  by_cases hi : i.val ∈ s <;> simp [unionSplit, paste, unionDiscard, hi]

/-- The first physical marginal is the first tensor-factor partial trace. -/
theorem restriction_union_left (h : Disjoint s t) (X : Operator (Basis H (s ∪ t))) :
    (restriction Finset.subset_union_left).toLinearMap X =
      partialTraceRight ((QChannel.reindex (unionSplit h)).toLinearMap X) := by
  ext x y
  simp only [restriction_apply, partialTraceRight]
  change (∑ z, X (paste _ x z) (paste _ y z)) =
    ∑ z : Basis H t, X ((unionSplit h).symm (x, z)) ((unionSplit h).symm (y, z))
  simp_rw [unionSplit_symm]
  exact (Equiv.sum_comp (unionDiscard (H := H) h).symm
    (fun z => X (paste Finset.subset_union_left x z)
      (paste Finset.subset_union_left y z))).symm

/-- Identify the coordinates discarded by the second marginal with the first region. -/
def unionDiscardRight (h : Disjoint s t) : Basis H ((s ∪ t) \ t) ≃ Basis H s where
  toFun z := fun i => z ⟨i.val, Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_left t i.property,
      fun hit => Finset.disjoint_left.mp h i.property hit⟩⟩
  invFun z := fun i => z ⟨i.val,
    (Finset.mem_union.mp (Finset.mem_sdiff.mp i.property).1).resolve_right
      (Finset.mem_sdiff.mp i.property).2⟩
  left_inv _z := rfl
  right_inv _z := rfl

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
theorem unionSplit_symm_right (h : Disjoint s t) (x : Basis H s) (z : Basis H t) :
    (unionSplit h).symm (x, z) =
      paste Finset.subset_union_right z ((unionDiscardRight h).symm x) := by
  funext i
  by_cases his : i.val ∈ s
  · have hit : i.val ∉ t := fun hit => Finset.disjoint_left.mp h his hit
    simp [unionSplit, paste, unionDiscardRight, his, hit]
  · have hit : i.val ∈ t := (Finset.mem_union.mp i.property).resolve_left his
    simp [unionSplit, paste, his, hit]

/-- The second physical marginal is the second tensor-factor partial trace. -/
theorem restriction_union_right (h : Disjoint s t) (X : Operator (Basis H (s ∪ t))) :
    (restriction Finset.subset_union_right).toLinearMap X =
      partialTraceLeft ((QChannel.reindex (unionSplit h)).toLinearMap X) := by
  ext x y
  simp only [restriction_apply, partialTraceLeft]
  change (∑ z, X (paste _ x z) (paste _ y z)) =
    ∑ z : Basis H s, X ((unionSplit h).symm (z, x)) ((unionSplit h).symm (z, y))
  simp_rw [unionSplit_symm_right]
  exact (Equiv.sum_comp (unionDiscardRight (H := H) h).symm
    (fun z => X (paste Finset.subset_union_right x z)
      (paste Finset.subset_union_right y z))).symm

/-- Restriction to a union factor, as an equality of normalized states. -/
theorem restrictState_union_left (h : Disjoint s t) (ρ : QState (Basis H (s ∪ t))) :
    restrictState Finset.subset_union_left ρ =
      (QChannel.traceRight (Basis H s) (Basis H t)).mapState
        ((QChannel.reindex (unionSplit h)).mapState ρ) := by
  apply QState.ext
  exact restriction_union_left h ρ.val

theorem restrictState_union_right (h : Disjoint s t) (ρ : QState (Basis H (s ∪ t))) :
    restrictState Finset.subset_union_right ρ =
      (QChannel.traceLeft (Basis H s) (Basis H t)).mapState
        ((QChannel.reindex (unionSplit h)).mapState ρ) := by
  apply QState.ext
  change (restriction _).toLinearMap ρ.val =
    (QChannel.traceLeft (Basis H s) (Basis H t)).toLinearMap
      ((QChannel.reindex (unionSplit h)).toLinearMap ρ.val)
  rw [QChannel.traceLeft_apply]
  exact restriction_union_right h ρ.val

end ExtendibilityPaper.FiniteSystem
