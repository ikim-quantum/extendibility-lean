import ExtendibilityPaper.SectionTen.RegionalProjectors

/-! Coordinate identities for the two overlapping projections on three
disjoint physical registers. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen
open Matrix FiniteSystem

variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {A B C W : Finset Ω}

/-- The tensor decomposition for a disjoint cover, even when the ambient
window is written with a different parenthesization. -/
def pairBasis (hd : Disjoint A B) (he : A ∪ B = W) :
    Basis H W ≃ Basis H A × Basis H B where
  toFun x := (fun i => x ⟨i.val, he ▸ Finset.mem_union_left _ i.property⟩,
    fun i => x ⟨i.val, he ▸ Finset.mem_union_right _ i.property⟩)
  invFun y := fun i => if hi : i.val ∈ A then y.1 ⟨i.val, hi⟩ else
    y.2 ⟨i.val, (Finset.mem_union.mp (he.symm ▸ i.property)).resolve_left hi⟩
  left_inv x := by funext i; dsimp; split <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext i; simp [i.property]
    · funext i
      have hi : i.val ∉ A := fun h => Finset.disjoint_left.mp hd h i.property
      simp [hi]

private theorem reindex_inverse {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (P : Operator Y) :
    reindexStarAlgHom e (reindexStarAlgHom e.symm P) = P := by ext; simp

theorem pairBasis_embed_left (hd : Disjoint A B) (he : A ∪ B = W) (hAW : A ⊆ W) (P : Operator (Basis H A)) :
    reindexStarAlgHom (pairBasis hd he) (embedObservable hAW P) = leftKroneckerEmbed P := by
  subst W
  rw [embed_union_left hd]
  exact reindex_inverse (unionSplit hd) _

theorem pairBasis_embed_right (hd : Disjoint A B) (he : A ∪ B = W) (hBW : B ⊆ W) (P : Operator (Basis H B)) :
    reindexStarAlgHom (pairBasis hd he) (embedObservable hBW P) = rightKroneckerEmbed P := by
  subst W
  rw [embed_union_right hd]
  exact reindex_inverse (unionSplit hd) _

def tripleBasis (ha : Disjoint A (B ∪ C)) (hbc : Disjoint B C) :
    Basis H (A ∪ (B ∪ C)) ≃ Basis H A × Basis H B × Basis H C :=
  (unionSplit ha).trans ((Equiv.refl _).prodCongr (unionSplit hbc))

/-- In right-associated output coordinates, the left projector acts on AB. -/
theorem tripleBasis_left (ha : Disjoint A (B ∪ C)) (hbc : Disjoint B C)
    (hab : Disjoint A B) (hc : Disjoint (A ∪ B) C)
    (hle : A ∪ B ⊆ A ∪ (B ∪ C)) (P : Operator (Basis H (A ∪ B))) :
    reindexStarAlgHom (tripleBasis ha hbc) (embedObservable hle P) =
      onFirstTwo (C := Basis H C) (reindexStarAlgHom (unionSplit hab) P) := by
  let e := pairBasis (H := H) hc (Finset.union_assoc A B C)
  let f := ((unionSplit (H := H) hab).prodCongr (Equiv.refl (Basis H C))).trans
    (Equiv.prodAssoc (Basis H A) (Basis H B) (Basis H C))
  have he : tripleBasis (H := H) ha hbc = e.trans f := by ext x <;> rfl
  have h := pairBasis_embed_left hc (Finset.union_assoc A B C) hle P
  rw [he]
  calc _ = reindexStarAlgHom f (reindexStarAlgHom e (embedObservable hle P)) := rfl
       _ = _ := by
         rw [show reindexStarAlgHom e (embedObservable hle P) = _ from h]
         ext i j
         rfl

/-- The right projector acts on BC in the same output coordinates. -/
theorem tripleBasis_right (ha : Disjoint A (B ∪ C)) (hbc : Disjoint B C)
    (P : Operator (Basis H (B ∪ C))) :
    reindexStarAlgHom (tripleBasis ha hbc) (embedObservable Finset.subset_union_right P) =
      rightKroneckerEmbed (m := Basis H A) (reindexStarAlgHom (unionSplit hbc) P) := by
  let f := (Equiv.refl (Basis H A)).prodCongr (unionSplit (H := H) hbc)
  calc _ = reindexStarAlgHom f (reindexStarAlgHom (unionSplit ha) (embedObservable Finset.subset_union_right P)) := rfl
       _ = _ := by
         rw [embed_union_right ha, reindex_inverse]
         rfl

end ExtendibilityPaper.SectionTen
