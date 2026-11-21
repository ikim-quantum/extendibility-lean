import Mathlib.Data.Finset.Image

/-! The last partial trace in Theorem 9.16. At sites covered twice the tube
copy is retained. The selected physical labels are exactly BC, and the old
sites outside the two removed balls, the seam, and the tube can pass
unchanged through the operation. -/
namespace ExtendibilityPaper.SectionNine.StandardMerging
variable {I O : Type*} [DecidableEq I] [DecidableEq O] (p : O → I)

/-- Keep the preferred occurrence when two embedded pieces cover the
same physical site. -/
def prefer (U V : Finset O) : Finset O :=
  U ∪ V.filter (fun x => p x ∉ U.image p)

private theorem prefer_image (U V : Finset O) :
    (prefer p U V).image p = U.image p ∪ V.image p := by
  ext i
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp hx with hu | hv
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem p hu)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_filter.mp hv).1)
  · intro h
    by_cases hu : i ∈ U.image p
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image_of_mem p (Finset.mem_union_left _ hx)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp h).resolve_left hu)
      exact Finset.mem_image_of_mem p (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hu⟩))

private theorem prefer_injective {U V : Finset O}
    (hu : Set.InjOn p (U : Set O)) (hv : Set.InjOn p (V : Set O)) :
    Set.InjOn p (prefer p U V : Set O) := by
  intro x hx y hy he
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hu hx hy he
  · exact False.elim ((Finset.mem_filter.mp hy).2 (he ▸ Finset.mem_image_of_mem p hx))
  · exact False.elim ((Finset.mem_filter.mp hx).2 (he.symm ▸ Finset.mem_image_of_mem p hy))
  · exact hv (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he

/-- Old B sites that survive both traces without passing through the
attachment channel. -/
def passive (B holes tube seam : Finset I) := B \ (holes ∪ tube ∪ seam)

def selectedCopies (tube annuli seam : Finset O) (target : Finset I) :=
  (prefer p tube (prefer p annuli seam)).filter (fun x => p x ∈ target)

/-- Any occurrence retained at a physical tube site belongs to the tube. -/
theorem selected_on_tube {T A S : Finset O} {target : Finset I} {x : O}
    (hx : x ∈ selectedCopies p T A S target) (ht : p x ∈ T.image p) : x ∈ T := by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hx).1 with h | h
  · exact h
  · exact False.elim ((Finset.mem_filter.mp h).2 ht)

/-- The occupied part of the bridge covers every hole site outside E.
Together with coverage of C by its tube this suffices to construct the
new readout and prove its exact range, even if the tube crosses an annulus. -/
theorem merging_sheet {T A S : Finset O} {B C E holes : Finset I}
    (ht : Set.InjOn p (T : Set O)) (ha : Set.InjOn p (A : Set O)) (hs : Set.InjOn p (S : Set O))
    (hBE : Disjoint B E) (hholes : holes \ (T.image p ∪ A.image p) ⊆ E)
    (hC : C ⊆ T.image p) :
    let K := passive B holes (T.image p) (S.image p)
    let V := selectedCopies p T A S ((B \ K) ∪ C)
    K ⊆ B ∧ Disjoint K (S.image p) ∧
      V ⊆ T ∪ A ∪ S ∧ Set.InjOn p (V : Set O) ∧ V.image p = (B \ K) ∪ C := by
  dsimp only
  let K := passive B holes (T.image p) (S.image p)
  let target := (B \ K) ∪ C
  let U := prefer p T (prefer p A S)
  let V := selectedCopies p T A S target
  have cov : target ⊆ U.image p := by
    dsimp [U]
    rw [prefer_image,prefer_image]
    intro i hi
    by_contra hout
    have hh : i ∈ B ∧ i ∉ K := by
      rcases Finset.mem_union.mp hi with hb | hc
      · exact Finset.mem_sdiff.mp hb
      · exact False.elim (hout (Finset.mem_union_left _ (hC hc)))
    have hF : i ∈ holes := by
      by_contra hf
      apply hh.2
      change i ∈ B \ (holes ∪ T.image p ∪ S.image p)
      simp only [Finset.mem_sdiff,Finset.mem_union] at *
      tauto
    have he : i ∈ E := hholes (Finset.mem_sdiff.mpr ⟨hF,fun h => hout (by
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h))⟩)
    exact Finset.disjoint_left.mp hBE hh.1 he
  refine ⟨Finset.sdiff_subset,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hs'
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hs')
  · intro i hi
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).1 with ht' | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht')
    · rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with ha' | hs'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha')
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hs').1
  · exact (prefer_injective p ht (prefer_injective p ha hs)).mono (fun _ hx => (Finset.mem_filter.mp hx).1)
  · ext i
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hx).2
    · intro hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (cov hi)
      exact Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨hx,hi⟩)

end ExtendibilityPaper.SectionNine.StandardMerging
