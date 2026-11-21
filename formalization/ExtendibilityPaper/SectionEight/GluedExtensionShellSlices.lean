import ExtendibilityPaper.SectionEight.GluedExtensionShellTransport

/-! A disjoint exterior is an arbitrary spectator for a shell rule even
when the full parent witness has additional sites outside both regions. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight.ShellReadout
open FiniteSystem MarkovTensor ImmersedConstraints
variable {Ω : Type*} [DecidableEq Ω] {K : Ω → Type*} [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  {J T I W L : Finset Ω} (hJ : J ⊆ W) (hT : T ⊆ W) (hd : Disjoint J T)
  (Z : Type*) [Fintype Z] [DecidableEq Z]

def slice (ρ : QState (Basis K W)) : QState (Basis K J × Basis K T) :=
  relabel (unionSplit hd) (restrictState (Finset.union_subset hJ hT) ρ)

def sliceWith (ρ : QState (Z × Basis K W)) : QState ((Z × Basis K J) × Basis K T) :=
  relabel (unionSplitAncilla Z hd) (((restriction (Finset.union_subset hJ hT)).ancilla Z).mapState ρ)

theorem slice_marginal (ρ : QState (Basis K W)) :
    Source.ptQ (Basis K J) (slice hJ hT hd ρ) = restrictState hT ρ := by
  let h := Finset.union_subset hJ hT
  exact (QState.ext (restriction_union_right hd (restrictState h ρ).val).symm).trans
    (restrictState_trans h Finset.subset_union_right ρ)

theorem sliceWith_marginal (ρ : QState (Z × Basis K W)) :
    Source.ptQ (Z × Basis K J) (sliceWith hJ hT hd Z ρ) = restrictState hT (Source.ptQ Z ρ) := by
  let h := Finset.union_subset hJ hT
  let ρ₀ := ((restriction h).ancilla Z).mapState ρ
  have hh : Source.ptQ (Z × Basis K J) (sliceWith hJ hT hd Z ρ) =
      restrictState Finset.subset_union_right (Source.ptQ Z ρ₀) :=
    QState.ext (unionSplitAncilla_marginal Z hd ρ₀.val)
  rw [hh,show Source.ptQ Z ρ₀ = restrictState h (Source.ptQ Z ρ) from Source.ptQ_ancilla Z _ _,restrictState_trans]

theorem slice_restrict (hi : I ⊆ T) (ρ : QState (Basis K W)) :
    ((restriction hi).ancilla (Basis K J)).mapState (slice hJ hT hd ρ) =
      slice hJ (hi.trans hT) (hd.mono_right hi) ρ := by
  let h := Finset.union_subset hJ hT
  let m := Finset.union_subset_union (Finset.Subset.refl J) hi
  exact (QState.ext (restriction_union_subregion hd hi (restrictState h ρ).val).symm).trans
    (congrArg (relabel (unionSplit (hd.mono_right hi))) (restrictState_trans h m ρ))

theorem sliceWith_restrict (hi : I ⊆ T) (ρ : QState (Z × Basis K W)) :
    ((restriction hi).ancilla (Z × Basis K J)).mapState (sliceWith hJ hT hd Z ρ) =
      sliceWith hJ (hi.trans hT) (hd.mono_right hi) Z ρ := by
  let h := Finset.union_subset hJ hT
  let m := Finset.union_subset_union (Finset.Subset.refl J) hi
  exact (QState.ext (restriction_union_subregion_ancilla Z hd hi (((restriction h).ancilla Z).mapState ρ).val).symm).trans
    (congrArg (relabel (unionSplitAncilla Z (hd.mono_right hi))) (restriction_comp_ancilla_state Z h m ρ))

theorem cast_slice (hL : L = J ∪ T) (hl : L ⊆ W) (ρ : QState (Basis K W)) :
    relabel (castSplit hL hd) (restrictState hl ρ) = slice hJ hT hd ρ := by subst L; rfl

theorem cast_sliceWith (hL : L = J ∪ T) (hl : L ⊆ W) (ρ : QState (Z × Basis K W)) :
    relabel (((Equiv.refl Z).prodCongr (castSplit hL hd)).trans (Equiv.prodAssoc _ _ _).symm)
      (((restriction hl).ancilla Z).mapState ρ) = sliceWith hJ hT hd Z ρ := by subst L; rfl

end ExtendibilityPaper.SectionEight.ShellReadout
