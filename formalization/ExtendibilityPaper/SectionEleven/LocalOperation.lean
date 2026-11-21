import ExtendibilityPaper.Quantum.GlobalState
import ExtendibilityPaper.Quantum.FiniteSystemLocality

/-! Application of a finite-support CPTP map to an infinite lattice state.
The exterior can be arbitrarily correlated with the support. -/

noncomputable section

namespace ExtendibilityPaper.SectionEleven

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {B : Finset Ω} (M : QChannel (Basis H B) (Basis H B)) (ρ : GlobalState H)

private theorem disjoint_exterior (s B : Finset Ω) : Disjoint (s \ B) B :=
  Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2

private theorem subset_window (s B : Finset Ω) : s ⊆ (s \ B) ∪ B := by
  intro i hi
  by_cases h : i ∈ B
  · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)

/-- The output on the measurement window `s` is computed using just `s ∪ B`. -/
def localMarginal (s : Finset Ω) : QState (Basis H s) :=
  restrictState (subset_window s B)
    ((extendOnUnion (disjoint_exterior s B) (disjoint_exterior s B) M).mapState
      (ρ.state ((s \ B) ∪ B)))

theorem localMarginal_consistent {s t : Finset Ω} (hts : t ⊆ s) :
    restrictState hts (localMarginal M ρ s) = localMarginal M ρ t := by
  have hExt : t \ B ⊆ s \ B := fun _ hi =>
    Finset.mem_sdiff.mpr ⟨hts (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  have hWin := Finset.union_subset_union hExt (Finset.Subset.refl B)
  unfold localMarginal
  rw [restrictState_trans]
  rw [← restrictState_trans hWin (subset_window t B),
    extendOnUnion_restrict_exterior_state _ _ hExt, ρ.consistent]

/-- The global state usually written `(id ⊗ M)[ρ]`. -/
def applyLocal : GlobalState H where
  state := localMarginal M ρ
  consistent h := localMarginal_consistent M ρ h

/-- On any finite exterior joined to B the channel has the exact tensor
action used by fixed-boundary transport. -/
theorem applyLocal_on_union (D : Finset Ω) (hd : Disjoint D B) :
    (applyLocal M ρ).state (D ∪ B) =
      (extendOnUnion hd hd M).mapState (ρ.state (D ∪ B)) := by
  have he : (D ∪ B) \ B = D := by
    ext i
    constructor
    · intro hi
      exact (Finset.mem_union.mp (Finset.mem_sdiff.mp hi).1).resolve_right (Finset.mem_sdiff.mp hi).2
    · intro hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left B hi, Finset.disjoint_left.mp hd hi⟩
  have aux (D' : Finset Ω) (hd' : Disjoint D' B) (hwin : D ∪ B ⊆ D' ∪ B)
      (h : D' = D) : restrictState hwin ((extendOnUnion hd' hd' M).mapState
        (ρ.state (D' ∪ B))) = (extendOnUnion hd hd M).mapState (ρ.state (D ∪ B)) := by
    subst D'
    exact restrictState_self _
  exact aux _ _ _ he

/-- No marginal on a region disjoint from the support changes. -/
theorem applyLocal_disjoint {s : Finset Ω} (hs : Disjoint s B) :
    (applyLocal M ρ).state s = ρ.state s := by
  have h : s ⊆ s \ B := fun i hi =>
    Finset.mem_sdiff.mpr ⟨hi, fun hiB => Finset.disjoint_left.mp hs hi hiB⟩
  unfold applyLocal localMarginal
  exact (extendOnUnion_restrict_exterior_only_state (disjoint_exterior s B)
    (disjoint_exterior s B) h M _).trans (ρ.consistent _)

/-- On the support itself the output is the specified finite channel. -/
theorem applyLocal_support : (applyLocal M ρ).state B = M.mapState (ρ.state B) := by
  unfold applyLocal localMarginal
  exact (extendOnUnion_patch_state (disjoint_exterior B B) (disjoint_exterior B B) M _).trans
    (congrArg M.mapState (ρ.consistent _))

/-- Tensor coordinates for a finite piece of exterior together with B. -/
def jointWindow {D B : Finset Ω} (hd : Disjoint D B) (τ : GlobalState H) :
    QState (Basis H D × Basis H B) :=
  (QChannel.reindex (unionSplit hd)).mapState (τ.state (D ∪ B))

theorem jointWindow_marginal {D B : Finset Ω} (hd : Disjoint D B) (τ : GlobalState H) :
    (QChannel.traceLeft _ _).mapState (jointWindow hd τ) = τ.state B :=
  (restrictState_union_right hd _).symm.trans (τ.consistent _)

theorem jointWindow_applyLocal {D : Finset Ω} (hd : Disjoint D B) :
    jointWindow hd (applyLocal M ρ) = (M.ancilla (Basis H D)).mapState (jointWindow hd ρ) := by
  unfold jointWindow
  rw [applyLocal_on_union M ρ D hd]
  exact QState.ext (extendOnUnion_tensor hd hd M _)

/-- Tracing down to the collar in tensor coordinates gives the same joint
marginal as the global state's finite-region restriction. -/
theorem jointWindow_restrict {B D C : Finset Ω} (hd : Disjoint D B) (hCB : C ⊆ B)
    (τ : GlobalState H) :
    ((restriction hCB).ancilla (Basis H D)).mapState (jointWindow hd τ) =
      jointWindow (hd.mono_right hCB) τ := by
  unfold jointWindow
  have he := restriction_union_subregion (H := H) hd hCB (τ.state (D ∪ B)).val
  have hh := τ.consistent (Finset.union_subset_union (Finset.Subset.refl D) hCB)
  exact (QState.ext he).symm.trans (congrArg (QChannel.reindex (unionSplit (hd.mono_right hCB))).mapState hh)

theorem state_union_eq_of_jointWindow {B D : Finset Ω} (hd : Disjoint D B) {τ ρ : GlobalState H}
    (he : jointWindow hd τ = jointWindow hd ρ) : τ.state (D ∪ B) = ρ.state (D ∪ B) :=
  QState.ext (reindex_injective (unionSplit hd) (congrArg QState.val he))

end ExtendibilityPaper.SectionEleven
