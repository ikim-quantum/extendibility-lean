import ExtendibilityPaper.Geometry.TameGrowthCircuit

/-! Filtering retains literal original gates, reindexed by their finite
selected-index subtype. Empty layers remain, so the parallel depth is unchanged.
No support, input, or output is clipped or replaced by a placeholder. -/
noncomputable section
open Set
namespace ExtendibilityPaper.Geometry
variable {X : Type*}
namespace Layer

/-- Retain precisely the original gates satisfying the index predicate. -/
def filter (L : Layer X) (P : Fin L.count → Prop) : Layer X := by
  classical
  exact {
    count := Fintype.card {i // P i}
    gate := fun j => L.gate ((Fintype.equivFin {i // P i}).symm j).val
    disjoint := by
      intro i j hij
      apply L.disjoint
      intro heq
      apply hij
      exact (Fintype.equivFin {i // P i}).symm.injective (Subtype.ext heq) }

/-- The retained gate remembers its exact original index and certificate. -/
def filterIndex (L : Layer X) (P : Fin L.count → Prop) :
    Fin (L.filter P).count ≃ {i // P i} := by
  classical
  exact (Fintype.equivFin {i // P i}).symm

@[simp] theorem filter_gate (L : Layer X) (P : Fin L.count → Prop)
    (i : Fin (L.filter P).count) : (L.filter P).gate i = L.gate (L.filterIndex P i).val := rfl

/-- Only wholly disjoint gates are kept. -/
def outside (L : Layer X) (F : Set X) : Layer X :=
  L.filter (fun i => Disjoint (L.gate i).support F)

theorem outside_gate_provenance (L : Layer X) (F : Set X) (i : Fin (L.outside F).count) :
    ∃ j : Fin L.count, (L.outside F).gate i = L.gate j ∧ Disjoint (L.gate j).support F :=
  ⟨(L.filterIndex _ i).val,rfl,(L.filterIndex _ i).property⟩

theorem outside_gate_complete (L : Layer X) (F : Set X) (j : Fin L.count)
    (hj : Disjoint (L.gate j).support F) :
    ∃ i : Fin (L.outside F).count, (L.outside F).gate i = L.gate j := by
  refine ⟨(L.filterIndex _).symm ⟨j,hj⟩,?_⟩
  change L.gate ((L.filterIndex _) ((L.filterIndex _).symm ⟨j,hj⟩)).val = _
  rw [Equiv.apply_symm_apply]

/-- Removing all fixed-component gates transports the relative regions.
The gate dichotomy is the precise confinement hypothesis needed here. -/
theorem outside_transforms (L : Layer X) (F W : Set X) (hW : W⊆F)
    (hconfined : ∀i, (L.gate i).support⊆F ∨ Disjoint (L.gate i).support F)
    {Y Z : Set X} (h : L.Transforms Y Z) :
    (L.outside F).Transforms ((Y \ F) ∪ W) ((Z \ F) ∪ W) := by
  obtain ⟨hi,ho,he⟩ := (L.transforms_iff Y Z).mp h
  apply ((L.outside F).transforms_iff _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    obtain ⟨j,hj,hd⟩ := L.outside_gate_provenance F i
    rw [hj] at hx
    exact Or.inl ⟨hi j hx,fun hf => Set.disjoint_left.mp hd ((L.gate j).input_subset hx) hf⟩
  · intro i x hx
    obtain ⟨j,hj,hd⟩ := L.outside_gate_provenance F i
    rw [hj] at hx ⊢
    rcases hx.1 with hz | hw
    · exact ho j ⟨hz.1,hx.2⟩
    · exact (Set.disjoint_left.mp hd hx.2 (hW hw)).elim
  · rintro x ⟨hx,hn⟩
    refine ⟨?_,hn⟩
    rcases hx with hz | hw
    · have hnL : x ∉ L.combined.support := by
        intro hg
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hg
        rcases hconfined j with hinside | houtside
        · exact hz.2 (hinside hj)
        · obtain ⟨i,hi⟩ := L.outside_gate_complete F j houtside
          apply hn
          exact Set.mem_iUnion.mpr ⟨i,hi.symm ▸ hj⟩
      exact Or.inl ⟨(he ⟨hz.1,hnL⟩).1,hz.2⟩
    · exact Or.inr hw

end Layer
namespace Circuit

/-- Filter each original parallel layer without deleting the layer itself. -/
def outside (C : Circuit X) (F : Set X) : Circuit X := C.map (fun L => L.outside F)

@[simp] theorem outside_length (C : Circuit X) (F : Set X) :
    (C.outside F).length = C.length := List.length_map _

theorem outside_layer_provenance (C : Circuit X) (F : Set X) {L : Layer X}
    (hL : L ∈ C.outside F) : ∃ L₀ ∈ C, L = L₀.outside F := by
  obtain ⟨L₀,h₀,rfl⟩ := List.mem_map.mp hL
  exact ⟨L₀,h₀,rfl⟩

/-- A genuine chronological run restricts to the selected moving components,
while retaining any prescribed fixed region inside `F`. -/
theorem outside_transforms {C : Circuit X} (F W : Set X) (hW : W⊆F)
    (hconfined : ∀ L∈C, ∀i, (L.gate i).support⊆F ∨ Disjoint (L.gate i).support F)
    {Y Z : Set X} (h : C.Transforms Y Z) :
    (C.outside F).Transforms ((Y \ F) ∪ W) ((Z \ F) ∪ W) := by
  induction h with
  | nil Y => exact Transforms.nil _
  | @cons L C Y Z T hstep htail ih =>
    exact Transforms.cons (L.outside_transforms F W hW
      (hconfined L (by simp)) hstep)
      (ih (fun L hL => hconfined L (by simp [hL])))

end Circuit
end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.Layer.outside_gate_provenance,
      ``ExtendibilityPaper.Geometry.Layer.outside_gate_complete,
      ``ExtendibilityPaper.Geometry.Layer.outside_transforms,
      ``ExtendibilityPaper.Geometry.Circuit.outside_length,
      ``ExtendibilityPaper.Geometry.Circuit.outside_transforms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
