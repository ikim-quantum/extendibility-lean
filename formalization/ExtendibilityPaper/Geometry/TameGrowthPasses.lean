import ExtendibilityPaper.Geometry.TameGrowthCircuit

/-!
# Concatenating finitely many actual growth passes

Every pass has its own proved circuit run. Chronological concatenation
preserves the run, computes the total depth exactly, and preserves any
property of its individual gates, including microscopic provenance.
-/

noncomputable section
namespace ExtendibilityPaper.Geometry.Circuit

variable {X : Type*}

def passes (C : ℕ → Circuit X) (n : ℕ) : Circuit X := (List.range n).flatMap C

@[simp] theorem passes_zero (C : ℕ → Circuit X) : passes C 0 = [] := rfl

theorem passes_succ (C : ℕ → Circuit X) (n : ℕ) :
    passes C (n+1) = passes C n ++ C n := by
  simp [passes, List.range_succ, List.flatMap_append]

theorem passes_transforms (C : ℕ → Circuit X) (Y : ℕ → Set X) (n : ℕ)
    (hstep : ∀ k < n, (C k).Transforms (Y k) (Y (k+1))) :
    (passes C n).Transforms (Y 0) (Y n) := by
  induction n with
  | zero => exact .nil (Y 0)
  | succ n ih =>
    rw [passes_succ]
    exact (ih (fun k hk ↦ hstep k (by omega))).append (hstep n (by omega))

theorem passes_length (C : ℕ → Circuit X) (n m : ℕ)
    (hdepth : ∀ k < n, (C k).length = m) : (passes C n).length = n*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [passes_succ, List.length_append, ih (fun k hk ↦ hdepth k (by omega)), hdepth n (by omega)]
    ring

theorem passes_gate_property (C : ℕ → Circuit X) (n : ℕ) (P : Gate X → Prop)
    (hP : ∀ k < n, ∀ L ∈ C k, ∀ j : Fin L.count, P (L.gate j))
    {L : Layer X} (hL : L ∈ passes C n) (j : Fin L.count) : P (L.gate j) := by
  obtain ⟨k,hk,hL⟩ := List.mem_flatMap.mp hL
  exact hP k (List.mem_range.mp hk) L hL j

/-- An actual circuit is constructed from one proved finite pass for each
successive pair of regions. Every gate keeps its original property. -/
theorem exists_passes_with_property (Y : ℕ → Set X) (n m : ℕ) (P : Gate X → Prop)
    (hpass : ∀ k : Fin n, ∃ C : Circuit X,
      C.length = m ∧ C.Transforms (Y k.val) (Y (k.val+1)) ∧
      ∀ L ∈ C, ∀ j : Fin L.count, P (L.gate j)) :
    ∃ C : Circuit X, C.length = n*m ∧ C.Transforms (Y 0) (Y n) ∧
      ∀ L ∈ C, ∀ j : Fin L.count, P (L.gate j) := by
  classical
  choose C hdepth hrun hproperty using hpass
  let D : ℕ → Circuit X := fun k ↦ if h : k < n then C ⟨k,h⟩ else []
  have hD (k : ℕ) (hk : k < n) : D k = C ⟨k,hk⟩ := by simp [D,hk]
  refine ⟨passes D n, passes_length D n m ?_, passes_transforms D Y n ?_, ?_⟩
  · intro k hk
    rw [hD k hk]
    exact hdepth ⟨k,hk⟩
  · intro k hk
    rw [hD k hk]
    exact hrun ⟨k,hk⟩
  · intro L hL j
    apply passes_gate_property D n P _ hL j
    intro k hk L hL j
    rw [hD k hk] at hL
    exact hproperty ⟨k,hk⟩ L hL j

end ExtendibilityPaper.Geometry.Circuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.Circuit.exists_passes_with_property] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
