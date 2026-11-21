import ExtendibilityPaper.Geometry.TameGrowthCircuit
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# Assemble an actual finite gate family into color layers

Each color class is enumerated by a finite interval and becomes a layer of
the given gates. Component input and output checks, together with one
new-point support condition per color, prove the layer transformations.
Listing the colors in order yields a circuit of exactly the color count,
with the intended initial and final regions.
-/

noncomputable section

open Set

namespace ExtendibilityPaper.Geometry

variable {X I : Type*} [Fintype I] {n : ℕ}

namespace GateFamily

variable (gate : I → Gate X) (color : I → Fin n)
variable (hdisjoint : ∀ i j, i ≠ j → color i = color j →
  Disjoint (gate i).support (gate j).support)

/-- The actual gates of one color, enumerated by a finite interval. -/
def colorLayer (k : Fin n) : Layer X where
  count := Fintype.card {i : I // color i = k}
  gate j := gate ((Fintype.equivFin {i : I // color i = k}).symm j).val
  disjoint := by
    intro a b hab
    let e := (Fintype.equivFin {i : I // color i = k}).symm
    apply hdisjoint (e a).val (e b).val
    · intro heq
      apply hab
      exact e.injective (Subtype.ext heq)
    · exact (e a).property.trans (e b).property.symm

@[simp]
theorem colorLayer_count (k : Fin n) :
    (colorLayer gate color hdisjoint k).count = Fintype.card {i : I // color i = k} := rfl

/-- Every slot of a color layer is one original gate of that color. -/
theorem colorLayer_gate_eq (k : Fin n) (j : Fin (colorLayer gate color hdisjoint k).count) :
    ∃ i, color i = k ∧ (colorLayer gate color hdisjoint k).gate j = gate i := by
  exact ⟨((Fintype.equivFin {i : I // color i = k}).symm j).val,
    ((Fintype.equivFin {i : I // color i = k}).symm j).property, rfl⟩

/-- Every original gate appears in the layer of its assigned color. -/
theorem gate_occurs_in_own_color (i : I) :
    ∃ j : Fin (colorLayer gate color hdisjoint (color i)).count,
      (colorLayer gate color hdisjoint (color i)).gate j = gate i := by
  refine ⟨Fintype.equivFin {j : I // color j = color i} ⟨i, rfl⟩, ?_⟩
  simp [colorLayer]

/-- The combined support is exactly the union of supports of the gates
assigned to that color, independent of the chosen enumeration. -/
theorem mem_colorLayer_support_iff (k : Fin n) (x : X) :
    x ∈ (colorLayer gate color hdisjoint k).combined.support ↔
      ∃ i, color i = k ∧ x ∈ (gate i).support := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i, hi, hgate⟩ := colorLayer_gate_eq gate color hdisjoint k j
    exact ⟨i, hi, hgate ▸ hj⟩
  · rintro ⟨i, hi, hx⟩
    apply Set.mem_iUnion.mpr
    refine ⟨Fintype.equivFin {j : I // color j = k} ⟨i, hi⟩, ?_⟩
    simpa only [colorLayer, Equiv.symm_apply_apply] using hx

/-- Input/output checks for each actual gate and one support condition on
all new points suffice for the parallel color step. -/
theorem colorLayer_transforms (k : Fin n) {Y Y' : Set X}
    (hinput : ∀ i, color i = k → (gate i).input ⊆ Y)
    (houtput : ∀ i, color i = k → Y' ∩ (gate i).support ⊆ (gate i).output)
    (hnew : Y' \ Y ⊆ {x | ∃ i, color i = k ∧ x ∈ (gate i).support}) :
    (colorLayer gate color hdisjoint k).Transforms Y Y' := by
  rw [Layer.transforms_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi, hgate⟩ := colorLayer_gate_eq gate color hdisjoint k j
    rw [hgate]
    exact hinput i hi
  · intro j
    obtain ⟨i, hi, hgate⟩ := colorLayer_gate_eq gate color hdisjoint k j
    rw [hgate]
    exact houtput i hi
  · rintro x ⟨hx, hout⟩
    refine ⟨?_, hout⟩
    by_contra hnot
    apply hout
    exact (mem_colorLayer_support_iff gate color hdisjoint k x).mpr (hnew ⟨hx, hnot⟩)

/-- The chronological circuit applies colors in increasing order. -/
def coloredCircuit : Circuit X := List.ofFn (colorLayer gate color hdisjoint)

@[simp]
theorem coloredCircuit_length : (coloredCircuit gate color hdisjoint).length = n := by
  simp [coloredCircuit]

/-- The layer at position `k` is precisely color `k`. -/
theorem coloredCircuit_getElem (k : Fin n) :
    (coloredCircuit gate color hdisjoint)[k.val]'(by simp) =
      colorLayer gate color hdisjoint k := by
  simp [coloredCircuit]

/-- Every color layer occurs in the circuit, including empty color layers. -/
theorem colorLayer_mem_coloredCircuit (k : Fin n) :
    colorLayer gate color hdisjoint k ∈ coloredCircuit gate color hdisjoint := by
  exact List.mem_ofFn.mpr ⟨k, rfl⟩

/-- Every original gate appears in the actual circuit, in its own color layer. -/
theorem gate_occurs_in_coloredCircuit (i : I) :
    ∃ L ∈ coloredCircuit gate color hdisjoint,
      L = colorLayer gate color hdisjoint (color i) ∧
      ∃ j : Fin L.count, L.gate j = gate i := by
  exact ⟨colorLayer gate color hdisjoint (color i),
    colorLayer_mem_coloredCircuit gate color hdisjoint (color i), rfl,
    gate_occurs_in_own_color gate color hdisjoint i⟩

/-- Any property verified for the given gates holds for every gate of
every assembled layer. This transports geometric admissibility proofs. -/
theorem coloredCircuit_gate_property {P : Gate X → Prop}
    (hP : ∀ i, P (gate i)) {L : Layer X}
    (hL : L ∈ coloredCircuit gate color hdisjoint) (j : Fin L.count) : P (L.gate j) := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hL
  obtain ⟨i, _, hgate⟩ := colorLayer_gate_eq gate color hdisjoint k j
  rw [hgate]
  exact hP i

end GateFamily

namespace Circuit

/-- Compose a prescribed region schedule along a finite list of layers. -/
theorem transforms_ofFn (n : ℕ) :
    ∀ layer : Fin n → Layer X, ∀ Y : ℕ → Set X,
      (∀ k : Fin n, (layer k).Transforms (Y k.val) (Y (k.val + 1))) →
      Circuit.Transforms (List.ofFn layer) (Y 0) (Y n) := by
  induction n with
  | zero =>
    intro layer Y hstep
    simpa using Transforms.nil (Y 0)
  | succ n ih =>
    intro layer Y hstep
    rw [List.ofFn_succ]
    apply Transforms.cons (hstep 0)
    exact ih (fun k ↦ layer k.succ) (fun j ↦ Y (j+1)) (fun k ↦ hstep k.succ)

end Circuit

namespace GateFamily

variable (gate : I → Gate X) (color : I → Fin n)
variable (hdisjoint : ∀ i j, i ≠ j → color i = color j →
  Disjoint (gate i).support (gate j).support)

/-- The actual colored circuit executes every prescribed color transition. -/
theorem coloredCircuit_transforms_of_layers (Y : ℕ → Set X)
    (hstep : ∀ k : Fin n,
      (colorLayer gate color hdisjoint k).Transforms (Y k.val) (Y (k.val + 1))) :
    (coloredCircuit gate color hdisjoint).Transforms (Y 0) (Y n) :=
  Circuit.transforms_ofFn n _ Y hstep

/-- The componentwise geometric checks assemble directly into a circuit
of exactly `n` parallel layers from the initial to the final region. -/
theorem coloredCircuit_transforms (Y : ℕ → Set X)
    (hinput : ∀ k : Fin n, ∀ i, color i = k → (gate i).input ⊆ Y k.val)
    (houtput : ∀ k : Fin n, ∀ i, color i = k →
      Y (k.val + 1) ∩ (gate i).support ⊆ (gate i).output)
    (hnew : ∀ k : Fin n, Y (k.val + 1) \ Y k.val ⊆
      {x | ∃ i, color i = k ∧ x ∈ (gate i).support}) :
    (coloredCircuit gate color hdisjoint).Transforms (Y 0) (Y n) := by
  apply coloredCircuit_transforms_of_layers gate color hdisjoint Y
  intro k
  exact colorLayer_transforms gate color hdisjoint k (hinput k) (houtput k) (hnew k)

end GateFamily

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.GateFamily.colorLayer,
      ``ExtendibilityPaper.Geometry.GateFamily.colorLayer_transforms,
      ``ExtendibilityPaper.Geometry.GateFamily.gate_occurs_in_coloredCircuit,
      ``ExtendibilityPaper.Geometry.Circuit.transforms_ofFn,
      ``ExtendibilityPaper.Geometry.GateFamily.coloredCircuit_transforms] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
