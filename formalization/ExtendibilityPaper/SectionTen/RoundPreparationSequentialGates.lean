import ExtendibilityPaper.SectionTen.RoundPreparationSequentialCircuit
import ExtendibilityPaper.Quantum.PatchLayer

/-! Gate counts for a compiled sequence of parallel patch layers. The gates
counted are the certified local recovery gates whose channels are composed
in `LayerPlan.Sequence.channel`. A site is used once by every parallel layer
that touches it, so per-site counts of the serial physical circuit equal the
layer counts of the geometric circuit, and summing over the host bounds the
number of gates with nonempty support. -/
noncomputable section
namespace ExtendibilityPaper.PatchCircuit
open FiniteSystem SectionTen
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z : Finset Ω} {ι : Type*} {D : LocalConstraints H W ι}

namespace LocalGate

/-- The number of gates of a serial list that act on the given site. -/
def uses (gs : List (LocalGate D)) (i : Ω) : ℕ := gs.countP (fun g => decide (i ∈ g.support))

@[simp] theorem uses_nil (i : Ω) : uses ([] : List (LocalGate D)) i = 0 := rfl

theorem uses_cons (g : LocalGate D) (gs : List (LocalGate D)) (i : Ω) :
    uses (g :: gs) i = uses gs i + if i ∈ g.support then 1 else 0 := by
  simp [uses, List.countP_cons]

theorem uses_append (gs ks : List (LocalGate D)) (i : Ω) :
    uses (gs ++ ks) i = uses gs i + uses ks i := List.countP_append

theorem uses_eq_zero {gs : List (LocalGate D)} {i : Ω} (h : ∀ g ∈ gs, i ∉ g.support) :
    uses gs i = 0 := by
  apply List.countP_eq_zero.mpr
  intro g hg
  simpa using h g hg

theorem uses_pos {gs : List (LocalGate D)} {i : Ω} {g : LocalGate D} (hg : g ∈ gs)
    (hi : i ∈ g.support) : 0 < uses gs i :=
  List.countP_pos_iff.mpr ⟨g,hg,by simpa using hi⟩

/-- Gates with disjoint supports use a site at most once. -/
theorem uses_le_one {gs : List (LocalGate D)}
    (hdis : gs.Pairwise (fun g k => Disjoint g.support k.support)) (i : Ω) : uses gs i ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hd := List.pairwise_cons.mp hdis
    rw [uses_cons]
    by_cases hi : i ∈ g.support
    · rw [uses_eq_zero (fun k hk hik => Finset.disjoint_left.mp (hd.1 k hk) hi hik)]
      simp [hi]
    · simpa [hi] using ih hd.2

/-- Double counting of gate-site incidences inside the host. -/
theorem sum_card_support (gs : List (LocalGate D)) :
    (gs.map (fun g => g.support.card)).sum = ∑ i ∈ W, uses gs i := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hsub : g.support ⊆ W := D.patch_subset g.query
    have hcard : ∑ i ∈ W, (if i ∈ g.support then 1 else 0) = g.support.card := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      simp
    simp only [List.map_cons, List.sum_cons, uses_cons, Finset.sum_add_distrib, ih, hcard]
    omega

/-- A gate with nonempty support contributes at least one incidence. -/
theorem countP_nonempty_le (gs : List (LocalGate D)) :
    gs.countP (fun g => decide g.support.Nonempty) ≤ (gs.map (fun g => g.support.card)).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    by_cases hne : g.support.Nonempty
    · have := hne.card_pos
      simp only [hne, decide_true, ite_true]
      omega
    · simp only [hne, decide_false, Bool.false_eq_true, ite_false]
      omega

end LocalGate

namespace LayerPlan

theorem mem_gate_support_iff (p : LayerPlan D Y Z) (j : Fin p.layer.count) (i : Ω) :
    i ∈ (p.gate j).support ↔ i ∈ (p.layer.gate j).support := by
  rw [← p.support_eq j, Finset.mem_coe]

/-- A touched site is used by exactly one gate of the serialized layer. -/
theorem uses_of_touched (p : LayerPlan D Y Z) {i : Ω}
    (h : ∃ j, i ∈ (p.layer.gate j).support) : LocalGate.uses (List.ofFn p.gate) i = 1 := by
  obtain ⟨j,hj⟩ := h
  have pos := LocalGate.uses_pos (List.mem_ofFn.mpr ⟨j,rfl⟩) ((p.mem_gate_support_iff j i).mpr hj)
  have le := LocalGate.uses_le_one p.pairwise i
  omega

theorem uses_of_untouched (p : LayerPlan D Y Z) {i : Ω}
    (h : ¬∃ j, i ∈ (p.layer.gate j).support) : LocalGate.uses (List.ofFn p.gate) i = 0 := by
  apply LocalGate.uses_eq_zero
  intro g hg hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  exact h ⟨j,(p.mem_gate_support_iff j i).mp hi⟩

namespace Sequence

/-- The certified local gates in the order in which their recovery channels
are applied by the compiled channel. -/
def localGates {Y Z : Finset Ω} : Sequence D Y Z → List (LocalGate D)
  | .nil _ => []
  | .cons p t => List.ofFn p.gate ++ t.localGates

/-- The serial physical circuit: the patch circuits `p.serialized`, whose
channels followed by partial traces compose to `Sequence.channel`. -/
def serialGeometric {Y Z : Finset Ω} : Sequence D Y Z → Geometry.Circuit Ω
  | .nil _ => []
  | .cons p t => p.serialized.geometric ++ t.serialGeometric

/-- The serial circuit applies exactly the listed gates, one at a time. -/
theorem serialGeometric_eq (c : Sequence D Y Z) :
    c.serialGeometric =
      Geometry.CausalSerialization.serialize (c.localGates.map LocalGate.geometric) := by
  induction c with
  | nil => rfl
  | cons p t ih =>
    change p.serialized.geometric ++ t.serialGeometric = _
    rw [ih, LayerPlan.serialized, LocalGate.serialize_geometric]
    simp [localGates, Geometry.CausalSerialization.serialize]

/-- The number of gate applications on a site in the compiled channel. -/
def gateUses (c : Sequence D Y Z) (i : Ω) : ℕ := LocalGate.uses c.localGates i

/-- The total number of gate-site incidences. -/
def gateVolume (c : Sequence D Y Z) : ℕ := (c.localGates.map (fun g => g.support.card)).sum

/-- The number of gates acting on at least one site. -/
def nontrivialGateCount (c : Sequence D Y Z) : ℕ :=
  c.localGates.countP (fun g => decide g.support.Nonempty)

/-- Serialization of parallel layers does not change how often a site is used:
each layer of the original parallel circuit that touches the site contributes
exactly one gate. -/
theorem gateUses_eq_siteActivity (c : Sequence D Y Z) (i : Ω) :
    c.gateUses i = siteActivity c.geometric i := by
  induction c with
  | nil => rfl
  | cons p t ih =>
    change LocalGate.uses (List.ofFn p.gate ++ t.localGates) i =
      siteActivity (p.layer :: t.geometric) i
    rw [LocalGate.uses_append, siteActivity_cons]
    change _ + t.gateUses i = _
    rw [ih]
    by_cases h : ∃ j, i ∈ (p.layer.gate j).support
    · rw [p.uses_of_touched h, ite_eq_left h]
    · rw [p.uses_of_untouched h, ite_eq_right h]

/-- The same count read off the serial physical circuit itself. -/
theorem siteActivity_serialGeometric (c : Sequence D Y Z) (i : Ω) :
    siteActivity c.serialGeometric i = c.gateUses i := by
  rw [serialGeometric_eq, gateUses]
  generalize c.localGates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change siteActivity (Geometry.CausalSerialization.singleton g.geometric ::
      Geometry.CausalSerialization.serialize (gs.map LocalGate.geometric)) i = _
    rw [siteActivity_cons, ih, LocalGate.uses_cons, Nat.add_comm]
    congr 1
    have hiff : (∃ j : Fin (Geometry.CausalSerialization.singleton g.geometric).count,
        i ∈ ((Geometry.CausalSerialization.singleton g.geometric).gate j).support) ↔
        i ∈ g.support :=
      ⟨fun ⟨_,h⟩ => Finset.mem_coe.mp h,fun h => ⟨⟨0,Nat.one_pos⟩,Finset.mem_coe.mpr h⟩⟩
    by_cases hi : i ∈ g.support
    · rw [ite_eq_left hi, ite_eq_left (hiff.mpr hi)]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hiff.mp h))]

theorem gateVolume_eq_sum (c : Sequence D Y Z) : c.gateVolume = ∑ i ∈ W, c.gateUses i :=
  LocalGate.sum_card_support c.localGates

theorem nontrivialGateCount_le_gateVolume (c : Sequence D Y Z) :
    c.nontrivialGateCount ≤ c.gateVolume := LocalGate.countP_nonempty_le c.localGates

/-- A uniform per-site bound gives a total bound linear in the number of
sites of the host. No density or volume assumption enters. -/
theorem gateVolume_le (c : Sequence D Y Z) {B : ℕ} (h : ∀ i ∈ W, c.gateUses i ≤ B) :
    c.gateVolume ≤ B * W.card := by
  rw [gateVolume_eq_sum, Nat.mul_comm]
  simpa using Finset.sum_le_card_nsmul W _ B h

theorem nontrivialGateCount_le (c : Sequence D Y Z) {B : ℕ} (h : ∀ i ∈ W, c.gateUses i ≤ B) :
    c.nontrivialGateCount ≤ B * W.card :=
  c.nontrivialGateCount_le_gateVolume.trans (c.gateVolume_le h)

end Sequence
end LayerPlan
end ExtendibilityPaper.PatchCircuit

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.gateUses_eq_siteActivity,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.siteActivity_serialGeometric,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.gateVolume_le,
      ``ExtendibilityPaper.PatchCircuit.LayerPlan.Sequence.nontrivialGateCount_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
