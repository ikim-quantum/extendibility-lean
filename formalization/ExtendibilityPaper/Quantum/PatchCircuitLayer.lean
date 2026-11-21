import ExtendibilityPaper.Quantum.PatchCircuit
import Mathlib.Data.List.OfFn

noncomputable section
namespace ExtendibilityPaper.PatchCircuit
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z : Finset Ω} {ι : Type*}

/-- A reusable patch-local gate, before choosing its available source. -/
structure LocalGate (D : LocalConstraints H W ι) where
  query : ι
  input : Finset Ω
  output : Finset Ω
  input_subset : input ⊆ D.patch query
  output_subset : output ⊆ D.patch query
  recovery : QChannel (Basis H input) (Basis H output)
  recovers : RecoveryFor (D.reference query)
    (restriction input_subset) (restriction output_subset) recovery

namespace LocalGate
variable {D : LocalConstraints H W ι}

def support (g : LocalGate D) : Finset Ω := D.patch g.query
def maxOutput (g : LocalGate D) (Y : Finset Ω) : Finset Ω := (Y \ g.support) ∪ g.output

theorem maxOutput_subset (g : LocalGate D) (hY : Y ⊆ W) : g.maxOutput Y ⊆ W :=
  Finset.union_subset (Finset.sdiff_subset.trans hY) (g.output_subset.trans (D.patch_subset _))

def step (g : LocalGate D) (hY : Y ⊆ W) (hinput : g.input ⊆ Y) :
    Step D Y (g.maxOutput Y) where
  geometry := {
    query := g.query, input := g.input, output := g.output,
    input_subset := g.input_subset, output_subset := g.output_subset,
    input_available := hinput, target_available := Finset.Subset.refl _ }
  source_subset := hY
  target_subset := g.maxOutput_subset hY
  recovery := g.recovery
  recovers := g.recovers

def runMax : List (LocalGate D) → Finset Ω → Finset Ω
  | [], Y => Y
  | g :: gs, Y => runMax gs (g.maxOutput Y)

/-- Serialize disjoint patches: the previous maximal gate output preserves
every remaining gate's available input. -/
def serialize (gs : List (LocalGate D))
    (hdis : gs.Pairwise (fun g k => Disjoint g.support k.support))
    {Y : Finset Ω} (hY : Y ⊆ W) (hin : ∀ g ∈ gs, g.input ⊆ Y) :
    Circuit D Y (runMax gs Y) := by
  induction gs generalizing Y with
  | nil => exact .nil hY
  | cons g gs ih =>
    have hd := List.pairwise_cons.mp hdis
    refine .cons (g.step hY (hin g (by simp)))
      (ih hd.2 (g.maxOutput_subset hY) ?_)
    intro k hk
    exact disjoint_input_survives (hd.1 k hk) k.input_subset (hin k (by simp [hk]))

theorem survives_outside {gs : List (LocalGate D)} {x : Ω}
    (hout : ∀ g ∈ gs, x ∉ g.support) (hx : x ∈ Y) : x ∈ runMax gs Y := by
  induction gs generalizing Y with
  | nil => exact hx
  | cons g gs ih =>
    apply ih (fun k hk => hout k (by simp [hk]))
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hout g (by simp)⟩)

theorem output_survives {gs : List (LocalGate D)}
    (hdis : gs.Pairwise (fun g k => Disjoint g.support k.support))
    {g : LocalGate D} (hg : g ∈ gs) {x : Ω} (hx : x ∈ g.output) :
    x ∈ runMax gs Y := by
  induction gs generalizing Y with
  | nil => simp at hg
  | cons k gs ih =>
    have hd := List.pairwise_cons.mp hdis
    rcases List.mem_cons.mp hg with he | hg
    · subst g
      apply survives_outside (gs := gs)
      · intro g hg hxs
        exact Finset.disjoint_left.mp (hd.1 g hg) (k.output_subset hx) hxs
      · exact Finset.mem_union_right _ hx
    · exact ih hd.2 hg

/-- The maximal sequential output contains every target allowed by the parallel gate. -/
theorem target_subset_runMax (gs : List (LocalGate D))
    (hdis : gs.Pairwise (fun g k => Disjoint g.support k.support))
    (hout : ∀ g ∈ gs, ∀ x ∈ Z, x ∈ g.support → x ∈ g.output)
    (hexterior : ∀ x ∈ Z, (∀ g ∈ gs, x ∉ g.support) → x ∈ Y) :
    Z ⊆ runMax gs Y := by
  intro x hx
  by_cases hh : ∃ g ∈ gs, x ∈ g.support
  · obtain ⟨g, hg, hxg⟩ := hh
    exact output_survives hdis hg (hout g hg x hx hxg)
  · have hh' : ∀ g ∈ gs, x ∉ g.support := by simpa using hh
    exact survives_outside hh' (hexterior x hx hh')

end LocalGate

section GeometricLayer
variable {D : LocalConstraints H W ι}

/-- A genuine geometric parallel layer, realized by sequential local CPTP
recoveries and a final partial trace. No simultaneous reconstruction identity
is supplied as an assumption. -/
theorem exists_layer_channel (L : Geometry.Layer Ω)
    (gate : Fin L.count → LocalGate D)
    (hsupport : ∀ i, ((gate i).support : Set Ω) = (L.gate i).support)
    (hinput : ∀ i, ((gate i).input : Set Ω) = (L.gate i).input)
    (houtput : ∀ i, ((gate i).output : Set Ω) = (L.gate i).output)
    (hY : Y ⊆ W) (hZ : Z ⊆ W) (hstep : L.Transforms Y Z) :
    ∃ Φ : QChannel (Basis H Y) (Basis H Z),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes (D.witnessStatesWithAncilla A)
          ((restriction hY).ancilla A) ((restriction hZ).ancilla A) (Φ.ancilla A) := by
  let gs := List.ofFn gate
  have hdis : gs.Pairwise (fun g k => Disjoint g.support k.support) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    have hd := L.disjoint (ne_of_lt hij)
    dsimp only at hd
    rw [← hsupport i, ← hsupport j] at hd
    exact Finset.disjoint_coe.mp hd
  have hchecks := (L.transforms_iff _ _).mp hstep
  have hin : ∀ g ∈ gs, g.input ⊆ Y := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    intro x hx
    exact hchecks.1 i (by simpa only [← hinput i, Finset.mem_coe] using hx)
  let c := LocalGate.serialize gs hdis hY hin
  have htarget : Z ⊆ LocalGate.runMax gs Y := by
    apply LocalGate.target_subset_runMax gs hdis
    · intro g hg x hx hxg
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      have hx' := hchecks.2.1 i ⟨hx, by simpa only [← hsupport i, Finset.mem_coe] using hxg⟩
      simpa only [← houtput i, Finset.mem_coe] using hx'
    · intro x hx hxout
      apply (hchecks.2.2 ⟨hx, ?_⟩).1
      intro hh
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hh
      apply hxout (gate i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simpa only [← hsupport i, Finset.mem_coe] using hi
  refine ⟨(restriction htarget).comp c.channel, ?_⟩
  intro A _ _ σ hσ
  rw [QChannel.mapState_ancilla_comp, c.realizes_ancilla A σ hσ]
  exact restriction_comp_ancilla_state A _ _ _

end GeometricLayer

end ExtendibilityPaper.PatchCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.LocalGate.serialize,
      ``ExtendibilityPaper.PatchCircuit.LocalGate.target_subset_runMax,
      ``ExtendibilityPaper.PatchCircuit.exists_layer_channel] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
