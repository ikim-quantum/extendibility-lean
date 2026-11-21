import ExtendibilityPaper.Quantum.PatchReplacement
import ExtendibilityPaper.Geometry.TameGrowthCircuit
import Lean.Util.CollectAxioms

/-!
# Concrete quantum circuits from patch-local recovery certificates

Every step carries finite input/output geometry and a recovery test on the
original local reference. The circuit's reconstruction identity is proved
by induction from those tests, not included among its input assumptions.
One physical CPTP circuit works for every external spectator.
-/

noncomputable section

namespace ExtendibilityPaper.PatchCircuit

open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {W Y Z T : Finset Ω} {ι : Type*}

/-- The only quantum certificate required by a step is local purification recovery. -/
structure Step (D : LocalConstraints H W ι) (Y Z : Finset Ω) where
  geometry : PatchGeometry D Y Z
  source_subset : Y ⊆ W
  target_subset : Z ⊆ W
  recovery : QChannel (Basis H geometry.input) (Basis H geometry.output)
  recovers : RecoveryFor (D.reference geometry.query)
    (restriction geometry.input_subset) (restriction geometry.output_subset) recovery

/-- An actual finite chronological sequence, with matching intermediate regions. -/
inductive Circuit (D : LocalConstraints H W ι) : Finset Ω → Finset Ω → Type _
  | nil {Y : Finset Ω} (hY : Y ⊆ W) : Circuit D Y Y
  | cons {Y Z T : Finset Ω} (step : Step D Y Z) (tail : Circuit D Z T) : Circuit D Y T

namespace Circuit
variable {D : LocalConstraints H W ι}

theorem source_subset {Y Z : Finset Ω} : Circuit D Y Z → Y ⊆ W
  | .nil hY => hY
  | .cons s _ => s.source_subset

theorem target_subset {Y Z : Finset Ω} : Circuit D Y Z → Z ⊆ W
  | .nil hY => hY
  | .cons _ t => t.target_subset

/-- Composition of actual physical patch channels; it has no spectator argument. -/
def channel {Y Z : Finset Ω} : Circuit D Y Z → QChannel (Basis H Y) (Basis H Z)
  | .nil _ => restriction (Finset.Subset.refl _)
  | .cons s t => t.channel.comp (s.geometry.channel s.recovery)

def length {Y Z : Finset Ω} : Circuit D Y Z → ℕ
  | .nil _ => 0
  | .cons _ t => t.length + 1

def append {Y Z T : Finset Ω} (c : Circuit D Y Z) (d : Circuit D Z T) : Circuit D Y T :=
  match c with
  | .nil _ => d
  | .cons s t => .cons s (t.append d)

/-- Physical reconstruction on the same full constrained witness. -/
theorem realizes (c : Circuit D Y Z) :
    Realizes D.witnessStates (restriction c.source_subset)
      (restriction c.target_subset) c.channel := by
  induction c with
  | nil hY =>
    intro σ hσ
    exact restrictState_trans _ _ _
  | cons s t ih =>
    intro σ hσ
    simp only [channel, QChannel.mapState_comp]
    rw [s.geometry.realizes s.source_subset s.target_subset s.recovers σ hσ]
    exact ih σ hσ

/-- The concrete circuit reconstructs the target marginal of the same full
positive witness, retaining every spectator correlation. -/
theorem realizes_ancilla (c : Circuit D Y Z)
    (A : Type*) [Fintype A] [DecidableEq A] :
    Realizes (D.witnessStatesWithAncilla A)
      ((restriction c.source_subset).ancilla A)
      ((restriction c.target_subset).ancilla A) (c.channel.ancilla A) := by
  induction c with
  | nil hY =>
    intro σ hσ
    simp only [channel, restriction_comp_ancilla_state]
  | cons s t ih =>
    intro σ hσ
    simp only [channel, QChannel.mapState_ancilla_comp]
    rw [s.geometry.realizes_ancilla A s.source_subset s.target_subset s.recovers σ hσ]
    exact ih σ hσ

/-- Any two certified circuits with these endpoints agree on admitted inputs. -/
theorem coherent (c d : Circuit D Y Z)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × Basis H Y))
    (hρ : ρ ∈ D.informationConvexWithAncilla A c.source_subset) :
    (c.channel.ancilla A).mapState ρ = (d.channel.ancilla A).mapState ρ :=
  (c.realizes_ancilla A).unique_on_visible (d.realizes_ancilla A) ρ hρ

/-- Preserve a complete joint readout of the spectator and any region present
at both endpoints, even when intermediate gates touch that region. -/
theorem preserves_joint (c : Circuit D Y Z)
    (A : Type*) [Fintype A] [DecidableEq A]
    {K : Finset Ω} (hKY : K ⊆ Y) (hKZ : K ⊆ Z)
    (ρ : QState (A × Basis H Y))
    (hρ : ρ ∈ D.informationConvexWithAncilla A c.source_subset) :
    ((restriction hKZ).ancilla A).mapState ((c.channel.ancilla A).mapState ρ) =
      ((restriction hKY).ancilla A).mapState ρ := by
  apply (c.realizes_ancilla A).preserves_readout
    ((restriction hKY).ancilla A) ((restriction hKZ).ancilla A) ?_ ρ hρ
  intro σ _
  simp only [restriction_comp_ancilla_state]

/-- Forward and reverse concrete circuits induce actual CPTP state-set isomorphisms. -/
def isoWithAncilla (c : Circuit D Y Z) (d : Circuit D Z Y)
    (A : Type*) [Fintype A] [DecidableEq A] :
    ChannelIso (D.informationConvexWithAncilla A c.source_subset)
      (D.informationConvexWithAncilla A c.target_subset) :=
  commonWitnessIso _ _ _ (c.channel.ancilla A) (d.channel.ancilla A)
    (c.realizes_ancilla A) (d.realizes_ancilla A)

/-- Reconstructing from one fixed reference patch gives at most one target
state. This neither assumes nor constructs a nonempty outer witness set. -/
theorem reference_output_subsingleton (i : ι) (c : Circuit D (D.patch i) Y) :
    (D.informationConvex c.target_subset).Subsingleton := by
  rintro ρ ⟨σ, hσ, rfl⟩ τ ⟨ω, hω, rfl⟩
  rw [← c.realizes σ hσ, ← c.realizes ω hω]
  have hseed : (restriction c.source_subset).mapState σ =
      (restriction c.source_subset).mapState ω := (hσ i).trans (hω i).symm
  rw [hseed]

end Circuit

namespace Step
variable {D : LocalConstraints H W ι}

/-- Interpret an actual geometric gate on the finite site set. Its support
is the original constrained patch, not an inferred larger reference. -/
def ofTransforms (q : ι) (input output : Finset Ω)
    (hin : input ⊆ D.patch q) (hout : output ⊆ D.patch q)
    (hY : Y ⊆ W) (hZ : Z ⊆ W)
    (h : (Geometry.Gate.mk (D.patch q : Set Ω) input output
      (by simpa using hin) (by simpa using hout)).Transforms Y Z)
    (R : QChannel (Basis H input) (Basis H output))
    (hR : RecoveryFor (D.reference q) (restriction hin) (restriction hout) R) :
    Step D Y Z where
  geometry := {
    query := q
    input := input
    output := output
    input_subset := hin
    output_subset := hout
    input_available := by
      exact (Geometry.Gate.transforms_iff _ _ _).mp h |>.1
    target_available := by
      have hh := (Geometry.Gate.transforms_iff _ _ _).mp h |>.2
      intro x hx
      have hhx := hh hx
      simpa only [Geometry.Gate.maxOutput, Set.mem_union, Set.mem_sdiff,
        Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff] using hhx }
  source_subset := hY
  target_subset := hZ
  recovery := R
  recovers := hR

end Step

/-- A maximal step with disjoint support cannot erase another gate's input. -/
theorem disjoint_input_survives {P Q I O Y : Finset Ω}
    (hPQ : Disjoint P Q) (hI : I ⊆ Q) (hY : I ⊆ Y) :
    I ⊆ (Y \ P) ∪ O := by
  intro x hx
  apply Finset.mem_union_left
  exact Finset.mem_sdiff.mpr ⟨hY hx, fun hp => Finset.disjoint_left.mp hPQ hp (hI hx)⟩

end ExtendibilityPaper.PatchCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.PatchCircuit.Circuit.channel,
      ``ExtendibilityPaper.PatchCircuit.Circuit.realizes,
      ``ExtendibilityPaper.PatchCircuit.Circuit.realizes_ancilla,
      ``ExtendibilityPaper.PatchCircuit.Circuit.coherent,
      ``ExtendibilityPaper.PatchCircuit.Circuit.preserves_joint,
      ``ExtendibilityPaper.PatchCircuit.Circuit.isoWithAncilla,
      ``ExtendibilityPaper.PatchCircuit.Circuit.reference_output_subsingleton,
      ``ExtendibilityPaper.PatchCircuit.Step.ofTransforms,
      ``ExtendibilityPaper.PatchCircuit.disjoint_input_survives] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
