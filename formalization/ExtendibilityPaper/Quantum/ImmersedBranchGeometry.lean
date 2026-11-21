import ExtendibilityPaper.Quantum.ImmersedBranchSites
import ExtendibilityPaper.Quantum.MicroRecipeAmbient
import ExtendibilityPaper.Geometry.MicroRecipeGate
import ExtendibilityPaper.Geometry.CircuitTransfer

/-!
# Source geometry and the literal occurrence gates

Geometric source regions select occurrences by their source point. A physical
configuration on one ball section selects the intersection of that section's
patch with the physical preimage, retaining its branch label. Its finite gate
has exactly the support, input, and output of this source geometric gate.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

universe u v w

variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P]

namespace Source

/-- Forget the physical label, retaining the actual point of the immersed source. -/
def sourcePoint (s : Source H P) (o : s.Occurrence) : P := o.val.2

def occurrenceGate (s : Source H P) (g : Geometry.Gate P) : Geometry.Gate s.Occurrence :=
  g.pullback s.sourcePoint

def occurrenceLayer (s : Source H P) (L : Geometry.Layer P) : Geometry.Layer s.Occurrence :=
  L.pullback s.sourcePoint

def occurrenceCircuit (s : Source H P) (C : Geometry.Circuit P) :
    Geometry.Circuit s.Occurrence := C.pullback s.sourcePoint

@[simp] theorem occurrenceLayer_gate (s : Source H P) (L : Geometry.Layer P)
    (i : Fin L.count) : (s.occurrenceLayer L).gate i = s.occurrenceGate (L.gate i) := rfl

@[simp] theorem occurrenceCircuit_length (s : Source H P) (C : Geometry.Circuit P) :
    (s.occurrenceCircuit C).length = C.length := List.length_map _

variable [CompactSpace P]

@[simp] theorem coe_regionSites (s : Source H P) (V : Set P) :
    (s.regionSites V : Set s.Occurrence) = s.sourcePoint ⁻¹' V := by
  ext i
  exact s.mem_regionSites V i

@[simp] theorem occurrenceGate_support (s : Source H P) (g : Geometry.Gate P) :
    (s.occurrenceGate g).support = (s.regionSites g.support : Set s.Occurrence) :=
  (s.coe_regionSites g.support).symm

@[simp] theorem occurrenceGate_input (s : Source H P) (g : Geometry.Gate P) :
    (s.occurrenceGate g).input = (s.regionSites g.input : Set s.Occurrence) :=
  (s.coe_regionSites g.input).symm

@[simp] theorem occurrenceGate_output (s : Source H P) (g : Geometry.Gate P) :
    (s.occurrenceGate g).output = (s.regionSites g.output : Set s.Occurrence) :=
  (s.coe_regionSites g.output).symm

/-- A literal source gate transformation restricts to all source occurrences. -/
theorem occurrenceGate_transforms (s : Source H P) {g : Geometry.Gate P}
    {V Z : Set P} (h : g.Transforms V Z) :
    (s.occurrenceGate g).Transforms (s.regionSites V) (s.regionSites Z) := by
  rw [s.coe_regionSites, s.coe_regionSites]
  exact h.pullback s.sourcePoint

/-- The same parallel layer acts on the complete occurrence sets, with its
gate count and branch-specific supports unchanged. -/
theorem occurrenceLayer_transforms (s : Source H P) {L : Geometry.Layer P}
    {V Z : Set P} (h : L.Transforms V Z) :
    (s.occurrenceLayer L).Transforms (s.regionSites V) (s.regionSites Z) := by
  rw [s.coe_regionSites, s.coe_regionSites]
  exact h.pullback s.sourcePoint

/-- Every chronological intermediate source region is pulled back to its
actual finite occurrence set by the circuit transformation proof. -/
theorem occurrenceCircuit_transforms (s : Source H P) {C : Geometry.Circuit P}
    {V Z : Set P} (h : C.Transforms V Z) :
    (s.occurrenceCircuit C).Transforms (s.regionSites V) (s.regionSites Z) := by
  rw [s.coe_regionSites, s.coe_regionSites]
  exact h.pullback s.sourcePoint

end Source

namespace BallSection

variable {s : Source H P} {center : E} {r : ℝ}

/-- The branch-restricted preimage is precisely the image under the chosen
section, not the union of all sheets over the physical region. -/
theorem patch_inter_preimage_eq_section_image (b : BallSection s center r) (V : Set E) :
    b.patch ∩ s.map ⁻¹' V = b.section '' ((Subtype.val : Metric.ball center r → E) ⁻¹' V) := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, by simpa only [Set.mem_preimage, b.right_inverse] using hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, by simpa only [Set.mem_preimage, b.right_inverse] using hx⟩

/-- A physical gate on one chosen branch, explicitly excluding every other
source sheet over the same physical sites. -/
def sourceGate (b : BallSection s center r) (g : Geometry.Gate E) : Geometry.Gate P where
  support := b.patch ∩ s.map ⁻¹' g.support
  input := b.patch ∩ s.map ⁻¹' g.input
  output := b.patch ∩ s.map ⁻¹' g.output
  input_subset := fun _ hx => ⟨hx.1, g.input_subset hx.2⟩
  output_subset := fun _ hx => ⟨hx.1, g.output_subset hx.2⟩

theorem sourceGate_transforms (b : BallSection s center r) {g : Geometry.Gate E}
    {Y Z : Set E} (h : g.Transforms Y Z) :
    (b.sourceGate g).Transforms (b.patch ∩ s.map ⁻¹' Y) (b.patch ∩ s.map ⁻¹' Z) := by
  refine ⟨fun _ hx => ⟨hx.1, h.1 hx.2⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨hx.1.1, h.2.1 ⟨hx.1.2, hx.2.2⟩⟩
  · intro x hx
    have hs : s.map x ∉ g.support := fun hs => hx.2 ⟨hx.1.1, hs⟩
    exact ⟨⟨hx.1.1, (h.2.2 ⟨hx.1.2, hs⟩).1⟩, hx.2⟩

variable [ProperSpace E] [CompactSpace P]

omit [ProperSpace E] in
/-- Membership-based version of literal branch selection, useful for
physical configurations whose finite parts were already constructed. -/
theorem pullSites_eq_regionSites_of_mem_iff (b : BallSection s center r)
    (t : Finset H.Site) (V : Set E) (ht : ∀ i, i ∈ t ↔ H.position i ∈ V) :
    b.pullSites t = s.regionSites (b.patch ∩ s.map ⁻¹' V) := by
  ext i
  simp only [mem_pullSites, s.mem_regionSites, ht, Set.mem_inter_iff, Set.mem_preimage,
    i.property]

/-- The actual geometric support/input/output of the pulled finite configuration. -/
def pullConfigurationGate (b : BallSection s center r)
    (p : FiniteLocalAxioms.Configuration H.Site) : Geometry.Gate s.Occurrence where
  support := (b.pullConfiguration p).support
  input := (b.pullConfiguration p).input
  output := (b.pullConfiguration p).output
  input_subset := fun _ hx => (b.pullConfiguration p).input_subset hx
  output_subset := fun _ hx => (b.pullConfiguration p).output_subset hx

variable (b : BallSection s center r) (q : Geometry.MicroRecipe.Configuration E)
    (hq : Bornology.IsBounded q.support)

theorem pullConfiguration_ambient_B :
    (b.pullConfiguration (q.ambientConfiguration H hq)).B =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.B) :=
  b.pullSites_eq_regionSites_of_mem_iff _ _ (q.mem_ambientConfiguration_B H hq)

theorem pullConfiguration_ambient_C :
    (b.pullConfiguration (q.ambientConfiguration H hq)).C =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.C) :=
  b.pullSites_eq_regionSites_of_mem_iff _ _ (q.mem_ambientConfiguration_C H hq)

theorem pullConfiguration_ambient_D :
    (b.pullConfiguration (q.ambientConfiguration H hq)).D =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.D) :=
  b.pullSites_eq_regionSites_of_mem_iff _ _ (q.mem_ambientConfiguration_D H hq)

theorem pullConfiguration_ambient_E :
    (b.pullConfiguration (q.ambientConfiguration H hq)).E =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.E) :=
  b.pullSites_eq_regionSites_of_mem_iff _ _ (q.mem_ambientConfiguration_E H hq)

theorem pullSites_ambientConfiguration_support :
    b.pullSites (q.ambientConfiguration H hq).support =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.support) := by
  rw [q.ambientConfiguration_support H hq]
  exact b.pullSites_regionSites q.support hq

theorem pullSites_ambientConfiguration_input :
    b.pullSites (q.ambientConfiguration H hq).input =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.input) :=
  b.pullSites_eq_regionSites_of_mem_iff _ _ (q.mem_ambientConfiguration_input H hq)

theorem pullSites_ambientConfiguration_output :
    b.pullSites (q.ambientConfiguration H hq).output =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.output) :=
  b.pullSites_eq_regionSites_of_mem_iff _ _ (q.mem_ambientConfiguration_output H hq)

theorem pullConfiguration_ambient_support :
    (b.pullConfiguration (q.ambientConfiguration H hq)).support =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.support) := by
  rw [b.pullConfiguration_support, b.pullSites_ambientConfiguration_support q hq]

theorem pullConfiguration_ambient_input :
    (b.pullConfiguration (q.ambientConfiguration H hq)).input =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.input) := by
  rw [b.pullConfiguration_input, b.pullSites_ambientConfiguration_input q hq]

theorem pullConfiguration_ambient_output :
    (b.pullConfiguration (q.ambientConfiguration H hq)).output =
      s.regionSites (b.patch ∩ s.map ⁻¹' q.output) := by
  rw [b.pullConfiguration_output, b.pullSites_ambientConfiguration_output q hq]

/-- These three set identities are directly usable by the geometric layer
compiler's support, input, and output matching fields. -/
theorem coe_pullSites_ambientConfiguration_support :
    (b.pullSites (q.ambientConfiguration H hq).support : Set s.Occurrence) =
      (s.occurrenceGate (b.sourceGate q.toGate)).support := by
  rw [b.pullSites_ambientConfiguration_support q hq, s.occurrenceGate_support]
  rfl

theorem coe_pullSites_ambientConfiguration_input :
    (b.pullSites (q.ambientConfiguration H hq).input : Set s.Occurrence) =
      (s.occurrenceGate (b.sourceGate q.toGate)).input := by
  rw [b.pullSites_ambientConfiguration_input q hq, s.occurrenceGate_input]
  rfl

theorem coe_pullSites_ambientConfiguration_output :
    (b.pullSites (q.ambientConfiguration H hq).output : Set s.Occurrence) =
      (s.occurrenceGate (b.sourceGate q.toGate)).output := by
  rw [b.pullSites_ambientConfiguration_output q hq, s.occurrenceGate_output]
  rfl

private theorem gate_eq_of_parts {X : Type*} {g h : Geometry.Gate X}
    (hs : g.support = h.support) (hi : g.input = h.input) (ho : g.output = h.output) :
    g = h := by
  cases g
  cases h
  cases hs
  cases hi
  cases ho
  rfl

/-- Equality of actual gates, not merely a containment of their physical
positions. It retains each source occurrence and the chosen branch. -/
theorem pullConfigurationGate_ambient_eq_occurrenceGate :
    b.pullConfigurationGate (q.ambientConfiguration H hq) =
      s.occurrenceGate (b.sourceGate q.toGate) := by
  apply gate_eq_of_parts
  · change ((b.pullConfiguration (q.ambientConfiguration H hq)).support :
      Set s.Occurrence) = _
    rw [b.pullConfiguration_support]
    exact b.coe_pullSites_ambientConfiguration_support q hq
  · change ((b.pullConfiguration (q.ambientConfiguration H hq)).input :
      Set s.Occurrence) = _
    rw [b.pullConfiguration_input]
    exact b.coe_pullSites_ambientConfiguration_input q hq
  · change ((b.pullConfiguration (q.ambientConfiguration H hq)).output :
      Set s.Occurrence) = _
    rw [b.pullConfiguration_output]
    exact b.coe_pullSites_ambientConfiguration_output q hq

end BallSection
end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.Source.coe_regionSites,
      ``ExtendibilityPaper.ImmersedConstraints.Source.occurrenceGate_transforms,
      ``ExtendibilityPaper.ImmersedConstraints.Source.occurrenceLayer_transforms,
      ``ExtendibilityPaper.ImmersedConstraints.Source.occurrenceCircuit_transforms,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.patch_inter_preimage_eq_section_image,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.sourceGate_transforms,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfiguration_ambient_B,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfiguration_ambient_C,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfiguration_ambient_D,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfiguration_ambient_E,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.coe_pullSites_ambientConfiguration_support,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.coe_pullSites_ambientConfiguration_input,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.coe_pullSites_ambientConfiguration_output,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.pullConfigurationGate_ambient_eq_occurrenceGate] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
