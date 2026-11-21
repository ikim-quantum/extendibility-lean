import ExtendibilityPaper.Quantum.ImmersedConstraintsBasic
import ExtendibilityPaper.Quantum.BallData
import ExtendibilityPaper.Quantum.FiniteSystemGates
import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy

/-!
# Physical ball references on individual immersed source branches

A ball section is a genuine open embedded branch of the source map. Its
patch is the range of that section in the source, not the full physical
preimage of the ball. The occurrence-to-label equivalence therefore retains
all distinctions between different source sheets.

The reference is transported from the supplied, originally admitted data
ball by an explicit tensor-coordinate equivalence. No outer quantum witness
or global quantum state is part of these definitions.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

universe u v w

variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P]

/-- A physical ball lifted to one open embedded branch of the source. -/
structure BallSection (s : Source H P) (center : E) (r : ℝ) where
  «section» : ↥(Metric.ball center r) → P
  isOpenEmbedding_section : Topology.IsOpenEmbedding «section»
  right_inverse : ∀ x, s.map («section» x) = x.val

namespace BallSection

variable {s : Source H P} {center : E} {r : ℝ}

theorem continuous_section (b : BallSection s center r) : Continuous b.section :=
  b.isOpenEmbedding_section.continuous

theorem section_injective (b : BallSection s center r) : Function.Injective b.section :=
  b.isOpenEmbedding_section.injective

/-- The chosen source branch, with no other sheets over the physical ball. -/
def patch (b : BallSection s center r) : Set P := Set.range b.section

theorem isOpen_patch (b : BallSection s center r) : IsOpen b.patch :=
  b.isOpenEmbedding_section.isOpen_range

theorem map_mem_ball (b : BallSection s center r) {p : P} (hp : p ∈ b.patch) :
    s.map p ∈ Metric.ball center r := by
  obtain ⟨x, rfl⟩ := hp
  rw [b.right_inverse]
  exact x.property

theorem map_injective_on_patch (b : BallSection s center r) : Set.InjOn s.map b.patch := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have h : x = y := Subtype.ext (by simpa only [b.right_inverse] using hxy)
  exact congrArg b.section h

variable [ProperSpace E] [CompactSpace P]

/-- The physical label of a selected source occurrence lies in the ball. -/
def physicalLabel (b : BallSection s center r) (i : s.regionSites b.patch) :
    H.regionSites (Metric.ball center r) Metric.isBounded_ball :=
  ⟨i.val.val.1, (H.mem_regionSites _ _ _).mpr
    (i.val.property ▸ b.map_mem_ball ((s.mem_regionSites b.patch i.val).mp i.property))⟩

/-- The point of the physical ball occupied by a physical spin label. -/
def physicalPoint (i : H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    ↥(Metric.ball center r) :=
  ⟨H.position i.val, (H.mem_regionSites _ _ _).mp i.property⟩

/-- Lift one physical label to its occurrence on this branch. -/
def liftPhysical (b : BallSection s center r)
    (i : H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    s.regionSites b.patch :=
  ⟨H.occurrence s.map i.val (b.section (physicalPoint i)) (b.right_inverse (physicalPoint i)),
    (s.mem_regionSites b.patch _).mpr ⟨physicalPoint i, rfl⟩⟩

/-- A bijection of this branch's occurrences with all physical labels in the
ball. Other occurrences at the same physical labels remain outside this patch. -/
def occurrenceEquiv (b : BallSection s center r) :
    s.regionSites b.patch ≃ H.regionSites (Metric.ball center r) Metric.isBounded_ball where
  toFun := b.physicalLabel
  invFun := b.liftPhysical
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · obtain ⟨x, hx⟩ := (s.mem_regionSites b.patch i.val).mp i.property
      have hpos : x.val = H.position i.val.val.1 := by
        rw [← b.right_inverse x, hx]
        exact i.val.property
      have hpoint : physicalPoint (b.physicalLabel i) = x := Subtype.ext hpos.symm
      change b.section (physicalPoint (b.physicalLabel i)) = i.val.val.2
      rw [hpoint]
      exact hx
  right_inv i := by
    apply Subtype.ext
    rfl

@[simp] theorem occurrenceEquiv_label (b : BallSection s center r)
    (i : s.regionSites b.patch) : (b.occurrenceEquiv i).val = i.val.val.1 := rfl

@[simp] theorem occurrenceEquiv_symm_label (b : BallSection s center r)
    (i : H.regionSites (Metric.ball center r) Metric.isBounded_ball) :
    (b.occurrenceEquiv.symm i).val.val.1 = i.val := rfl

/-- The tensor basis equivalence changes occurrence coordinates but leaves
each physical spin's own Hilbert-space basis unchanged. -/
def basisEquiv (b : BallSection s center r) :
    s.RegionBasis b.patch ≃ H.RegionBasis (Metric.ball center r) Metric.isBounded_ball :=
  Equiv.piCongrLeft' (fun i : s.regionSites b.patch => s.localBasis i.val) b.occurrenceEquiv

def toPhysical (b : BallSection s center r) :
    QChannel (s.RegionBasis b.patch)
      (H.RegionBasis (Metric.ball center r) Metric.isBounded_ball) :=
  QChannel.reindex b.basisEquiv

def fromPhysical (b : BallSection s center r) :
    QChannel (H.RegionBasis (Metric.ball center r) Metric.isBounded_ball)
      (s.RegionBasis b.patch) :=
  QChannel.reindex b.basisEquiv.symm

@[simp] theorem fromPhysical_toPhysical (b : BallSection s center r)
    (ρ : s.RegionState b.patch) :
    b.fromPhysical.mapState (b.toPhysical.mapState ρ) = ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply b.basisEquiv.symm ρ.val

@[simp] theorem toPhysical_fromPhysical (b : BallSection s center r)
    (ρ : H.RegionState (Metric.ball center r) Metric.isBounded_ball) :
    b.toPhysical.mapState (b.fromPhysical.mapState ρ) = ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply b.basisEquiv ρ.val

/-- The occurrence-coordinate identification preserves actual vector purity. -/
theorem toPhysical_preserves_purity (b : BallSection s center r)
    (ρ : s.RegionState b.patch) (hρ : LocalPurifiabilityEntropy.IsPure ρ) :
    LocalPurifiabilityEntropy.IsPure (b.toPhysical.mapState ρ) :=
  hρ.relabel b.basisEquiv

theorem fromPhysical_preserves_purity (b : BallSection s center r)
    (ρ : H.RegionState (Metric.ball center r) Metric.isBounded_ball)
    (hρ : LocalPurifiabilityEntropy.IsPure ρ) :
    LocalPurifiabilityEntropy.IsPure (b.fromPhysical.mapState ρ) :=
  hρ.relabel b.basisEquiv.symm

variable {U : Set E} {R : ℝ}

/-- Transport the actual smaller-ball density matrix to the selected branch.
Admission is retained at the original data radius, not inferred from sites. -/
def reference (b : BallSection s center r) (data : BallDataOn H U R)
    (hr : r ≤ R) (hc : Metric.ball center R ⊆ U) : s.RegionState b.patch :=
  b.fromPhysical.mapState (data.reference r hr center hc)

/-- Reading the branch reference physically returns the supplied ball reference. -/
@[simp] theorem toPhysical_reference (b : BallSection s center r)
    (data : BallDataOn H U R) (hr : r ≤ R) (hc : Metric.ball center R ⊆ U) :
    b.toPhysical.mapState (b.reference data hr hc) = data.reference r hr center hc :=
  b.toPhysical_fromPhysical _

/-- Two distinct lifted source points remain distinct occurrences even when
the same physical label belongs to both branches. -/
theorem lifts_ne_of_source_ne (b d : BallSection s center r)
    (i : H.regionSites (Metric.ball center r) Metric.isBounded_ball)
    (hne : b.section (physicalPoint i) ≠ d.section (physicalPoint i)) :
    (b.liftPhysical i).val ≠ (d.liftPhysical i).val := by
  intro he
  exact hne (congrArg (fun p : s.Occurrence => p.val.2) he)

end BallSection

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.occurrenceEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.basisEquiv,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.fromPhysical_toPhysical,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.toPhysical_fromPhysical,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.toPhysical_preserves_purity,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.fromPhysical_preserves_purity,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.toPhysical_reference,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.lifts_ne_of_source_ne] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
