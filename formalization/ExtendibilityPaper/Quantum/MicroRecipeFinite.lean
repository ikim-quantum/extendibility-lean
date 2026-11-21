import ExtendibilityPaper.Geometry.MicroRecipe
import ExtendibilityPaper.Quantum.MicroMonotonicity

/-!
# Geometric microscopic configurations on actual finite sites

A location map selects the physical sites in each of the four geometric
regions. Selection is relative to the supplied finite source `V`; in
particular, this construction clips the configuration to `V`. It does not
assert that an unbounded ambient configuration is contained in that source.

Disjointness and all four geometric monotonicity inclusions survive this
selection. Consequently the finite quantum monotonicity theorem applies to
the actual density-matrix marginals of the selected configurations.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {Ω X : Type*}

/-- Sites of a finite source whose physical locations belong to a region. -/
def sites (V : Finset Ω) (location : Ω → X) (U : Set X) : Finset Ω := by
  classical
  exact V.filter fun i => location i ∈ U

@[simp]
theorem mem_sites {V : Finset Ω} {location : Ω → X} {U : Set X} {i : Ω} :
    i ∈ sites V location U ↔ i ∈ V ∧ location i ∈ U := by
  classical
  exact Finset.mem_filter

theorem sites_subset (V : Finset Ω) (location : Ω → X) (U : Set X) :
    sites V location U ⊆ V := fun _ hi => (mem_sites.mp hi).1

theorem sites_mono (V : Finset Ω) (location : Ω → X) {U W : Set X}
    (h : U ⊆ W) : sites V location U ⊆ sites V location W := by
  intro i hi
  exact mem_sites.mpr ⟨(mem_sites.mp hi).1, h (mem_sites.mp hi).2⟩

variable [DecidableEq Ω]

@[simp]
theorem sites_union (V : Finset Ω) (location : Ω → X) (U W : Set X) :
    sites V location (U ∪ W) = sites V location U ∪ sites V location W := by
  ext i
  simp only [mem_sites, Set.mem_union, Finset.mem_union]
  tauto

omit [DecidableEq Ω] in
theorem sites_disjoint (V : Finset Ω) (location : Ω → X) {U W : Set X}
    (h : Disjoint U W) : Disjoint (sites V location U) (sites V location W) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Set.disjoint_left.mp h (mem_sites.mp hi).2 (mem_sites.mp hj).2

namespace Configuration

/-- The four physical site sets selected by a geometric configuration. -/
def toFinite (q : Configuration X) (V : Finset Ω) (location : Ω → X) :
    FiniteLocalAxioms.Configuration Ω where
  B := sites V location q.B
  C := sites V location q.C
  D := sites V location q.D
  E := sites V location q.E
  disjoint_BC := sites_disjoint V location q.disjoint_BC
  disjoint_BD := sites_disjoint V location q.disjoint_BD
  disjoint_BE := sites_disjoint V location q.disjoint_BE
  disjoint_CD := sites_disjoint V location q.disjoint_CD
  disjoint_CE := sites_disjoint V location q.disjoint_CE
  disjoint_DE := sites_disjoint V location q.disjoint_DE

@[simp] theorem toFinite_B (q : Configuration X) (V : Finset Ω) (location : Ω → X) :
    (q.toFinite V location).B = sites V location q.B := rfl

@[simp] theorem toFinite_C (q : Configuration X) (V : Finset Ω) (location : Ω → X) :
    (q.toFinite V location).C = sites V location q.C := rfl

@[simp] theorem toFinite_D (q : Configuration X) (V : Finset Ω) (location : Ω → X) :
    (q.toFinite V location).D = sites V location q.D := rfl

@[simp] theorem toFinite_E (q : Configuration X) (V : Finset Ω) (location : Ω → X) :
    (q.toFinite V location).E = sites V location q.E := rfl

@[simp] theorem toFinite_input (q : Configuration X) (V : Finset Ω)
    (location : Ω → X) :
    (q.toFinite V location).input = sites V location q.input := by
  simp [FiniteLocalAxioms.Configuration.input, input]

@[simp] theorem toFinite_output (q : Configuration X) (V : Finset Ω)
    (location : Ω → X) :
    (q.toFinite V location).output = sites V location q.output := by
  simp [FiniteLocalAxioms.Configuration.output, output]

@[simp] theorem toFinite_discardedSide (q : Configuration X) (V : Finset Ω)
    (location : Ω → X) :
    (q.toFinite V location).D ∪ (q.toFinite V location).E =
      sites V location q.discardedSide := by
  simp [discardedSide]

@[simp] theorem toFinite_support (q : Configuration X) (V : Finset Ω)
    (location : Ω → X) :
    (q.toFinite V location).support = sites V location q.support := by
  simp [FiniteLocalAxioms.Configuration.support, support, Finset.union_assoc]

theorem toFinite_support_subset (q : Configuration X) (V : Finset Ω)
    (location : Ω → X) : (q.toFinite V location).support ⊆ V := by
  rw [toFinite_support]
  exact sites_subset V location q.support

/-- All four inclusions transfer, without injectivity of the location map or
any finiteness assumption on the ambient region. -/
theorem Stronger.toFinite {p q : Configuration X} (h : p.Stronger q)
    (V : Finset Ω) (location : Ω → X) :
    (p.toFinite V location).Stronger (q.toFinite V location) := by
  constructor
  · simpa only [toFinite_input] using sites_mono V location h.input_subset
  · simpa only [toFinite_discardedSide] using sites_mono V location h.discarded_subset
  · exact sites_mono V location h.interior_subset
  · simpa only [toFinite_support] using sites_mono V location h.support_subset

open FiniteSystem

variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Geometric monotonicity applied to the actual quantum state on the selected
larger configuration. -/
theorem Stronger.extendible_toFinite {p q : Configuration X} (h : p.Stronger q)
    (V : Finset Ω) (location : Ω → X)
    (σ : QState (Basis H (q.toFinite V location).support))
    (hσ : (p.toFinite V location).Extendible H
      ((p.toFinite V location).reference H (h.toFinite V location).support_subset σ)) :
    (q.toFinite V location).Extendible H σ :=
  (h.toFinite V location).extendible H σ hσ

/-- A reference on the original finite source suffices: both configuration
references are its literal partial traces. -/
theorem Stronger.extendible_reference_toFinite {p q : Configuration X}
    (h : p.Stronger q) (V : Finset Ω) (location : Ω → X)
    (σ : QState (Basis H V))
    (hσ : (p.toFinite V location).Extendible H
      ((p.toFinite V location).reference H (p.toFinite_support_subset V location) σ)) :
    (q.toFinite V location).Extendible H
      ((q.toFinite V location).reference H (q.toFinite_support_subset V location) σ) :=
  (h.toFinite V location).extendible_reference H
    (q.toFinite_support_subset V location) σ hσ

end Configuration

namespace GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A graph recipe produces four disjoint finite sets of actual physical sites. -/
def finiteConfiguration (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) (V : Finset Ω) (location : Ω → F) :
    FiniteLocalAxioms.Configuration Ω :=
  (g.configuration f center r a).toFinite V location

@[simp] theorem finiteConfiguration_input (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) (V : Finset Ω) (location : Ω → F) :
    (g.finiteConfiguration f center r a V location).input =
      sites V location (Metric.thickening a (g.physicalLower f center r)) := by
  simp [finiteConfiguration]

@[simp] theorem finiteConfiguration_discardedSide (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) (V : Finset Ω) (location : Ω → F) :
    (g.finiteConfiguration f center r a V location).D ∪
        (g.finiteConfiguration f center r a V location).E =
      sites V location (Metric.thickening a (g.physicalUpper f center r)) := by
  simp only [finiteConfiguration, Configuration.toFinite_discardedSide,
    configuration_discardedSide]

theorem finiteConfiguration_support (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) (V : Finset Ω) (location : Ω → F) :
    (g.finiteConfiguration f center r a V location).support =
      sites V location (g.physicalInterior f center r ∪
        Metric.thickening a (g.physicalLower f center r) ∪
        Metric.thickening a (g.physicalUpper f center r)) := by
  rw [finiteConfiguration, Configuration.toFinite_support, configuration_support]

end GraphLens

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.toFinite,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.toFinite_support,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.toFinite,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.extendible_reference_toFinite,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.finiteConfiguration_support] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
