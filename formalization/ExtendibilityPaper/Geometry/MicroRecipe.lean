import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Concrete microscopic graph recipes

Two graph disks meeting on their common boundary specify an actual bounded
lens. The interior is defined by the two height inequalities; it is not an
independent set supplied by a caller. All neighborhoods are taken in the
physical target metric.

The graph subclass is used to build standard local gates. The separate
identification with the manuscript's arbitrary linking-number definition is
not asserted here.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

/-- Four pairwise disjoint regions with their literal BCDE interpretation. -/
structure Configuration (X : Type*) where
  B : Set X
  C : Set X
  D : Set X
  E : Set X
  disjoint_BC : Disjoint B C
  disjoint_BD : Disjoint B D
  disjoint_BE : Disjoint B E
  disjoint_CD : Disjoint C D
  disjoint_CE : Disjoint C E
  disjoint_DE : Disjoint D E

namespace Configuration

variable {X : Type*}

def support (q : Configuration X) : Set X := q.B ∪ q.C ∪ q.D ∪ q.E
def input (q : Configuration X) : Set X := q.B ∪ q.E
def output (q : Configuration X) : Set X := q.B ∪ q.C
def discardedSide (q : Configuration X) : Set X := q.D ∪ q.E

/-- The four inclusions in manuscript equation `g_mono`. -/
structure Stronger (p q : Configuration X) : Prop where
  input_subset : p.input ⊆ q.input
  discarded_subset : p.discardedSide ⊆ q.discardedSide
  interior_subset : q.C ⊆ p.C
  support_subset : p.support ⊆ q.support

theorem Stronger.refl (q : Configuration X) : Stronger q q :=
  ⟨Set.Subset.refl _, Set.Subset.refl _, Set.Subset.refl _, Set.Subset.refl _⟩

theorem Stronger.trans {p q r : Configuration X}
    (hpq : Stronger p q) (hqr : Stronger q r) : Stronger p r :=
  ⟨hpq.input_subset.trans hqr.input_subset,
    hpq.discarded_subset.trans hqr.discarded_subset,
    hqr.interior_subset.trans hpq.interior_subset,
    hpq.support_subset.trans hqr.support_subset⟩

end Configuration

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual linear coordinate chart into the physical ambient space. The
horizontal inclusion is isometric and the vertical coordinate has unit length.
Normal orthogonal coordinates are an important instance of these data. -/
structure GraphFrame where
  chart : (E × ℝ) ≃L[ℝ] F
  horizontal_isometry : Isometry (fun x : E => chart (x, 0))
  vertical_unit : ‖chart (0, 1)‖ = 1

/-- Two near-flat graph disks with exactly the boundary gluing and interior
separation needed for a sphere. The half-Lipschitz bounds are literal. -/
structure GraphLens where
  lower : E → ℝ
  upper : E → ℝ
  lower_lipschitz : LipschitzWith (1 / 2) lower
  upper_lipschitz : LipschitzWith (1 / 2) upper
  boundary_eq : ∀ x : E, ‖x‖ = 1 → lower x = upper x
  interior_lt : ∀ x : E, ‖x‖ < 1 → lower x < upper x

variable {E F}

namespace GraphLens

/-- The lower and upper closed graph disks in the coordinate chart. -/
def lowerSheet (g : GraphLens E) : Set (E × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ p.2 = g.lower p.1}

def upperSheet (g : GraphLens E) : Set (E × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ p.2 = g.upper p.1}

/-- The genuinely enclosed graph lens. -/
def interior (g : GraphLens E) : Set (E × ℝ) :=
  {p | ‖p.1‖ < 1 ∧ g.lower p.1 < p.2 ∧ p.2 < g.upper p.1}

/-- Translation and physical length scaling of the chart. -/
def physicalMap (f : GraphFrame E F) (center : F) (r : ℝ) (p : E × ℝ) : F :=
  center + r • f.chart p

def physicalLower (g : GraphLens E) (f : GraphFrame E F) (center : F) (r : ℝ) : Set F :=
  physicalMap f center r '' g.lowerSheet

def physicalUpper (g : GraphLens E) (f : GraphFrame E F) (center : F) (r : ℝ) : Set F :=
  physicalMap f center r '' g.upperSheet

def physicalInterior (g : GraphLens E) (f : GraphFrame E F) (center : F) (r : ℝ) : Set F :=
  physicalMap f center r '' g.interior

/-- The literal BCDE partition specified by the two thickened hemispheres. -/
def configuration (g : GraphLens E) (f : GraphFrame E F) (center : F) (r a : ℝ) :
    Configuration F := by
  let L := Metric.thickening a (g.physicalLower f center r)
  let U := Metric.thickening a (g.physicalUpper f center r)
  refine ⟨L \ U, g.physicalInterior f center r \ (L ∪ U), U \ L, L ∩ U,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Set.disjoint_left.mpr <;> intro x hx hy <;> simp_all

@[simp] theorem configuration_input (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) :
    (g.configuration f center r a).input =
      Metric.thickening a (g.physicalLower f center r) := by
  ext x
  simp only [Configuration.input, configuration, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff]
  tauto

@[simp] theorem configuration_discardedSide (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) :
    (g.configuration f center r a).discardedSide =
      Metric.thickening a (g.physicalUpper f center r) := by
  ext x
  simp only [Configuration.discardedSide, configuration, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff]
  tauto

theorem configuration_support (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) :
    (g.configuration f center r a).support =
      g.physicalInterior f center r ∪
        Metric.thickening a (g.physicalLower f center r) ∪
        Metric.thickening a (g.physicalUpper f center r) := by
  ext x
  simp only [Configuration.support, configuration, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff]
  tauto

end GraphLens

end ExtendibilityPaper.Geometry.MicroRecipe
