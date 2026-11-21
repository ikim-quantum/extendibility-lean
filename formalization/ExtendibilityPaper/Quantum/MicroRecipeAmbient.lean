import ExtendibilityPaper.Quantum.MicroRecipeFinite
import ExtendibilityPaper.Quantum.BallConstraints
import ExtendibilityPaper.Geometry.MicroRecipeBounds

/-!
# Entire bounded microscopic configurations in ambient spin systems

The finite source here consists of every physical site in the geometric
support. Thus none of the four regions is clipped. For a graph recipe the
metric `6r` bound produces this source and an enclosing original data ball.
References retain the physical admission condition at the data radius `R`.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

universe u v

namespace Configuration

section Sets
variable {X : Type*}

theorem B_subset_support (q : Configuration X) : q.B ⊆ q.support := by
  intro x hx
  simp only [support, Set.mem_union]
  tauto

theorem C_subset_support (q : Configuration X) : q.C ⊆ q.support := by
  intro x hx
  simp only [support, Set.mem_union]
  tauto

theorem D_subset_support (q : Configuration X) : q.D ⊆ q.support := by
  intro x hx
  simp only [support, Set.mem_union]
  tauto

theorem E_subset_support (q : Configuration X) : q.E ⊆ q.support := by
  intro x hx
  simp only [support, Set.mem_union]
  tauto
end Sets

variable {X : Type u} [MetricSpace X] [ProperSpace X]

/-- All ambient labels in each region, using the entire bounded support as source. -/
def ambientConfiguration (q : Configuration X) (H : AmbientSpinSystem.{u,v} X)
    (hq : Bornology.IsBounded q.support) : FiniteLocalAxioms.Configuration H.Site :=
  q.toFinite (H.regionSites q.support hq) H.position

theorem ambientConfiguration_bound_independent (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq hq' : Bornology.IsBounded q.support) :
    q.ambientConfiguration H hq = q.ambientConfiguration H hq' := rfl

private theorem mem_support_sites (q : Configuration X) (H : AmbientSpinSystem.{u,v} X)
    (hq : Bornology.IsBounded q.support) {S : Set X} (hS : S ⊆ q.support) (i : H.Site) :
    i ∈ sites (H.regionSites q.support hq) H.position S ↔ H.position i ∈ S := by
  simp only [mem_sites, H.mem_regionSites]
  exact ⟨And.right, fun hi => ⟨hS hi, hi⟩⟩

@[simp] theorem mem_ambientConfiguration_B (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).B ↔ H.position i ∈ q.B :=
  mem_support_sites q H hq q.B_subset_support i

@[simp] theorem mem_ambientConfiguration_C (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).C ↔ H.position i ∈ q.C :=
  mem_support_sites q H hq q.C_subset_support i

@[simp] theorem mem_ambientConfiguration_D (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).D ↔ H.position i ∈ q.D :=
  mem_support_sites q H hq q.D_subset_support i

@[simp] theorem mem_ambientConfiguration_E (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).E ↔ H.position i ∈ q.E :=
  mem_support_sites q H hq q.E_subset_support i

@[simp] theorem mem_ambientConfiguration_input (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).input ↔ H.position i ∈ q.input := by
  simp [FiniteLocalAxioms.Configuration.input, input]

@[simp] theorem mem_ambientConfiguration_output (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).output ↔ H.position i ∈ q.output := by
  simp [FiniteLocalAxioms.Configuration.output, output]

@[simp] theorem mem_ambientConfiguration_discardedSide (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).D ∪ (q.ambientConfiguration H hq).E ↔
      H.position i ∈ q.discardedSide := by
  simp [discardedSide]

@[simp] theorem ambientConfiguration_support (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) :
    (q.ambientConfiguration H hq).support = H.regionSites q.support hq := by
  change (q.toFinite _ _).support = _
  rw [toFinite_support]
  ext i
  simp only [mem_sites, H.mem_regionSites, and_self]

@[simp] theorem mem_ambientConfiguration_support (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support) (i : H.Site) :
    i ∈ (q.ambientConfiguration H hq).support ↔ H.position i ∈ q.support := by
  rw [ambientConfiguration_support, H.mem_regionSites]

/-- Geometric support containment gives containment of the entire physical
configuration, rather than defining it by intersection with the host. -/
theorem ambientConfiguration_support_subset (q : Configuration X)
    (H : AmbientSpinSystem.{u,v} X) (hq : Bornology.IsBounded q.support)
    {U : Set X} (hU : Bornology.IsBounded U) (h : q.support ⊆ U) :
    (q.ambientConfiguration H hq).support ⊆ H.regionSites U hU := by
  rw [ambientConfiguration_support]
  exact H.regionSites_mono hq hU h

/-- The four geometric monotonicity inclusions transfer to entire ambient
configurations even though their finite support sources differ. -/
theorem Stronger.ambientConfiguration {p q : Configuration X} (h : p.Stronger q)
    (H : AmbientSpinSystem.{u,v} X) (hp : Bornology.IsBounded p.support)
    (hq : Bornology.IsBounded q.support) :
    (p.ambientConfiguration H hp).Stronger (q.ambientConfiguration H hq) := by
  constructor
  · intro i hi
    exact (mem_ambientConfiguration_input q H hq i).mpr
      (h.input_subset ((mem_ambientConfiguration_input p H hp i).mp hi))
  · intro i hi
    exact (mem_ambientConfiguration_discardedSide q H hq i).mpr
      (h.discarded_subset ((mem_ambientConfiguration_discardedSide p H hp i).mp hi))
  · intro i hi
    exact (mem_ambientConfiguration_C p H hp i).mpr
      (h.interior_subset ((mem_ambientConfiguration_C q H hq i).mp hi))
  · intro i hi
    exact (mem_ambientConfiguration_support q H hq i).mpr
      (h.support_subset ((mem_ambientConfiguration_support p H hp i).mp hi))

open FiniteSystem

variable {H : AmbientSpinSystem.{u,v} X} {U : Set X} {R : ℝ}

/-- The actual density matrix on the entire physical configuration, restricted
from a geometrically admitted original data ball. -/
def ambientReference (q : Configuration X) (hq : Bornology.IsBounded q.support)
    (data : BallDataOn H U R) (c : X) (hc : Metric.ball c R ⊆ U)
    (henclosed : q.support ⊆ Metric.ball c R) :
    QState (Basis H.siteBasis (q.ambientConfiguration H hq).support) :=
  data.finiteMarginal _ c hc
    (q.ambientConfiguration_support_subset H hq Metric.isBounded_ball henclosed)

theorem ambientReference_independent (q : Configuration X)
    (hq : Bornology.IsBounded q.support) (data : BallDataOn H U R)
    (c d : X) (hc : Metric.ball c R ⊆ U) (hd : Metric.ball d R ⊆ U)
    (hqc : q.support ⊆ Metric.ball c R) (hqd : q.support ⊆ Metric.ball d R) :
    q.ambientReference hq data c hc hqc = q.ambientReference hq data d hd hqd :=
  data.finiteMarginal_independent _ c d hc hd _ _

/-- The existing ball-data extendibility axiom applies to the complete
physical recipe once geometric enclosure and original-radius admission hold. -/
theorem ambientReference_extendible (q : Configuration X)
    (hq : Bornology.IsBounded q.support) (data : BallDataOn H U R)
    {Λ : Set (FiniteLocalAxioms.Configuration H.Site)} (hdata : data.IsExtendible Λ)
    (hallowed : q.ambientConfiguration H hq ∈ Λ)
    (c : X) (hc : Metric.ball c R ⊆ U) (henclosed : q.support ⊆ Metric.ball c R) :
    let ρ := q.ambientReference (H := H) hq data c hc henclosed
    (q.ambientConfiguration H hq).Extendible H.siteBasis ρ :=
  hdata (q.ambientConfiguration H hq) hallowed c hc
    (q.ambientConfiguration_support_subset H hq Metric.isBounded_ball henclosed)

end Configuration

namespace GraphLens

variable {E : Type*} {F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The metric recipe bound supplies finiteness; it is not a new hypothesis. -/
theorem configuration_support_bounded (g : GraphLens E) (f : GraphFrame E F)
    (center : F) (r a : ℝ) (hr : 0 < r) (ha : a ≤ 3 * r)
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    Bornology.IsBounded (g.configuration f center r a).support :=
  Metric.isBounded_ball.subset
    (g.configuration_support_subset_ball f center r a hr ha x₀ hx₀)

variable [ProperSpace F]

/-- Every physical site of the actual graph configuration, with no clipping. -/
def ambientConfiguration (g : GraphLens E) (f : GraphFrame E F)
    (H : AmbientSpinSystem.{u,v} F) (center : F) (r a : ℝ)
    (hr : 0 < r) (ha : a ≤ 3 * r) (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    FiniteLocalAxioms.Configuration H.Site :=
  (g.configuration f center r a).ambientConfiguration H
    (g.configuration_support_bounded f center r a hr ha x₀ hx₀)

/-- Changing the unit boundary point used to prove the radius bound does not
change any of the physical site regions. -/
theorem ambientConfiguration_boundary_independent (g : GraphLens E) (f : GraphFrame E F)
    (H : AmbientSpinSystem.{u,v} F) (center : F) (r a : ℝ)
    (hr : 0 < r) (ha : a ≤ 3 * r) (x₀ x₁ : E) (hx₀ : ‖x₀‖ = 1) (hx₁ : ‖x₁‖ = 1) :
    g.ambientConfiguration f H center r a hr ha x₀ hx₀ =
      g.ambientConfiguration f H center r a hr ha x₁ hx₁ := rfl

theorem ambientConfiguration_support_subset_ball (g : GraphLens E) (f : GraphFrame E F)
    (H : AmbientSpinSystem.{u,v} F) (center : F) (r a R : ℝ)
    (hr : 0 < r) (ha : a ≤ 3 * r) (x₀ : E) (hx₀ : ‖x₀‖ = 1) (hR : 6 * r ≤ R) :
    (g.ambientConfiguration f H center r a hr ha x₀ hx₀).support ⊆
      H.regionSites (Metric.ball (physicalMap f center r (x₀, g.lower x₀)) R)
        Metric.isBounded_ball :=
  (g.configuration f center r a).ambientConfiguration_support_subset H _
    Metric.isBounded_ball
    ((g.configuration_support_subset_ball f center r a hr ha x₀ hx₀).trans
      (Metric.ball_subset_ball hR))

open FiniteSystem

variable {H : AmbientSpinSystem.{u,v} F} {U : Set F} {R : ℝ}

/-- Reference for the whole recipe from its admitted radius-`R` ball. -/
def ambientReference (g : GraphLens E) (f : GraphFrame E F)
    (data : BallDataOn H U R) (center : F) (r a : ℝ)
    (hr : 0 < r) (ha : a ≤ 3 * r) (x₀ : E) (hx₀ : ‖x₀‖ = 1) (hR : 6 * r ≤ R)
    (hadmitted : Metric.ball (physicalMap f center r (x₀, g.lower x₀)) R ⊆ U) :
    QState (Basis H.siteBasis
      (g.ambientConfiguration f H center r a hr ha x₀ hx₀).support) :=
  data.finiteMarginal _ _ hadmitted
    (g.ambientConfiguration_support_subset_ball f H center r a R hr ha x₀ hx₀ hR)

/-- Physical admission at the original data radius and the proved metric
enclosure are sufficient to apply the finite quantum extendibility test. -/
theorem ambientReference_extendible (g : GraphLens E) (f : GraphFrame E F)
    (data : BallDataOn H U R) (center : F) (r a : ℝ)
    (hr : 0 < r) (ha : a ≤ 3 * r) (x₀ : E) (hx₀ : ‖x₀‖ = 1) (hR : 6 * r ≤ R)
    (hadmitted : Metric.ball (physicalMap f center r (x₀, g.lower x₀)) R ⊆ U)
    {Λ : Set (FiniteLocalAxioms.Configuration H.Site)} (hdata : data.IsExtendible Λ)
    (hallowed : g.ambientConfiguration f H center r a hr ha x₀ hx₀ ∈ Λ) :
    let ρ := g.ambientReference (H := H) f data center r a hr ha x₀ hx₀ hR hadmitted
    (g.ambientConfiguration f H center r a hr ha x₀ hx₀).Extendible H.siteBasis ρ :=
  hdata (g.ambientConfiguration f H center r a hr ha x₀ hx₀) hallowed
    (physicalMap f center r (x₀, g.lower x₀)) hadmitted
    (g.ambientConfiguration_support_subset_ball f H center r a R hr ha x₀ hx₀ hR)

end GraphLens

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_B,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_C,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_D,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.mem_ambientConfiguration_E,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.ambientConfiguration_support,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.ambientConfiguration,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.ambientReference_independent,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ambientConfiguration_support_subset_ball,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.ambientReference_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
