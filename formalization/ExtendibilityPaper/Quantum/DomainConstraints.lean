import ExtendibilityPaper.Quantum.CircuitWitness

/-!
# Canonical reference constraints on bounded physical domains

Reference balls are admitted by geometric containment in the witness domain,
and their original data balls must lie in the supplied physical domain. A
reference is not admitted merely because its finite set of spins fits.
-/
noncomputable section
namespace ExtendibilityPaper.BallDataOn
open FiniteSystem
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U V W Y : Set E} {R r : ℝ}
variable (data : BallDataOn H U R)

/-- Both geometric admissions remain explicit, before extracting spin labels. -/
structure DomainReference (U V : Set E) (R r : ℝ) where
  center : E
  reference_subset : Metric.ball center r ⊆ V
  data_admitted : Metric.ball center R ⊆ U

def domainReferenceFamily (V : Set E) (hV : Bornology.IsBounded V) (r : ℝ) :
    data.ReferenceBallFamily (H.regionSites V hV) r (DomainReference U V R r) where
  center := DomainReference.center
  data_admitted := DomainReference.data_admitted
  sites_available i := H.regionSites_mono Metric.isBounded_ball hV i.reference_subset

/-- Every geometrically contained and data-admitted reference ball is tested. -/
def domainConstraints (V : Set E) (hV : Bornology.IsBounded V) (r : ℝ) (hr : r ≤ R) :
    LocalConstraints H.siteBasis (H.regionSites V hV) (DomainReference U V R r) :=
  data.referenceConstraints (data.domainReferenceFamily V hV r) hr

def IsConsistentOn (V : Set E) (hV : Bornology.IsBounded V) (r : ℝ) (hr : r ≤ R)
    (σ : H.RegionState V hV) : Prop :=
  (data.domainConstraints V hV r hr).IsConsistent σ

/-- Literal partial tracing preserves every reference test remaining inside
the smaller geometric domain, without adding any newly admitted data balls. -/
theorem IsConsistentOn.restrict {hV : Bornology.IsBounded V} {hW : Bornology.IsBounded W}
    {hr : r ≤ R} {σ : H.RegionState V hV}
    (hσ : data.IsConsistentOn V hV r hr σ) (hWV : W ⊆ V) :
    data.IsConsistentOn W hW r hr ((H.restriction hW hV hWV).mapState σ) := by
  intro i
  let j : DomainReference U V R r :=
    ⟨i.center, i.reference_subset.trans hWV, i.data_admitted⟩
  have hj := hσ j
  change restrictState (H := H.siteBasis)
    (H.regionSites_mono Metric.isBounded_ball hW i.reference_subset)
    (restrictState (H := H.siteBasis) (H.regionSites_mono hW hV hWV) σ) = _
  rw [restrictState_trans]
  exact hj

/-- A single supplied data-ball state gives a real positive witness on every
bounded domain geometrically inside that ball. -/
theorem regionReference_consistentOn (hV : Bornology.IsBounded V) (hr : r ≤ R)
    (c : E) (hc : Metric.ball c R ⊆ U) (hVc : V ⊆ Metric.ball c R) :
    data.IsConsistentOn V hV r hr (data.regionReference V hV c hc hVc) := by
  intro i
  let hi := H.regionSites_mono Metric.isBounded_ball hV i.reference_subset
  let hhost := H.regionSites_mono hV Metric.isBounded_ball hVc
  change restrictState (H := H.siteBasis) hi
    (restrictState (H := H.siteBasis) hhost (data.state c hc)) = _
  rw [restrictState_trans]
  exact (data.referenceConstraints_eq_finiteMarginal
    (data.domainReferenceFamily V hV r) hr i c hc (hi.trans hhost)).symm

/-- The embedded-domain information convex uses a genuine positive outer witness. -/
def informationConvexOn (Y V : Set E) (hY : Bornology.IsBounded Y)
    (hV : Bornology.IsBounded V) (hYV : Y ⊆ V) (r : ℝ) (hr : r ≤ R) :
    StateSet (H.RegionBasis Y hY) :=
  (data.domainConstraints V hV r hr).informationConvex (H.regionSites_mono hY hV hYV)

theorem informationConvexOn_convex (hY : Bornology.IsBounded Y)
    (hV : Bornology.IsBounded V) (hYV : Y ⊆ V) (hr : r ≤ R) :
    (data.informationConvexOn Y V hY hV hYV r hr).IsConvex :=
  (data.domainConstraints V hV r hr).informationConvex_convex _

/-- Local nonemptiness here is justified by an actual enclosing data ball.
Larger round witnesses still require the geometric growth argument. -/
theorem informationConvexOn_nonempty_of_enclosed (hY : Bornology.IsBounded Y)
    (hV : Bornology.IsBounded V) (hYV : Y ⊆ V) (hr : r ≤ R)
    (c : E) (hc : Metric.ball c R ⊆ U) (hVc : V ⊆ Metric.ball c R) :
    (data.informationConvexOn Y V hY hV hYV r hr).Nonempty := by
  refine ⟨(H.restriction hY hV hYV).mapState (data.regionReference V hV c hc hVc),
    data.regionReference V hV c hc hVc, ?_, rfl⟩
  exact data.regionReference_consistentOn hV hr c hc hVc

/-- Requiring a larger positive consistency witness can only shrink the
visible information convex. The geometric reference families vary with the
host, and all tests in the smaller host are explicitly retained. -/
theorem informationConvexOn_mono_host (hY : Bornology.IsBounded Y)
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W)
    (hYV : Y ⊆ V) (hVW : V ⊆ W) (hr : r ≤ R) :
    data.informationConvexOn Y W hY hW (hYV.trans hVW) r hr ⊆
      data.informationConvexOn Y V hY hV hYV r hr := by
  rintro ρ ⟨σ, hσ, rfl⟩
  refine ⟨(H.restriction hV hW hVW).mapState σ, ?_, ?_⟩
  · exact IsConsistentOn.restrict data hσ hVW
  · exact H.restriction_trans hY hV hW hYV hVW σ

end ExtendibilityPaper.BallDataOn

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.BallDataOn.IsConsistentOn.restrict,
      ``ExtendibilityPaper.BallDataOn.regionReference_consistentOn,
      ``ExtendibilityPaper.BallDataOn.informationConvexOn_convex,
      ``ExtendibilityPaper.BallDataOn.informationConvexOn_mono_host,
      ``ExtendibilityPaper.BallDataOn.informationConvexOn_nonempty_of_enclosed] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
