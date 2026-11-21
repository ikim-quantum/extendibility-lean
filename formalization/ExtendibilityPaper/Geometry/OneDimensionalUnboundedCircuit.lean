import ExtendibilityPaper.Geometry.OneDimensionalCircuit

/-!
# Point-base circuits without a target endpoint-gap bound

A point-base graph lens has two distinct endpoints, with no bound on their
separation. Its physical configuration does not depend on a reference radius.
We use the endpoint gap plus the thickness only as an auxiliary radius for the
existing interval circuit; every microscopic support remains in the original
target configuration.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable (g : GraphLens (Ambient 0))
  (Φ : (Ambient 0 × ℝ) ≃ₜ Ambient 1) (q n : Ambient 0 → Ambient 1)
  (hΦ : EqOn Φ (fun p=>q p.1+p.2 • n p.1) g.closedLens)
  {a : ℝ}

/-- Package the same physical lens at an auxiliary radius. This construction
requires no prescribed radius and makes no endpoint-separation assumption. -/
def unboundedPointRecipe (ha : 0<a) :
    StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a
      (dist (Φ (0,g.upper 0)) (Φ (0,g.lower 0))+a) where
  lens := g
  chart := Φ
  localBase := q
  localNormal := n
  agrees := hΦ
  thickness_pos := ha
  gap_enclosed := le_rfl

theorem unboundedPointRecipe_configuration (ha : 0<a) :
    (g.unboundedPointRecipe Φ q n hΦ ha).configuration=g.pushforwardConfiguration Φ a := rfl

include q n hΦ in
/-- Boundedness of the literal physical support follows from its endpoints,
without a prescribed enclosing-radius hypothesis. -/
theorem unboundedPoint_support_bounded (ha : 0<a) :
    Bornology.IsBounded (g.pushforwardConfiguration Φ a).support :=
  (isBounded_ball).subset (g.unboundedPointRecipe Φ q n hΦ ha).support_subset_ball

include q n hΦ in
/-- The endpoint gap may be arbitrarily large. The microscopic hypotheses
and all local reference supports are exactly those of the original circuit. -/
theorem exists_unboundedPoint_microscopic_circuit {micro r : ℝ}
    (hmicro : 0<micro) (hsmall : 4*micro≤r) (hthickness : micro≤a) :
    ∃ C : Circuit (Ambient 1),
      C.Transforms (g.pushforwardConfiguration Φ a).input (g.pushforwardConfiguration Φ a).output ∧
      ∀ L∈C, ∀ i, ∃ cfg∈standardScheduledConfigurations 1 micro r,
        L.gate i=cfg.toGate ∧ cfg.support⊆(g.pushforwardConfiguration Φ a).support :=
  (g.unboundedPointRecipe Φ q n hΦ (hmicro.trans_le hthickness)).exists_microscopic_circuit
    hmicro hsmall hthickness

open Lean Elab Command in
run_cmd do
  for decl in #[``unboundedPointRecipe, ``unboundedPointRecipe_configuration,
      ``unboundedPoint_support_bounded, ``exists_unboundedPoint_microscopic_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
