import ExtendibilityPaper.Quantum.ImmersedLocalWitness

/-!
# Local positive witnesses from an arbitrary admitted data host

The branch and the original data host may have different centers. Actual
geometric containment lets us restrict the supplied density matrix to the
branch, and overlap consistency proves every admitted smaller-ball test.
-/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.BallSection

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {center d : E} {q r : ℝ}
variable {U : Set E} {R : ℝ}

def hostReference (b : BallSection s center q) (data : BallDataOn H U R)
    (host : E) (hhost : Metric.ball host R ⊆ U)
    (hball : Metric.ball center q ⊆ Metric.ball host R) : s.RegionState b.patch :=
  b.fromPhysical.mapState
    (data.regionReference (Metric.ball center q) Metric.isBounded_ball host hhost hball)

@[simp] theorem toPhysical_hostReference (b : BallSection s center q)
    (data : BallDataOn H U R) (host : E) (hhost : Metric.ball host R ⊆ U)
    (hball : Metric.ball center q ⊆ Metric.ball host R) :
    b.toPhysical.mapState (b.hostReference data host hhost hball) =
      data.regionReference (Metric.ball center q) Metric.isBounded_ball host hhost hball :=
  b.toPhysical_fromPhysical _

theorem nested_hostReference_readout (b : BallSection s center q) (c : BallSection s d r)
    (hcb : c.patch ⊆ b.patch) (data : BallDataOn H U R) (hr : r ≤ R)
    (host : E) (hhost : Metric.ball host R ⊆ U)
    (hball : Metric.ball center q ⊆ Metric.ball host R) (hd : Metric.ball d R ⊆ U) :
    c.toPhysical.mapState ((s.restriction hcb).mapState (b.hostReference data host hhost hball)) =
      data.reference r hr d hd := by
  rw [b.nested_section_readout_state, b.toPhysical_hostReference]
  let hsmall := b.ball_subset_of_patch_subset c hcb
  calc
    _ = data.regionReference (Metric.ball d r) Metric.isBounded_ball host hhost
        (hsmall.trans hball) :=
      data.regionReference_restrict Metric.isBounded_ball Metric.isBounded_ball hsmall
        host hhost hball
    _ = data.regionReference (Metric.ball d r) Metric.isBounded_ball d hd
        (Metric.ball_subset_ball hr) :=
      data.regionReference_independent (Metric.ball d r) Metric.isBounded_ball host d hhost hd
        (hsmall.trans hball) (Metric.ball_subset_ball hr)
    _ = _ := rfl

theorem hostReference_isConsistentOn (b : BallSection s center q) (data : BallDataOn H U R)
    (host : E) (hhost : Metric.ball host R ⊆ U)
    (hball : Metric.ball center q ⊆ Metric.ball host R) (r : ℝ) (hr : r ≤ R) :
    IsConsistentOn s data b.patch r hr (b.hostReference data host hhost hball) := by
  apply (isConsistentOn_iff_reference_equations s data b.patch hr _).mpr
  intro test
  exact b.nested_hostReference_readout test.branch test.patch_subset data hr host hhost hball
    test.data_admitted

theorem restricted_hostReference_isConsistentOn (b : BallSection s center q)
    (data : BallDataOn H U R) (host : E) (hhost : Metric.ball host R ⊆ U)
    (hball : Metric.ball center q ⊆ Metric.ball host R) (r : ℝ) (hr : r ≤ R)
    {W : Set P} (hW : W ⊆ b.patch) :
    IsConsistentOn s data W r hr
      ((s.restriction hW).mapState (b.hostReference data host hhost hball)) :=
  IsConsistentOn.restrict s data (b.hostReference_isConsistentOn data host hhost hball r hr) hW

end ExtendibilityPaper.ImmersedConstraints.BallSection

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.BallSection.hostReference,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.nested_hostReference_readout,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.hostReference_isConsistentOn,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.restricted_hostReference_isConsistentOn] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
