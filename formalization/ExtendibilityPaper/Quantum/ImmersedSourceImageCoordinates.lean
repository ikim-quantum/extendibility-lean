import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla

/-! # Source coordinates with literal geometric target regions

The target region is identified by an actual source-image equality. These
channels retain occurrence multiplicity and commute with genuine partial
traces. All correlated information-convex witnesses are transported by the
same physical channel.
-/
noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding
universe u v w w'
variable {E:Type u} [MetricSpace E] {H:AmbientSpinSystem.{u,v} E}
variable {P:Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q:Type w'} [TopologicalSpace Q] [CompactSpace Q]
variable {s:Source H P} {t:Source H Q} (e:SourceEmbedding s t)

/-- The equality changes only the name of the target source region. -/
def toRegion (V:Set P) (W:Set Q) (h:e.map '' V=W) : QChannel (s.RegionBasis V) (t.RegionBasis W) :=
  h ▸ e.toTarget V

def fromRegion (V:Set P) (W:Set Q) (h:e.map '' V=W) : QChannel (t.RegionBasis W) (s.RegionBasis V) :=
  h ▸ e.fromTarget V

theorem fromRegion_toRegion (V:Set P) (W:Set Q) (h:e.map '' V=W)
    (A:Type*) [Fintype A] [DecidableEq A] (ρ:QState (A×s.RegionBasis V)) :
    ((e.fromRegion V W h).ancilla A).mapState (((e.toRegion V W h).ancilla A).mapState ρ)=ρ := by
  subst W
  exact e.fromTarget_toTarget_ancilla_state V A ρ

theorem toRegion_fromRegion (V:Set P) (W:Set Q) (h:e.map '' V=W)
    (A:Type*) [Fintype A] [DecidableEq A] (ρ:QState (A×t.RegionBasis W)) :
    ((e.toRegion V W h).ancilla A).mapState (((e.fromRegion V W h).ancilla A).mapState ρ)=ρ := by
  subst W
  exact e.toTarget_fromTarget_ancilla_state V A ρ

theorem restriction_toRegion {V W:Set P} {V' W':Set Q}
    (hV:e.map '' V=V') (hW:e.map '' W=W') (hVW:V⊆W) (hVW':V'⊆W')
    (A:Type*) [Fintype A] [DecidableEq A] (ρ:QState (A×s.RegionBasis W)) :
    ((t.restriction hVW').ancilla A).mapState (((e.toRegion W W' hW).ancilla A).mapState ρ)=
      ((e.toRegion V V' hV).ancilla A).mapState (((s.restriction hVW).ancilla A).mapState ρ) := by
  subst V'
  subst W'
  exact e.restriction_toTarget_ancilla_state hVW A ρ

theorem restriction_fromRegion {V W:Set P} {V' W':Set Q}
    (hV:e.map '' V=V') (hW:e.map '' W=W') (hVW:V⊆W) (hVW':V'⊆W')
    (A:Type*) [Fintype A] [DecidableEq A] (ρ:QState (A×t.RegionBasis W')) :
    ((s.restriction hVW).ancilla A).mapState (((e.fromRegion W W' hW).ancilla A).mapState ρ)=
      ((e.fromRegion V V' hV).ancilla A).mapState (((t.restriction hVW').ancilla A).mapState ρ) := by
  subst V'
  subst W'
  exact e.restriction_fromTarget_ancilla_state hVW A ρ

variable [ProperSpace E] {U:Set E} {R r:ℝ}
theorem informationConvexWithAncilla_toRegion_iff (he:Topology.IsEmbedding e.map)
    (data:BallDataOn H U R) {V W:Set P} {V' W':Set Q}
    (hV:e.map '' V=V') (hW:e.map '' W=W') (hVW:V⊆W) (hVW':V'⊆W') (hr:r≤R)
    (A:Type*) [Fintype A] [DecidableEq A] (ρ:QState (A×s.RegionBasis V)) :
    ρ∈(constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW) ↔
      ((e.toRegion V V' hV).ancilla A).mapState ρ∈
        (constraints t data W' r hr).informationConvexWithAncilla A (t.regionSites_mono hVW') := by
  subst V'
  subst W'
  exact e.informationConvexWithAncilla_toTarget_iff he data V W hVW hr A ρ

theorem informationConvexWithAncilla_fromRegion_iff (he:Topology.IsEmbedding e.map)
    (data:BallDataOn H U R) {V W:Set P} {V' W':Set Q}
    (hV:e.map '' V=V') (hW:e.map '' W=W') (hVW:V⊆W) (hVW':V'⊆W') (hr:r≤R)
    (A:Type*) [Fintype A] [DecidableEq A] (ρ:QState (A×t.RegionBasis V')) :
    ρ∈(constraints t data W' r hr).informationConvexWithAncilla A (t.regionSites_mono hVW') ↔
      ((e.fromRegion V V' hV).ancilla A).mapState ρ∈
        (constraints s data W r hr).informationConvexWithAncilla A (s.regionSites_mono hVW) := by
  subst V'
  subst W'
  exact e.informationConvexWithAncilla_fromTarget_iff he data V W hVW hr A ρ

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.toRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromRegion_toRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.toRegion_fromRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_toRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_fromRegion,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_toRegion_iff,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.informationConvexWithAncilla_fromRegion_iff] do
    unless (← getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
