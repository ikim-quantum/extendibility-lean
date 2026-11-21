import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletionEmbedding
import ExtendibilityPaper.Quantum.TameStateFamilyAncilla
import ExtendibilityPaper.Quantum.ImmersedSourceConsistencyAncilla

/-! A physical embedding of a nearby working completion transports every
ball-branch constraint and every positive correlated witness to its exact
image. This is a coordinate identification, not a claim that the image equals
the reference region or that either information-convex set is nonempty. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbySourceEmbedding
open Geometry Geometry.TameParameterSpace TameStateFamily
universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p q : Point b R} {a c : ℝ}
variable {ha : 0 ≤ a} {haR : a < R} {hc : 0 ≤ c} {hcR : c < R}

/-- This retains source occurrence multiplicity even when physical sheets coincide. -/
def ofCompletedLift
    (lift : WorkingCollar.Completion b c → WorkingCollar.Completion b a)
    (he : IsClosedEmbedding lift)
    (hphys : ∀ x, p.completedMap a (lift x) = q.completedMap c x) :
    ImmersedConstraints.SourceEmbedding (workingSource H q c hc hcR)
      (workingSource H p a ha haR) where
  map := lift
  injective := he.injective
  physical := hphys

/-- The source-coordinate embedding is constructed geometrically on an open
neighborhood. Its physical equation is part of SourceEmbedding, and its
construction needs neither a state nor an auxiliary quantum system. -/
theorem exists_open_sourceEmbedding (H : AmbientSpinSystem.{0,u} (Ambient d))
    (p : Point b R) (a c : ℝ) (hc : 0 ≤ c) (hca : c < a) (haR : a < R)
    (δ : ℝ) (hcδ : c < δ) :
    ∃ (O : Set (Point b R)) (_hO : IsOpen O) (hp : p ∈ O)
      (e : ∀ q : O, ImmersedConstraints.SourceEmbedding
        (workingSource H q.val c hc (hca.trans haR))
        (workingSource H p a (hc.trans hca.le) haR)),
      Continuous (fun qx : O × WorkingCollar.Completion b c => (e qx.1).map qx.2) ∧
      (∀ q, IsClosedEmbedding (e q).map) ∧
      (∀ x, (e ⟨p,hp⟩).map x = WorkingCollar.inclusion hca.le x) ∧
      (∀ q x, -δ < ((e q).map x).val.2) := by
  obtain ⟨O,hO,hp,lift,hcont,hemb,hphys,hbase,hmargin⟩ :=
    p.exists_open_completed_embedded_lift a c hc hca haR δ hcδ
  let e (q : O) : ImmersedConstraints.SourceEmbedding
      (workingSource H q.val c hc (hca.trans haR))
      (workingSource H p a (hc.trans hca.le) haR) :=
    ofCompletedLift (fun x => lift (q,x)) (hemb q) (hphys q)
  exact ⟨O,hO,hp,e,hcont,hemb,hbase,hmargin⟩


variable (e : ImmersedConstraints.SourceEmbedding (workingSource H q c hc hcR)
  (workingSource H p a ha haR)) (he : IsEmbedding e.map)
variable (data : BallDataOn H U R)

include he in
/-- All admitted tests are transported, not just a chosen finite list. -/
theorem witness_toImage_iff {r : ℝ} (hrR : r ≤ R)
    (σ : QState (WitnessBasis (H := H) c hc hcR q r)) :
    σ ∈ witnessSet data c hc hcR r hrR q ↔
      ImmersedConstraints.IsConsistentOn (workingSource H p a ha haR) data
        (e.map '' WorkingCollar.witnessRegion b c (2*r)) r hrR
        ((e.toTarget (WorkingCollar.witnessRegion b c (2*r))).mapState σ) :=
  e.isConsistentOn_toTarget_iff he data _ hrR σ

include he in
/-- Positive witnesses may be arbitrarily correlated with an external system. -/
theorem witnessWithAncilla_toImage_iff {r : ℝ} (hrR : r ≤ R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (σ : QState (A × WitnessBasis (H := H) c hc hcR q r)) :
    σ ∈ witnessSetWithAncilla data c hc hcR A r hrR q ↔
      ((e.toTarget (WorkingCollar.witnessRegion b c (2*r))).ancilla A).mapState σ ∈
      (ImmersedConstraints.constraints (workingSource H p a ha haR) data
        (e.map '' WorkingCollar.witnessRegion b c (2*r)) r hrR).witnessStatesWithAncilla A :=
  e.witnessStatesWithAncilla_toTarget_iff he data _ hrR A σ

/-- Exact-image information convex, using the same outer witness image. -/
def imageStateSet {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    StateSet ((workingSource H p a ha haR).RegionBasis
      (e.map '' WorkingCollar.visibleRegion b c)) :=
  ImmersedConstraints.informationConvexOn (workingSource H p a ha haR) data
    (e.map '' WorkingCollar.visibleRegion b c)
    (e.map '' WorkingCollar.witnessRegion b c (2*r))
    (Set.image_mono (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity))) r hrR

def imageStateSetWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    StateSet (A × (workingSource H p a ha haR).RegionBasis
      (e.map '' WorkingCollar.visibleRegion b c)) :=
  (ImmersedConstraints.constraints (workingSource H p a ha haR) data
    (e.map '' WorkingCollar.witnessRegion b c (2*r)) r hrR).informationConvexWithAncilla A
      ((workingSource H p a ha haR).regionSites_mono
        (Set.image_mono (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity))))

def rawImageIso {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c) :
    ChannelIso (rawStateSet data c hc hcR hr hrR hw q) (imageStateSet e data hr hrR) :=
  e.informationConvexOn_channelIso he data _ _ _ hrR

def originalImageIso {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c) :
    ChannelIso (stateSet data c hc hcR hr hrR hw q) (imageStateSet e data hr hrR) :=
  (coordinateIso data c hc hcR hr hrR hw q).symm.trans (rawImageIso e he data hr hrR hw)

def rawImageIsoWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    ChannelIso (rawStateSetWithAncilla data c hc hcR A hr hrR hw q)
      (imageStateSetWithAncilla e data hr hrR A) :=
  e.informationConvexWithAncilla_channelIso he data _ _
    (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity)) hrR A

def originalImageIsoWithAncilla {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    ChannelIso (stateSetWithAncilla data c hc hcR A hr hrR hw q)
      (imageStateSetWithAncilla e data hr hrR A) :=
  (coordinateIsoWithAncilla data c hc hcR A hr hrR hw q).symm.trans
    (rawImageIsoWithAncilla e he data hr hrR hw A)

/-- The physical forward map is fixed before choosing a spectator. -/
theorem originalImageIsoWithAncilla_forward {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H := H) q)) :
    (originalImageIsoWithAncilla e he data hr hrR hw A).forward.mapState ρ =
      ((originalImageIso e he data hr hrR hw).forward.ancilla A).mapState ρ := by
  exact (QChannel.mapState_ancilla_comp (e.toTarget (WorkingCollar.visibleRegion b c))
    (fromOriginal c hc hcR q) ρ).symm

/-- The same is true for the inverse physical map. -/
theorem originalImageIsoWithAncilla_backward {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < c)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (workingSource H p a ha haR).RegionBasis
      (e.map '' WorkingCollar.visibleRegion b c))) :
    (originalImageIsoWithAncilla e he data hr hrR hw A).backward.mapState ρ =
      ((originalImageIso e he data hr hrR hw).backward.ancilla A).mapState ρ := by
  exact (QChannel.mapState_ancilla_comp (toOriginal c hc hcR q)
    (e.fromTarget (WorkingCollar.visibleRegion b c)) ρ).symm


/-- Reading the exact visible image commutes with the source relabeling
on all operators and with every spectator, before any consistency test. -/
theorem visibleReadout_toImage_ancilla {r : ℝ} (hr : 0 < r)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (X : Operator (A × WitnessBasis (H := H) c hc hcR q r)) :
    (((workingSource H p a ha haR).restriction
        (Set.image_mono (WorkingCollar.visibleRegion_subset_witnessRegion b c (by positivity)))).ancilla A).toLinearMap
      (((e.toTarget (WorkingCollar.witnessRegion b c (2*r))).ancilla A).toLinearMap X) =
      ((e.toTarget (WorkingCollar.visibleRegion b c)).ancilla A).toLinearMap
        (((visibleReadout c hc hcR hr q).ancilla A).toLinearMap X) :=
  e.restriction_toTarget_ancilla _ A X

end ExtendibilityPaper.TameNearbySourceEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameNearbySourceEmbedding.exists_open_sourceEmbedding,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.witness_toImage_iff,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.witnessWithAncilla_toImage_iff,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.originalImageIso,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.originalImageIsoWithAncilla,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.originalImageIsoWithAncilla_forward,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.originalImageIsoWithAncilla_backward,
      ``ExtendibilityPaper.TameNearbySourceEmbedding.visibleReadout_toImage_ancilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
