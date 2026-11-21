import ExtendibilityPaper.Geometry.WorkingCollarLocalAudit
import ExtendibilityPaper.Geometry.WorkingCollarRegions
import ExtendibilityPaper.Geometry.TameParameterBuffer
import ExtendibilityPaper.Quantum.ImmersedConstraints
import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding

/-!
# Actual information-convex sets for tame immersed regions

The finite system is derived from the completed immersion, and each physical
site/source-point occurrence is a separate tensor factor. A visible density
has one positive normalized witness on the strict outer two-reference-radius
collar. All geometrically admitted ball branches are tested there. No global
state, recovery conclusion, or nonempty witness set is built into the input.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameStateFamily

open Geometry Geometry.TameParameterSpace

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The finite original source, with local injectivity derived from immersion. -/
def originalSource (H : AmbientSpinSystem.{0,u} (Ambient d)) (p : Point b R) :
    ImmersedConstraints.Source H M where
  map := p.f.map
  continuous_map := p.f.map.contMDiff.continuous
  locally_injective := p.f.isLocallyInjective

/-- The actual working completion is a legitimate compact quantum source. -/
def workingSource (H : AmbientSpinSystem.{0,u} (Ambient d)) (p : Point b R)
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) :
    ImmersedConstraints.Source H (WorkingCollar.Completion b a) where
  map := p.completedMap a
  continuous_map := p.continuous_completedMap a
  locally_injective := p.completedMap_isLocallyInjective a ha haR

variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (data : BallDataOn H U R) (a : ℝ) (ha : 0 ≤ a) (haR : a < R)

/-- Original manuscript coordinates: one factor for each original source occurrence. -/
def OriginalBasis (p : Point b R) := H.ImmersedBasis (p.f.map : M → Ambient d)

instance originalBasisFintype (p : Point b R) : Fintype (OriginalBasis (H := H) p) :=
  H.immersedBasisFintype p.f.map.contMDiff.continuous p.f.isLocallyInjective

instance originalBasisDecidableEq (p : Point b R) : DecidableEq (OriginalBasis (H := H) p) :=
  Classical.decEq _

def originalEmbedding (p : Point b R) :
    ImmersedConstraints.SourceEmbedding (originalSource H p) (workingSource H p a ha haR) where
  map := WorkingCollar.original b a
  injective := WorkingCollar.original_injective b a
  physical := p.completedMap_original a

abbrev VisibleBasis (p : Point b R) :=
  (workingSource H p a ha haR).RegionBasis (WorkingCollar.visibleRegion b a)

abbrev WitnessBasis (p : Point b R) (r : ℝ) :=
  (workingSource H p a ha haR).RegionBasis (WorkingCollar.witnessRegion b a (2*r))

def originalBasisEquiv (p : Point b R) :
    OriginalBasis (H := H) p ≃ VisibleBasis (H := H) a ha haR p :=
  (originalEmbedding (H := H) a ha haR p).originalBasisEquiv

def toOriginal (p : Point b R) :
    QChannel (VisibleBasis (H := H) a ha haR p) (OriginalBasis (H := H) p) :=
  QChannel.reindex (originalBasisEquiv (H := H) a ha haR p).symm

def fromOriginal (p : Point b R) :
    QChannel (OriginalBasis (H := H) p) (VisibleBasis (H := H) a ha haR p) :=
  QChannel.reindex (originalBasisEquiv (H := H) a ha haR p)

@[simp] theorem toOriginal_fromOriginal (p : Point b R) (ρ : QState (OriginalBasis (H := H) p)) :
    (toOriginal a ha haR p).mapState ((fromOriginal a ha haR p).mapState ρ) = ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply (originalBasisEquiv (H := H) a ha haR p).symm ρ.val

@[simp] theorem fromOriginal_toOriginal (p : Point b R)
    (ρ : QState (VisibleBasis (H := H) a ha haR p)) :
    (fromOriginal a ha haR p).mapState ((toOriginal a ha haR p).mapState ρ) = ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply (originalBasisEquiv (H := H) a ha haR p) ρ.val

/-- The literal outer witness region excludes its outer cutoff surface. -/
def witnessSet (r : ℝ) (hrR : r ≤ R) (p : Point b R) :
    StateSet (WitnessBasis (H := H) a ha haR p r) :=
  {σ | ImmersedConstraints.IsConsistentOn (workingSource H p a ha haR) data
    (WorkingCollar.witnessRegion b a (2*r)) r hrR σ}

/-- The actual information convex in the completed source's visible coordinates.
The working width is chosen larger than the outer witness width. -/
def rawStateSet {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (_hw : 2*r < a)
    (p : Point b R) : StateSet (VisibleBasis (H := H) a ha haR p) :=
  ImmersedConstraints.informationConvexOn (workingSource H p a ha haR) data
    (WorkingCollar.visibleRegion b a) (WorkingCollar.witnessRegion b a (2*r))
    (WorkingCollar.visibleRegion_subset_witnessRegion b a (by positivity)) r hrR

/-- This readout is the actual partial trace of the positive outer witness. -/
def visibleReadout {r : ℝ} (hr : 0 < r) (p : Point b R) :
    QChannel (WitnessBasis (H := H) a ha haR p r) (VisibleBasis (H := H) a ha haR p) :=
  (workingSource H p a ha haR).restriction
    (WorkingCollar.visibleRegion_subset_witnessRegion b a (by positivity))

theorem mem_rawStateSet_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) (ρ : QState (VisibleBasis (H := H) a ha haR p)) :
    ρ ∈ rawStateSet data a ha haR hr hrR hw p ↔
      ∃ σ : QState (WitnessBasis (H := H) a ha haR p r),
        σ ∈ witnessSet data a ha haR r hrR p ∧
        (visibleReadout a ha haR hr p).mapState σ = ρ := Iff.rfl

theorem rawStateSet_convex {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) : (rawStateSet data a ha haR hr hrR hw p).IsConvex :=
  ImmersedConstraints.informationConvexOn_convex _ _ _ _ _ _

/-- Local reference data do not by themselves assert a positive global witness. -/
theorem rawStateSet_nonempty_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) :
    (rawStateSet data a ha haR hr hrR hw p).Nonempty ↔
      (witnessSet data a ha haR r hrR p).Nonempty :=
  ImmersedConstraints.informationConvexOn_nonempty_iff _ _ _ _ _ _

/-- Information convex in the original occurrence factors. Its density
matrices have exactly the original source's Hilbert space. -/
def stateSet {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) : StateSet (OriginalBasis (H := H) p) :=
  {ρ | (fromOriginal a ha haR p).mapState ρ ∈ rawStateSet data a ha haR hr hrR hw p}

def witnessReadout {r : ℝ} (hr : 0 < r) (p : Point b R) :
    QChannel (WitnessBasis (H := H) a ha haR p r) (OriginalBasis (H := H) p) :=
  (toOriginal a ha haR p).comp (visibleReadout a ha haR hr p)

theorem mem_stateSet_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) (ρ : QState (OriginalBasis (H := H) p)) :
    ρ ∈ stateSet data a ha haR hr hrR hw p ↔
      ∃ σ : QState (WitnessBasis (H := H) a ha haR p r),
        σ ∈ witnessSet data a ha haR r hrR p ∧
        (witnessReadout a ha haR hr p).mapState σ = ρ := by
  change (fromOriginal a ha haR p).mapState ρ ∈ rawStateSet data a ha haR hr hrR hw p ↔ _
  rw [mem_rawStateSet_iff]
  constructor
  · rintro ⟨σ, hσ, he⟩
    refine ⟨σ, hσ, ?_⟩
    change (toOriginal a ha haR p).mapState ((visibleReadout a ha haR hr p).mapState σ) = ρ
    rw [he, toOriginal_fromOriginal]
  · rintro ⟨σ, hσ, he⟩
    refine ⟨σ, hσ, ?_⟩
    rw [← he]
    change _ = (fromOriginal a ha haR p).mapState
      ((toOriginal a ha haR p).mapState ((visibleReadout a ha haR hr p).mapState σ))
    exact (fromOriginal_toOriginal a ha haR p _).symm

/-- The coordinate identification is a physical channel isomorphism, including
when the constrained state sets are empty. -/
def coordinateIso {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) :
    ChannelIso (rawStateSet data a ha haR hr hrR hw p) (stateSet data a ha haR hr hrR hw p) where
  forward := toOriginal a ha haR p
  backward := fromOriginal a ha haR p
  forward_mem ρ hρ := by
    change (fromOriginal a ha haR p).mapState ((toOriginal a ha haR p).mapState ρ) ∈
      rawStateSet data a ha haR hr hrR hw p
    simpa only [fromOriginal_toOriginal] using hρ
  backward_mem _ hρ := hρ
  backward_forward := fun ρ _ => fromOriginal_toOriginal a ha haR p ρ
  forward_backward := fun ρ _ => toOriginal_fromOriginal a ha haR p ρ

theorem stateSet_convex {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) : (stateSet data a ha haR hr hrR hw p).IsConvex := by
  apply (StateSet.isConvex_iff_mix _).mpr
  intro ρ hρ σ hσ c d hc hd hcd
  change (fromOriginal a ha haR p).mapState (ρ.mix σ c d hc hd hcd) ∈
    rawStateSet data a ha haR hr hrR hw p
  rw [QChannel.mapState_mix]
  exact (StateSet.isConvex_iff_mix _).mp (rawStateSet_convex data a ha haR hr hrR hw p)
    _ hρ _ hσ c d hc hd hcd

theorem stateSet_nonempty_iff {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : 2*r < a)
    (p : Point b R) :
    (stateSet data a ha haR hr hrR hw p).Nonempty ↔
      (witnessSet data a ha haR r hrR p).Nonempty :=
  (coordinateIso data a ha haR hr hrR hw p).nonempty_iff.symm.trans
    (rawStateSet_nonempty_iff data a ha haR hr hrR hw p)

/-- A full working buffer admits the original-radius reference ball centered
on any lifted radius-r branch, since the center itself lies on that branch. -/
theorem branch_data_admitted {r : ℝ} (hr : 0 < r) (p : Point b R)
    (hbuffer : p.HasDataBuffer U a) {center : Ambient d}
    (branch : ImmersedConstraints.BallSection (workingSource H p a ha haR) center r) :
    Metric.ball center R ⊆ U := by
  let x : Metric.ball center r := ⟨center, Metric.mem_ball_self hr⟩
  have he : p.completedMap a (branch.section x) = center := branch.right_inverse x
  simpa only [he] using hbuffer (branch.section x)

/-- With a full working buffer, every geometric ball branch inside the
open witness is tested. Admission adds no hidden restriction to this family. -/
theorem witness_reference {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (p : Point b R)
    (hbuffer : p.HasDataBuffer U a) {center : Ambient d}
    (branch : ImmersedConstraints.BallSection (workingSource H p a ha haR) center r)
    (hbranch : branch.patch ⊆ WorkingCollar.witnessRegion b a (2*r))
    (σ : QState (WitnessBasis (H := H) a ha haR p r))
    (hσ : σ ∈ witnessSet data a ha haR r hrR p) :
    branch.toPhysical.mapState (((workingSource H p a ha haR).restriction hbranch).mapState σ) =
      data.reference r hrR center (branch_data_admitted a ha haR hr p hbuffer branch) := by
  exact ImmersedConstraints.IsConsistentOn.reference_equation _ _ hσ
    ⟨center, branch, hbranch, branch_data_admitted a ha haR hr p hbuffer branch⟩

end ExtendibilityPaper.TameStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameStateFamily.workingSource,
      ``ExtendibilityPaper.TameStateFamily.originalBasisEquiv,
      ``ExtendibilityPaper.TameStateFamily.toOriginal_fromOriginal,
      ``ExtendibilityPaper.TameStateFamily.fromOriginal_toOriginal,
      ``ExtendibilityPaper.TameStateFamily.mem_stateSet_iff,
      ``ExtendibilityPaper.TameStateFamily.coordinateIso,
      ``ExtendibilityPaper.TameStateFamily.stateSet_convex,
      ``ExtendibilityPaper.TameStateFamily.stateSet_nonempty_iff,
      ``ExtendibilityPaper.TameStateFamily.witness_reference] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
