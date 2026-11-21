import ExtendibilityPaper.Quantum.RoundBallSource
import ExtendibilityPaper.Quantum.ImmersedConstraints

/-!
# Literal information-convex sets for round balls

The physical visible region is the closed ball of radius `S`; one positive
witness lives on the open ball of radius `S+2*r`. A compact completion of
width `3*r` carries both. The manuscript radius order is exactly `0<r≤S`
and `r≤dataR`; no lower bound on `S/r` beyond one is imposed.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.RoundBallStateFamily

open Geometry Geometry.RoundBall WorkingCollar ImmersedConstraints

universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))

abbrev source (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :=
  RoundBallSource.completedSource H center S (hr.trans_le hrS) (3*r)

def OriginalBasis (center : Ambient d) (S : ℝ) (_hS : 0 < S) :=
  H.ImmersedBasis (physicalMap d center S : Geometry.RoundBall.Source d → Ambient d)

instance originalBasisFintype (center : Ambient d) (S : ℝ) (hS : 0 < S) :
    Fintype (OriginalBasis H center S hS) :=
  H.immersedBasisFintype (physicalMap d center S).contMDiff.continuous
    (RoundBallSource.originalSource H center S hS).locally_injective

instance originalBasisDecidableEq (center : Ambient d) (S : ℝ) (hS : 0 < S) :
    DecidableEq (OriginalBasis H center S hS) := Classical.decEq _

def visible (r : ℝ) : Set (Completion (boundary d) (3*r)) :=
  visibleRegion (boundary d) (3*r)

def witness (r : ℝ) : Set (Completion (boundary d) (3*r)) :=
  witnessRegion (boundary d) (3*r) (2*r)

theorem visible_subset_witness {r : ℝ} (hr : 0 < r) : visible (d := d) r ⊆ witness r :=
  visibleRegion_subset_witnessRegion (boundary d) (3*r) (by linarith)

abbrev VisibleBasis (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :=
  (source H center S r hr hrS).RegionBasis (visible r)

abbrev WitnessBasis (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :=
  (source H center S r hr hrS).RegionBasis (witness r)

def originalBasisEquiv (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    OriginalBasis H center S (hr.trans_le hrS) ≃ VisibleBasis H center S r hr hrS :=
  RoundBallSource.originalBasisEquiv H center S (hr.trans_le hrS) (3*r)

def toOriginal (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    QChannel (VisibleBasis H center S r hr hrS) (OriginalBasis H center S (hr.trans_le hrS)) :=
  QChannel.reindex (originalBasisEquiv H center S r hr hrS).symm

def fromOriginal (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    QChannel (OriginalBasis H center S (hr.trans_le hrS)) (VisibleBasis H center S r hr hrS) :=
  QChannel.reindex (originalBasisEquiv H center S r hr hrS)

@[simp] theorem toOriginal_fromOriginal (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (ρ : QState (OriginalBasis H center S (hr.trans_le hrS))) :
    (toOriginal H center S r hr hrS).mapState ((fromOriginal H center S r hr hrS).mapState ρ) = ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply (originalBasisEquiv H center S r hr hrS).symm ρ.val

@[simp] theorem fromOriginal_toOriginal (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (ρ : QState (VisibleBasis H center S r hr hrS)) :
    (fromOriginal H center S r hr hrS).mapState ((toOriginal H center S r hr hrS).mapState ρ) = ρ := by
  apply QState.ext
  exact FiniteSystem.reindex_inverse_apply (originalBasisEquiv H center S r hr hrS) ρ.val

theorem visible_eq_physical (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    visible r = (source H center S r hr hrS).map ⁻¹' Metric.closedBall center S :=
  RoundBallSource.visibleRegion_eq_physical H center S (hr.trans_le hrS) (3*r)

theorem witness_eq_physical (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    witness r = (source H center S r hr hrS).map ⁻¹' Metric.ball center (S+2*r) :=
  RoundBallSource.witnessRegion_eq_physical H center S (hr.trans_le hrS) (3*r) (by linarith)

theorem witness_physical_image (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    (source H center S r hr hrS).map '' witness r = Metric.ball center (S+2*r) :=
  RoundBallSource.witnessRegion_image H center S (hr.trans_le hrS) (3*r) (by linarith) (by linarith)

variable {H}
variable {U : Set (Ambient d)} {dataR : ℝ} (data : BallDataOn H U dataR)

def witnessSet (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    StateSet (WitnessBasis H center S r hr hrS) :=
  {σ | IsConsistentOn (source H center S r hr hrS) data (witness r) r hrR σ}

def rawSet (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    StateSet (VisibleBasis H center S r hr hrS) :=
  informationConvexOn (source H center S r hr hrS) data (visible r) (witness r)
    (visible_subset_witness hr) r hrR

def visibleReadout (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    QChannel (WitnessBasis H center S r hr hrS) (VisibleBasis H center S r hr hrS) :=
  (source H center S r hr hrS).restriction (visible_subset_witness hr)

def stateSet (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    StateSet (OriginalBasis H center S (hr.trans_le hrS)) :=
  {ρ | (fromOriginal H center S r hr hrS).mapState ρ ∈ rawSet data center S r hr hrS hrR}

def witnessReadout (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    QChannel (WitnessBasis H center S r hr hrS) (OriginalBasis H center S (hr.trans_le hrS)) :=
  (toOriginal H center S r hr hrS).comp (visibleReadout center S r hr hrS)

theorem mem_rawSet_iff (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)
    (ρ : QState (VisibleBasis H center S r hr hrS)) :
    ρ ∈ rawSet data center S r hr hrS hrR ↔
      ∃ σ : QState (WitnessBasis H center S r hr hrS),
        σ ∈ witnessSet data center S r hr hrS hrR ∧
        (visibleReadout center S r hr hrS).mapState σ = ρ := Iff.rfl

theorem mem_stateSet_iff (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)
    (ρ : QState (OriginalBasis H center S (hr.trans_le hrS))) :
    ρ ∈ stateSet data center S r hr hrS hrR ↔
      ∃ σ : QState (WitnessBasis H center S r hr hrS),
        σ ∈ witnessSet data center S r hr hrS hrR ∧
        (witnessReadout center S r hr hrS).mapState σ = ρ := by
  change (fromOriginal H center S r hr hrS).mapState ρ ∈ rawSet data center S r hr hrS hrR ↔ _
  rw [mem_rawSet_iff]
  constructor
  · rintro ⟨σ, hσ, he⟩
    refine ⟨σ, hσ, ?_⟩
    change (toOriginal H center S r hr hrS).mapState ((visibleReadout center S r hr hrS).mapState σ) = ρ
    rw [he, toOriginal_fromOriginal]
  · rintro ⟨σ, hσ, he⟩
    refine ⟨σ, hσ, ?_⟩
    rw [← he]
    exact (fromOriginal_toOriginal H center S r hr hrS _).symm

def coordinateIso (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    ChannelIso (rawSet data center S r hr hrS hrR) (stateSet data center S r hr hrS hrR) where
  forward := toOriginal H center S r hr hrS
  backward := fromOriginal H center S r hr hrS
  forward_mem ρ hρ := by
    change (fromOriginal H center S r hr hrS).mapState ((toOriginal H center S r hr hrS).mapState ρ) ∈
      rawSet data center S r hr hrS hrR
    simpa only [fromOriginal_toOriginal] using hρ
  backward_mem _ hρ := hρ
  backward_forward := fun ρ _ => fromOriginal_toOriginal H center S r hr hrS ρ
  forward_backward := fun ρ _ => toOriginal_fromOriginal H center S r hr hrS ρ

theorem rawSet_convex (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    (rawSet data center S r hr hrS hrR).IsConvex :=
  informationConvexOn_convex _ _ _ _ _ _

theorem stateSet_convex (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    (stateSet data center S r hr hrS hrR).IsConvex := by
  apply (StateSet.isConvex_iff_mix _).mpr
  intro ρ hρ σ hσ c e hc he hce
  change (fromOriginal H center S r hr hrS).mapState (ρ.mix σ c e hc he hce) ∈
    rawSet data center S r hr hrS hrR
  rw [QChannel.mapState_mix]
  exact (StateSet.isConvex_iff_mix _).mp (rawSet_convex data center S r hr hrS hrR)
    _ hρ _ hσ c e hc he hce

theorem rawSet_nonempty_iff (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    (rawSet data center S r hr hrS hrR).Nonempty ↔
      (witnessSet data center S r hr hrS hrR).Nonempty :=
  informationConvexOn_nonempty_iff _ _ _ _ _ _

theorem stateSet_nonempty_iff (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) :
    (stateSet data center S r hr hrS hrR).Nonempty ↔
      (witnessSet data center S r hr hrS hrR).Nonempty :=
  (coordinateIso data center S r hr hrS hrR).nonempty_iff.symm.trans
    (rawSet_nonempty_iff data center S r hr hrS hrR)

end ExtendibilityPaper.RoundBallStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.RoundBallStateFamily.originalBasisEquiv,
      ``ExtendibilityPaper.RoundBallStateFamily.witness_eq_physical,
      ``ExtendibilityPaper.RoundBallStateFamily.mem_stateSet_iff,
      ``ExtendibilityPaper.RoundBallStateFamily.coordinateIso,
      ``ExtendibilityPaper.RoundBallStateFamily.stateSet_convex,
      ``ExtendibilityPaper.RoundBallStateFamily.stateSet_nonempty_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
