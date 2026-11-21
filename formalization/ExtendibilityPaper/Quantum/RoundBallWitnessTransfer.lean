import ExtendibilityPaper.Quantum.RoundBallEmbedding
import ExtendibilityPaper.Quantum.RoundBallConsistency

/-!
# Positive witnesses between actual completed round balls

The maps below are physical source embeddings constructed from the radial
homeomorphisms. In particular, a consistent state on the closed radius
`S+3*r` cut gives an actual positive witness for visible radius `S+r`:
the required witness is the strict open ball of radius `S+3*r`.

No existence of a larger consistent host is inferred from local data. Every
transfer takes the positive input state explicitly.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.RoundBallWitnessTransfer

open Geometry WorkingCollar ImmersedConstraints

universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))
variable (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)

/-- The complete open physical interior of the actual host completion. -/
def hostBranch : BallSection (RoundBallSource.completedSource H center S hS a)
    center (S+a) :=
  RoundBallSource.ballSection H center S hS a ha center (S+a) ball_subset_closedBall

/-- A smaller completed round source sits in the host by its physical map. -/
def roundEmbedding (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hfit : T+3*r < S+a) :
    SourceEmbedding (RoundBallStateFamily.source H center T r hr hrT)
      (RoundBallSource.completedSource H center S hS a) :=
  (hostBranch H center S hS a ha).roundBallEmbedding center T r hr hrT
    (closedBall_subset_ball hfit)

theorem isEmbedding_roundEmbedding (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hfit : T+3*r < S+a) :
    IsEmbedding (roundEmbedding H center S hS a ha T r hr hrT hfit).map :=
  (hostBranch H center S hS a ha).isEmbedding_roundBallEmbedding
    center T r hr hrT (closedBall_subset_ball hfit)

/-- The strict witness image is exactly the physical open ball, including
all its actual source occurrences. -/
theorem roundEmbedding_witness_image (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hfit : T+3*r < S+a) :
    (roundEmbedding H center S hS a ha T r hr hrT hfit).map ''
        RoundBallStateFamily.witness r =
      (RoundBallSource.completedSource H center S hS a).map ⁻¹' ball center (T+2*r) := by
  rw [roundEmbedding, BallSection.roundBallEmbedding_witness_image,
    RoundBallSource.any_ballSection_patch]
  exact inter_eq_right.mpr (preimage_mono (ball_subset_ball (by linarith)))

theorem roundEmbedding_visible_image (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hfit : T+3*r < S+a) :
    (roundEmbedding H center S hS a ha T r hr hrT hfit).map ''
        RoundBallStateFamily.visible r =
      (RoundBallSource.completedSource H center S hS a).map ⁻¹' closedBall center T := by
  rw [roundEmbedding, BallSection.roundBallEmbedding_visible_image,
    RoundBallSource.any_ballSection_patch]
  exact inter_eq_right.mpr (preimage_mono (closedBall_subset_ball (by linarith)))

theorem range_roundEmbedding (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hfit : T+3*r < S+a) :
    range (roundEmbedding H center S hS a ha T r hr hrT hfit).map =
      (RoundBallSource.completedSource H center S hS a).map ⁻¹' closedBall center (T+3*r) := by
  rw [roundEmbedding, BallSection.range_roundBallEmbedding,
    RoundBallSource.any_ballSection_patch]
  exact inter_eq_right.mpr (preimage_mono (closedBall_subset_ball hfit))

variable {H}
variable {U : Set (Ambient d)} {dataR : ℝ} (data : BallDataOn H U dataR)

/-- Restriction followed by inverse physical occurrence coordinates gives
the positive strict witness on the requested smaller round source. -/
def pullWitness (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hfit : T+3*r < S+a) {W : Set (Completion (Geometry.RoundBall.boundary d) a)}
    (hW : (RoundBallSource.completedSource H center S hS a).map ⁻¹'
      ball center (T+2*r) ⊆ W)
    (σ : (RoundBallSource.completedSource H center S hS a).RegionState W) :
    QState (RoundBallStateFamily.WitnessBasis H center T r hr hrT) :=
  RoundBallConsistency.pulledWitness
    (roundEmbedding H center S hS a ha T r hr hrT hfit)
    ((roundEmbedding_witness_image H center S hS a ha T r hr hrT hfit).subset.trans hW) σ

theorem pullWitness_mem (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T) (hrR : r ≤ dataR)
    (hfit : T+3*r < S+a) {W : Set (Completion (Geometry.RoundBall.boundary d) a)}
    (hW : (RoundBallSource.completedSource H center S hS a).map ⁻¹'
      ball center (T+2*r) ⊆ W)
    (σ : (RoundBallSource.completedSource H center S hS a).RegionState W)
    (hσ : IsConsistentOn (RoundBallSource.completedSource H center S hS a)
      data W r hrR σ) :
    pullWitness center S hS a ha T r hr hrT hfit hW σ ∈
      RoundBallStateFamily.witnessSet data center T r hr hrT hrR :=
  RoundBallConsistency.pulledWitness_isConsistent
    (roundEmbedding H center S hS a ha T r hr hrT hfit)
    (isEmbedding_roundEmbedding H center S hS a ha T r hr hrT hfit) data hrR
    ((roundEmbedding_witness_image H center S hS a ha T r hr hrT hfit).subset.trans hW) σ hσ

include ha in
theorem stateSet_nonempty_of_consistent (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hrR : r ≤ dataR) (hfit : T+3*r < S+a)
    {W : Set (Completion (Geometry.RoundBall.boundary d) a)}
    (hW : (RoundBallSource.completedSource H center S hS a).map ⁻¹'
      ball center (T+2*r) ⊆ W)
    (σ : (RoundBallSource.completedSource H center S hS a).RegionState W)
    (hσ : IsConsistentOn (RoundBallSource.completedSource H center S hS a)
      data W r hrR σ) :
    (RoundBallStateFamily.stateSet data center T r hr hrT hrR).Nonempty :=
  (RoundBallStateFamily.stateSet_nonempty_iff data center T r hr hrT hrR).mpr
    ⟨_, pullWitness_mem center S hS a ha data T r hr hrT hrR hfit hW σ hσ⟩

/-- The width-eight enlarged closed cut supplies the next strict width-two
witness, with the same physical cutoff radius and the correct open boundary. -/
theorem witnessSet_nonempty_next (r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hrR : r ≤ dataR)
    (σ : (RoundBallSource.completedSource H center S hS (8*r)).RegionState
      ((RoundBallSource.completedSource H center S hS (8*r)).map ⁻¹'
        closedBall center (S+3*r)))
    (hσ : IsConsistentOn (RoundBallSource.completedSource H center S hS (8*r))
      data ((RoundBallSource.completedSource H center S hS (8*r)).map ⁻¹'
        closedBall center (S+3*r)) r hrR σ) :
    (RoundBallStateFamily.witnessSet data center (S+r) r hr (by linarith) hrR).Nonempty := by
  have hrT : r ≤ S+r := hrS.trans (le_add_of_nonneg_right hr.le)
  have hW : (RoundBallSource.completedSource H center S hS (8*r)).map ⁻¹'
      ball center ((S+r)+2*r) ⊆
      (RoundBallSource.completedSource H center S hS (8*r)).map ⁻¹'
        closedBall center (S+3*r) := by
    rw [show S+r+2*r = S+3*r by ring]
    exact preimage_mono ball_subset_closedBall
  exact ⟨_, pullWitness_mem center S hS (8*r) (by positivity) data
    (S+r) r hr hrT hrR (by linarith) hW σ hσ⟩

theorem stateSet_nonempty_next (r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hrR : r ≤ dataR)
    (σ : (RoundBallSource.completedSource H center S hS (8*r)).RegionState
      ((RoundBallSource.completedSource H center S hS (8*r)).map ⁻¹'
        closedBall center (S+3*r)))
    (hσ : IsConsistentOn (RoundBallSource.completedSource H center S hS (8*r))
      data ((RoundBallSource.completedSource H center S hS (8*r)).map ⁻¹'
        closedBall center (S+3*r)) r hrR σ) :
    (RoundBallStateFamily.stateSet data center (S+r) r hr (by linarith) hrR).Nonempty :=
  (RoundBallStateFamily.stateSet_nonempty_iff data center (S+r) r hr (by linarith) hrR).mpr
    (witnessSet_nonempty_next center S hS data r hr hrS hrR σ hσ)

/-- Conversely, a strict witness can be placed into the larger completion
without enlarging its physical region or adding any spin factors. -/
def pushWitness (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hfit : T+3*r < S+a)
    (σ : QState (RoundBallStateFamily.WitnessBasis H center T r hr hrT)) :
    (RoundBallSource.completedSource H center S hS a).RegionState
      ((RoundBallSource.completedSource H center S hS a).map ⁻¹' ball center (T+2*r)) :=
  ((RoundBallSource.completedSource H center S hS a).restriction
    (roundEmbedding_witness_image H center S hS a ha T r hr hrT hfit).symm.subset).mapState
      (((roundEmbedding H center S hS a ha T r hr hrT hfit).toTarget
        (RoundBallStateFamily.witness r)).mapState σ)

theorem pushWitness_isConsistent (T r : ℝ) (hr : 0 < r) (hrT : r ≤ T)
    (hrR : r ≤ dataR) (hfit : T+3*r < S+a)
    (σ : QState (RoundBallStateFamily.WitnessBasis H center T r hr hrT))
    (hσ : σ ∈ RoundBallStateFamily.witnessSet data center T r hr hrT hrR) :
    IsConsistentOn (RoundBallSource.completedSource H center S hS a) data
      ((RoundBallSource.completedSource H center S hS a).map ⁻¹' ball center (T+2*r))
      r hrR (pushWitness center S hS a ha T r hr hrT hfit σ) := by
  have h := ((roundEmbedding H center S hS a ha T r hr hrT hfit).isConsistentOn_toTarget_iff
    (isEmbedding_roundEmbedding H center S hS a ha T r hr hrT hfit)
    data (RoundBallStateFamily.witness r) hrR σ).mp hσ
  exact h.restrict _ data
    (roundEmbedding_witness_image H center S hS a ha T r hr hrT hfit).symm.subset

/-- The input witness in the exact width-eight coordinates used by the
macro circuit. Its physical open ball remains unchanged. -/
def pushWorkingWitness (r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (σ : QState (RoundBallStateFamily.WitnessBasis H center S r hr hrS)) :
    (RoundBallSource.completedSource H center S hS (8*r)).RegionState
      (witnessRegion (Geometry.RoundBall.boundary d) (8*r) (2*r)) :=
  ((RoundBallSource.completedSource H center S hS (8*r)).restriction
    (RoundBallSource.witnessRegion_eq_physical H center S hS (8*r)
      (by positivity : 0 < 2*r)).subset).mapState
    (pushWitness center S hS (8*r) (by positivity) S r hr hrS (by linarith) σ)

theorem pushWorkingWitness_isConsistent (r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hrR : r ≤ dataR)
    (σ : QState (RoundBallStateFamily.WitnessBasis H center S r hr hrS))
    (hσ : σ ∈ RoundBallStateFamily.witnessSet data center S r hr hrS hrR) :
    IsConsistentOn (RoundBallSource.completedSource H center S hS (8*r)) data
      (witnessRegion (Geometry.RoundBall.boundary d) (8*r) (2*r)) r hrR
      (pushWorkingWitness center S hS r hr hrS σ) :=
  (pushWitness_isConsistent center S hS (8*r) (by positivity) data S r hr hrS hrR
    (by linarith) σ hσ).restrict _ data
      (RoundBallSource.witnessRegion_eq_physical H center S hS (8*r)
        (by positivity : 0 < 2*r)).subset

/-- A larger positive round witness supplies every smaller concentric
round witness. This lets a finite growth sequence overshoot the requested
radius and then take an actual partial trace. -/
theorem stateSet_nonempty_of_le (T r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hrT : r ≤ T) (hrR : r ≤ dataR) (hST : S ≤ T)
    (hT : (RoundBallStateFamily.stateSet data center T r hr hrT hrR).Nonempty) :
    (RoundBallStateFamily.stateSet data center S r hr hrS hrR).Nonempty := by
  rcases eq_or_lt_of_le hST with hST | hST
  · subst T
    exact hT
  · obtain ⟨σ,hσ⟩ :=
      (RoundBallStateFamily.stateSet_nonempty_iff data center T r hr hrT hrR).mp hT
    apply stateSet_nonempty_of_consistent center T (hr.trans_le hrT) (3*r)
      (by positivity) data S r hr hrS hrR (by linarith) (σ := σ) (hσ := hσ)
    rw [RoundBallStateFamily.witness_eq_physical H center T r hr hrT]
    exact preimage_mono (ball_subset_ball (by linarith))

end ExtendibilityPaper.RoundBallWitnessTransfer

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.RoundBallWitnessTransfer.roundEmbedding,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.isEmbedding_roundEmbedding,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.roundEmbedding_witness_image,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.roundEmbedding_visible_image,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.range_roundEmbedding,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.pullWitness_mem,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.stateSet_nonempty_of_consistent,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.witnessSet_nonempty_next,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.stateSet_nonempty_next,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.pushWitness_isConsistent,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.pushWorkingWitness_isConsistent,
      ``ExtendibilityPaper.RoundBallWitnessTransfer.stateSet_nonempty_of_le] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
