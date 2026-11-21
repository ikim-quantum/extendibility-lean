import ExtendibilityPaper.Quantum.RoundBallStateFamily
import ExtendibilityPaper.Quantum.ImmersedLocalWitnessHost

/-!
# Actual round-ball states from a single admitted reference host

If the entire strict outer witness ball fits inside one admitted original
data ball, restricting its supplied density matrix constructs a positive
consistent witness. This is a sufficient local base case, with no general
nonemptiness or large-ball existence assertion.
-/

noncomputable section
namespace ExtendibilityPaper.RoundBallStateFamily

open Geometry Geometry.RoundBall WorkingCollar ImmersedConstraints

universe u
variable {d : ℕ} [NeZero d]
variable (H : AmbientSpinSystem.{0,u} (Ambient d))

def witnessBranch (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    BallSection (source H center S r hr hrS) center (S+2*r) :=
  RoundBallSource.ballSection H center S (hr.trans_le hrS) (3*r) (by positivity)
    center (S+2*r) (by
      intro x hx
      exact (Metric.ball_subset_closedBall hx).trans (show S+2*r ≤ S+3*r by linarith))

theorem witnessBranch_patch (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    (witnessBranch H center S r hr hrS).patch = witness r := by
  rw [RoundBallSource.any_ballSection_patch, witness_eq_physical H center S r hr hrS]

theorem witness_subset_branch (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) :
    witness r ⊆ (witnessBranch H center S r hr hrS).patch := by
  rw [witnessBranch_patch]

variable {H}
variable {U : Set (Ambient d)} {dataR : ℝ} (data : BallDataOn H U dataR)

/-- The witness is explicitly a partial trace of a supplied reference,
followed by the physical-to-source tensor coordinate change. -/
def referenceWitness (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (host : Ambient d) (hhost : Metric.ball host dataR ⊆ U)
    (hcontain : Metric.ball center (S+2*r) ⊆ Metric.ball host dataR) :
    QState (WitnessBasis H center S r hr hrS) :=
  ((source H center S r hr hrS).restriction (witness_subset_branch H center S r hr hrS)).mapState
    ((witnessBranch H center S r hr hrS).hostReference data host hhost hcontain)

theorem referenceWitness_mem (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hrR : r ≤ dataR) (host : Ambient d) (hhost : Metric.ball host dataR ⊆ U)
    (hcontain : Metric.ball center (S+2*r) ⊆ Metric.ball host dataR) :
    referenceWitness data center S r hr hrS host hhost hcontain ∈
      witnessSet data center S r hr hrS hrR :=
  (witnessBranch H center S r hr hrS).restricted_hostReference_isConsistentOn data
    host hhost hcontain r hrR (witness_subset_branch H center S r hr hrS)

/-- The literal original-occurrence density obtained from that witness. -/
def referenceState (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (host : Ambient d) (hhost : Metric.ball host dataR ⊆ U)
    (hcontain : Metric.ball center (S+2*r) ⊆ Metric.ball host dataR) :
    QState (OriginalBasis H center S (hr.trans_le hrS)) :=
  (witnessReadout center S r hr hrS).mapState
    (referenceWitness data center S r hr hrS host hhost hcontain)

theorem referenceState_mem (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hrR : r ≤ dataR) (host : Ambient d) (hhost : Metric.ball host dataR ⊆ U)
    (hcontain : Metric.ball center (S+2*r) ⊆ Metric.ball host dataR) :
    referenceState data center S r hr hrS host hhost hcontain ∈
      stateSet data center S r hr hrS hrR := by
  apply (mem_stateSet_iff data center S r hr hrS hrR _).mpr
  exact ⟨_, referenceWitness_mem data center S r hr hrS hrR host hhost hcontain, rfl⟩

theorem witnessSet_nonempty_of_ball_contained (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)
    (host : Ambient d) (hhost : Metric.ball host dataR ⊆ U)
    (hcontain : Metric.ball center (S+2*r) ⊆ Metric.ball host dataR) :
    (witnessSet data center S r hr hrS hrR).Nonempty :=
  ⟨_, referenceWitness_mem data center S r hr hrS hrR host hhost hcontain⟩

theorem rawSet_nonempty_of_ball_contained (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)
    (host : Ambient d) (hhost : Metric.ball host dataR ⊆ U)
    (hcontain : Metric.ball center (S+2*r) ⊆ Metric.ball host dataR) :
    (rawSet data center S r hr hrS hrR).Nonempty :=
  (rawSet_nonempty_iff data center S r hr hrS hrR).mpr
    (witnessSet_nonempty_of_ball_contained data center S r hr hrS hrR host hhost hcontain)

theorem stateSet_nonempty_of_ball_contained (center : Ambient d) (S r : ℝ)
    (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR)
    (host : Ambient d) (hhost : Metric.ball host dataR ⊆ U)
    (hcontain : Metric.ball center (S+2*r) ⊆ Metric.ball host dataR) :
    (stateSet data center S r hr hrS hrR).Nonempty :=
  ⟨_, referenceState_mem data center S r hr hrS hrR host hhost hcontain⟩

end ExtendibilityPaper.RoundBallStateFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.RoundBallStateFamily.witnessBranch,
      ``ExtendibilityPaper.RoundBallStateFamily.referenceWitness_mem,
      ``ExtendibilityPaper.RoundBallStateFamily.referenceState_mem,
      ``ExtendibilityPaper.RoundBallStateFamily.rawSet_nonempty_of_ball_contained,
      ``ExtendibilityPaper.RoundBallStateFamily.stateSet_nonempty_of_ball_contained] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
