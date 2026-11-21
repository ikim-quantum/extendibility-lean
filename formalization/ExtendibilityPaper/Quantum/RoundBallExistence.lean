import ExtendibilityPaper.Quantum.RoundBallWitnessTransfer
import ExtendibilityPaper.Quantum.RoundBallStateFamilyReference
import ExtendibilityPaper.Quantum.TameMacroWitness
import ExtendibilityPaper.Quantum.ImmersedDataRadius
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-!
# Positive round witnesses by bounded macro growth

The quantum macro construction is applied repeatedly at a fixed tame scale.
Each stage starts from an actual positive strict outer witness and produces
the next one. The initial witness is a literal marginal of the supplied
larger-radius data; no compatible state on a large region is assumed.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.RoundBallExistence

open Geometry Geometry.TameGrowth Geometry.MicroRecipe Geometry.WorkingCollar
open ImmersedConstraints RoundBallStateFamily RoundBallWitnessTransfer

universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {Q : ℝ}

/-- A fixed-scale actual macro channel enlarges a positive round witness
by one reference radius, uniformly in the current visible radius. -/
theorem witnessSet_nonempty_step (data : BallData H Q) (center : Ambient d)
    {r micro S : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ Q)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hQS : Q ≤ S)
    (hσ : (witnessSet data center S r hr
      (by have := TameMacroWitness.construction_scale hr hscale; linarith)
      (by have := TameMacroWitness.construction_scale hr hscale; linarith)).Nonempty) :
    (witnessSet data center (S+r) r hr
      (by have := TameMacroWitness.construction_scale hr hscale; linarith)
      (by have := TameMacroWitness.construction_scale hr hscale; linarith)).Nonempty := by
  have hconstruction := TameMacroWitness.construction_scale hr hscale
  have hQ : 0 < Q := by linarith
  have hS : 0 < S := hQ.trans_le hQS
  have hrS : r ≤ S := by linarith
  have hrQ : r ≤ Q := by linarith
  have hwQ := TameRoundBranch.working_width_lt hr hscale
  let p := Geometry.RoundBall.pointAtScale d center S Q hQ hQS
  obtain ⟨σ,hσ⟩ := hσ
  let σ₈ := pushWorkingWitness center S hS r hr hrS σ
  have hσ₈ := pushWorkingWitness_isConsistent center S hS data r hr hrS hrQ σ hσ
  obtain ⟨g⟩ := TameMacroCircuit.exists_geometricData (H := H) p hr hconstruction
    hmicro hmicroMax (fun _ => subset_univ _)
  have houtput := TameMacroWitness.output_consistent p data hr hconstruction g hscale
    hmicro hmicroMax (fun _ => subset_univ _) hdata σ₈ hσ₈
  have hex : ∃ τ : (TameStateFamily.workingSource H p (8*r) (by positivity) hwQ).RegionState
      (TameMacroRecovery.cut p (8*r) (3*r)),
      IsConsistentOn (TameStateFamily.workingSource H p (8*r) (by positivity) hwQ)
        data (TameMacroRecovery.cut p (8*r) (3*r)) r hrQ τ := ⟨_,houtput⟩
  change ∃ τ : (RoundBallSource.completedSource H center S hS (8*r)).RegionState
      (cutRegion p.collar (8*r) (8*r) (3*r)),
      IsConsistentOn (RoundBallSource.completedSource H center S hS (8*r)) data
        (cutRegion p.collar (8*r) (8*r) (3*r)) r hrQ τ at hex
  rw [Geometry.RoundBall.pointAtScale_cutRegion_eq_preimage d center S Q hQ hQS
    (8*r) (8*r) (3*r) (by positivity) (by positivity)] at hex
  obtain ⟨τ,hτ⟩ := hex
  exact witnessSet_nonempty_next center S hS data r hr hrS hrQ τ hτ

/-- A reference-covered seed and the fixed-scale growth step construct
positive witnesses at every finite radius. Compatibility is not an input. -/
theorem witnessSet_nonempty_from_seed {R : ℝ} (data : BallData H R) (center : Ambient d)
    {r micro : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13/2)*r ≤ Q)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hseed : Q+2*r ≤ R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    ∀ S (hrS : r ≤ S), (witnessSet data center S r hr hrS
      (by have := TameMacroWitness.construction_scale hr hscale; linarith)).Nonempty := by
  have hconstruction := TameMacroWitness.construction_scale hr hscale
  have hrQ : r ≤ Q := by linarith
  have hQR : Q ≤ R := by linarith
  have hrR : r ≤ R := hrQ.trans hQR
  let reduced := data.restrictRadius hQR
  have hreduced : Admission.IsReferenceExtendible reduced
      (standardScheduledConfigurations d micro r) := data.restrictRadius_extendible hQR hdata
  have hstart : (witnessSet reduced center Q r hr hrQ hrQ).Nonempty := by
    rw [show witnessSet reduced center Q r hr hrQ hrQ =
      witnessSet data center Q r hr hrQ hrR from witnessSet_restrictRadius data hQR center Q r hr hrQ hrQ]
    exact witnessSet_nonempty_of_ball_contained data center Q r hr hrQ hrR center
      (subset_univ _) (ball_subset_ball hseed)
  have transport {S T : ℝ} (hS : r ≤ S) (hT : r ≤ T) (hST : S = T)
      (h : (witnessSet reduced center S r hr hS hrQ).Nonempty) :
      (witnessSet reduced center T r hr hT hrQ).Nonempty := by
    subst T
    exact h
  have hsequence : ∀ n : ℕ, (witnessSet reduced center (Q+(n:ℝ)*r) r hr
      (by have := mul_nonneg (Nat.cast_nonneg n) hr.le; linarith) hrQ).Nonempty := by
    intro n
    induction n with
    | zero => exact transport hrQ _ (by norm_num) hstart
    | succ n ih =>
      have hstep := witnessSet_nonempty_step reduced center hr hscale hmicro hmicroMax hreduced
        (show Q ≤ Q+(n:ℝ)*r from le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hr.le)) ih
      exact transport _ _ (by push_cast; ring) hstep
  intro S hrS
  obtain ⟨n,hn⟩ := exists_nat_ge ((S-Q)/r)
  have hSn : S ≤ Q+(n:ℝ)*r := by
    have hmul := (div_le_iff₀ hr).mp hn
    linarith
  have hrn : r ≤ Q+(n:ℝ)*r := hrS.trans hSn
  have hnstate := (stateSet_nonempty_iff reduced center (Q+(n:ℝ)*r) r hr hrn hrQ).mpr (hsequence n)
  have hsmall := RoundBallWitnessTransfer.stateSet_nonempty_of_le center S reduced
    (Q+(n:ℝ)*r) r hr hrS hrn hrQ hSn hnstate
  have hwitness := (stateSet_nonempty_iff reduced center S r hr hrS hrQ).mp hsmall
  rwa [show witnessSet reduced center S r hr hrS hrQ =
    witnessSet data center S r hr hrS hrR from witnessSet_restrictRadius data hQR center S r hr hrS hrQ]
    at hwitness

/-- Existence of a consistent outer-collar witness for every round ball of
radius `S ≥ r`, under explicit dimension-only scale separation.

The construction starts from a half-data-radius seed. The conclusion concerns
the original data's reference states, not the auxiliary seed data. -/
theorem witnessSet_nonempty {R : ℝ} (data : BallData H R) (center : Ambient d)
    {r micro : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32))
      (13 / 2) * r ≤ R / 2)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r / (294912 * (packingBound d 32 : ℝ) ^ 2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    ∀ S (hrS : r ≤ S), (witnessSet data center S r hr hrS
      (by have := TameMacroWitness.construction_scale hr hscale; linarith)).Nonempty := by
  apply witnessSet_nonempty_from_seed data center hr hscale hmicro hmicroMax _ hdata
  have := TameMacroWitness.construction_scale hr hscale
  linarith

end ExtendibilityPaper.RoundBallExistence

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.RoundBallExistence.witnessSet_nonempty_step,
      ``ExtendibilityPaper.RoundBallExistence.witnessSet_nonempty_from_seed,
      ``ExtendibilityPaper.RoundBallExistence.witnessSet_nonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
