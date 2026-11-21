import ExtendibilityPaper.Geometry.RoundSphereStandardStep
import ExtendibilityPaper.Geometry.RoundBallIteration

/-!
# Actual reconstruction circuits for every round ball

A closed seed strictly inside the open reference ball grows to any closed
target ball of at least the reference radius. All gates are literal standard
configurations at the original fixed microscopic and reference scales. Every
complete reference ball stays in the target's strict two-radius outer witness.
No lower bound making the target much larger than the reference is imposed.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.RoundBall
open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]

/-- The exact standard gate and one whole reference ball in a specified
open round witness. -/
def StandardGateInBall (micro r target : ℝ) (gate : Gate (Ambient d)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r, gate = cfg.toGate ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r ∧ ball c r ⊆ ball (0 : Ambient d) (target+2*r)

/-- Constructed round reconstruction at every radius at least `r`, using
only the original fixed-radius standard configurations. The seed is strictly
inside the open reference ball, so spins on its boundary are treated exactly. -/
theorem exists_standard_growth_circuit {r target micro : ℝ}
    (hr : 0 < r) (hrtarget : r ≤ target) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    let step := scheduleGrowth (packingBound d 32) (macroNetScale r)
    0 < r-step ∧ r-step < r ∧
    closedBall (0 : Ambient d) (r-step) ⊆ ball 0 r ∧
    ∃ C : Circuit (Ambient d), 0 < C.length ∧
      C.Transforms (closedBall 0 (r-step)) (closedBall 0 target) ∧
      ∀ L ∈ C, ∀ j, StandardGateInBall micro r target (L.gate j) := by
  dsimp only
  let m := packingBound d 32
  let step := scheduleGrowth m (macroNetScale r)
  have hm : 1 ≤ m := one_le_packingBound_thirtyTwo d
  have hstep : 0 < step := scheduleGrowth_pos hm (macroNetScale_pos hr)
  have hmicroMax' : micro ≤ scheduleMicro m (macroNetScale r) := by
    rwa [scheduleMicro_macroNetScale_eq]
  have hbudgets := RoundSphere.round_schedule_budgets hm hr (le_refl r) hmicro.le hmicroMax'
    (start := (0 : ℝ)) (by simpa using hstep.le)
  have hstepSmall : step < r := hbudgets.2.2.2.2.2.2.2.2.2.1
  refine ⟨sub_pos.mpr hstepSmall,by linarith,closedBall_subset_ball (by linarith),?_⟩
  apply Circuit.exists_round_growth (fun S => closedBall (0 : Ambient d) S)
    (fun _ _ h => closedBall_subset_closedBall h) (StandardGateInBall micro r target)
    (by omega : 0 < m) hstep hrtarget
  · obtain ⟨C,hlen,hrun,hgate⟩ := RoundSphere.exists_standard_closedBall_step hr hr
      (le_refl r) hrtarget hmicro hmicroMax' (start := -step)
      (by simpa only [abs_neg,abs_of_pos hstep] using le_refl step)
    refine ⟨C,hlen,?_,hgate⟩
    convert hrun using 1 <;> congr 1 <;> ring
  · intro S hSr hST
    have hS : 0 < S := hr.trans_le hSr
    obtain ⟨C,hlen,hrun,hgate⟩ := RoundSphere.exists_standard_closedBall_step hS hr
      hSr hST hmicro hmicroMax' (start := 0) (by simpa using hstep.le)
    exact ⟨C,hlen,by simpa only [add_zero] using hrun,hgate⟩

end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.Geometry.RoundBall.exists_standard_growth_circuit do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Round growth depends on forbidden axiom {ax}"
