import ExtendibilityPaper.Geometry.TameGrowthMacroBudgets

/-! # Fixed-reference-radius growth budgets starting at a round reference ball -/

noncomputable section
namespace ExtendibilityPaper.Geometry.RoundSphere
open TameGrowth

/-- The first round pass may start one step inside the reference sphere;
all later passes start on their current sphere. These quantitative bounds
keep both cases inside the direct spherical chart. -/
theorem round_schedule_budgets {m : ℕ} (hm : 1 ≤ m)
    {r S micro start : ℝ} (hr : 0 < r) (hrS : r ≤ S)
    (hmicro : 0 ≤ micro) (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r))
    (hstart : |start| ≤ scheduleGrowth m (macroNetScale r)) :
    let a := macroNetScale r
    let growth := scheduleGrowth m a
    0 < a ∧ 0 < growth ∧ micro < a ∧
      (growth+4*m*micro)*(8*(m : ℝ)/a) ≤ 1/48 ∧
      2*a ≤ S/5 ∧ 2*a+2*micro ≤ 7*S/40 ∧
      |start|+growth+4*m*micro+4*micro ≤ S/128 ∧
      growth+4*m*micro+micro ≤ 12*a ∧
      micro ≤ 6*a ∧ growth < r ∧
      growth+4*m*micro+4*micro ≤ a/512 := by
  dsimp only
  have ha := macroNetScale_pos hr
  have herosion := erosion_le_of_micro_le_scheduleMicro hm ha hmicroMax
  obtain ⟨hg,hma,_,_,hslope,hsmall,_,_,_⟩ :=
    schedule_budgets hm ha hmicro herosion (le_refl (256*macroNetScale r))
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmul : 0 ≤ 4*m*micro := by positivity
  have hgrowthSmall : scheduleGrowth m (macroNetScale r) ≤ macroNetScale r/512 := by
    linarith
  have hmicroSmall : micro ≤ macroNetScale r/2048 := by linarith
  have haeq : macroNetScale r = r/12 := rfl
  refine ⟨ha,hg,hma,hslope,?_,?_,?_,?_,?_,?_,hsmall⟩
  · rw [haeq]
    linarith
  · rw [haeq] at hmicroSmall ⊢
    linarith
  · change scheduleGrowth m (r/12) ≤ r/12/512 at hgrowthSmall
    change scheduleGrowth m (r/12)+4*m*micro+4*micro ≤ r/12/512 at hsmall
    change |start| ≤ scheduleGrowth m (r/12) at hstart
    change |start|+scheduleGrowth m (r/12)+4*m*micro+4*micro ≤ S/128
    linarith
  · linarith
  · linarith
  · rw [haeq] at hgrowthSmall
    linarith

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.Geometry.RoundSphere.round_schedule_budgets do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Round schedule depends on forbidden axiom {ax}"
