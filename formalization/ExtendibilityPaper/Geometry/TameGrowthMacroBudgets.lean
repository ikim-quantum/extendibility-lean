import ExtendibilityPaper.Geometry.TameGrowthBudgets

/-!
# Fixed-radius repeated growth passes

The source net scale is one twelfth of the prescribed physical gate radius.
Exactly `61440*m` passes of growth `r₁/(12288*m)` move the signed starting
height from `-2*r₁` to `3*r₁`. Every pass uses the same original normal collar.
The estimates below keep all shifted sheets inside that collar and give
an explicit positive microscopic threshold and total circuit depth.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.TameGrowth

/-- Source net scale for a prescribed fixed physical gate radius. -/
def macroNetScale (r₁ : ℝ) : ℝ := r₁ / 12

/-- Number of small growth passes across the five-radius strip. -/
def macroPasses (m : ℕ) : ℕ := 61440 * m

/-- Signed height at the start of the `k`th pass. -/
def macroStart (m : ℕ) (r₁ : ℝ) (k : ℕ) : ℝ :=
  -2*r₁ + k * scheduleGrowth m (macroNetScale r₁)

theorem macroNetScale_pos {r₁ : ℝ} (hr : 0 < r₁) : 0 < macroNetScale r₁ := by
  unfold macroNetScale
  positivity

theorem scheduleGrowth_macroNetScale_eq (m : ℕ) (r₁ : ℝ) :
    scheduleGrowth m (macroNetScale r₁) = r₁ / (12288 * m) := by
  unfold scheduleGrowth macroNetScale
  ring

/-- The microscopic threshold is a dimension-only multiple of the fixed
gate radius when `m` is the dimension-dependent packing bound. -/
theorem scheduleMicro_macroNetScale_eq (m : ℕ) (r₁ : ℝ) :
    scheduleMicro m (macroNetScale r₁) = r₁ / (294912 * (m : ℝ)^2) := by
  unfold scheduleMicro scheduleGrowth macroNetScale
  ring

@[simp]
theorem macroStart_zero (m : ℕ) (r₁ : ℝ) : macroStart m r₁ 0 = -2*r₁ := by
  simp [macroStart]

theorem macroStart_succ (m : ℕ) (r₁ : ℝ) (k : ℕ) :
    macroStart m r₁ (k+1) = macroStart m r₁ k + scheduleGrowth m (macroNetScale r₁) := by
  simp only [macroStart, Nat.cast_add, Nat.cast_one]
  ring

theorem macroPasses_mul_growth {m : ℕ} (hm : 1 ≤ m) (r₁ : ℝ) :
    (macroPasses m : ℝ) * scheduleGrowth m (macroNetScale r₁) = 5*r₁ := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm))
  rw [scheduleGrowth_macroNetScale_eq]
  simp only [macroPasses, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- The terminal pass reaches exactly the upper end of the target strip. -/
theorem macroStart_last {m : ℕ} (hm : 1 ≤ m) (r₁ : ℝ) :
    macroStart m r₁ (macroPasses m) = 3*r₁ := by
  unfold macroStart
  rw [macroPasses_mul_growth hm]
  ring

theorem macroStart_bounds {m : ℕ} (hm : 1 ≤ m) {r₁ : ℝ} (hr : 0 < r₁)
    {k : ℕ} (hk : k ≤ macroPasses m) :
    -2*r₁ ≤ macroStart m r₁ k ∧ macroStart m r₁ k ≤ 3*r₁ := by
  have hg := scheduleGrowth_pos hm (macroNetScale_pos hr)
  have hk' : (k : ℝ) ≤ macroPasses m := by exact_mod_cast hk
  have hprod := mul_le_mul_of_nonneg_right hk' hg.le
  rw [macroPasses_mul_growth hm] at hprod
  have hnonneg : 0 ≤ (k : ℝ) * scheduleGrowth m (macroNetScale r₁) := by positivity
  unfold macroStart
  constructor <;> linarith

theorem abs_macroStart_le {m : ℕ} (hm : 1 ≤ m) {r₁ : ℝ} (hr : 0 < r₁)
    {k : ℕ} (hk : k ≤ macroPasses m) : |macroStart m r₁ k| ≤ 3*r₁ := by
  obtain ⟨hlo,hhi⟩ := macroStart_bounds hm hr hk
  exact abs_le.mpr ⟨by linarith,hhi⟩

/-- Each pass has `m` color layers, so the total depth is explicit. -/
theorem macro_total_depth (m : ℕ) : macroPasses m * m = 61440*m^2 := by
  unfold macroPasses
  ring

/-- Fixed-radius geometry and the basic source-net budgets. -/
theorem macroNetScale_budgets {r₁ R : ℝ} (hr : 0 < r₁) (hR : 128*r₁ ≤ R) :
    0 < macroNetScale r₁ ∧ 256*macroNetScale r₁ ≤ R ∧
      8*macroNetScale r₁ ≤ R ∧ 6*(2*macroNetScale r₁) = r₁ := by
  unfold macroNetScale
  exact ⟨by positivity,by linarith,by linarith,by ring⟩

/-- Uniform quantitative budgets for every pass, including its signed
starting height. The start bound also holds at the terminal endpoint. -/
theorem macro_schedule_budgets {m : ℕ} (hm : 1 ≤ m) {r₁ R micro : ℝ}
    (hr : 0 < r₁) (hR : 128*r₁ ≤ R) (hmicro : 0 ≤ micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁)) :
    let a := macroNetScale r₁
    let growth := scheduleGrowth m a
    0 < growth ∧ micro < a ∧ micro ≤ 3*(2*a) ∧
      12*m*micro ≤ growth ∧
      (growth + 4*m*micro) * (8*(m : ℝ)/a) ≤ 1/48 ∧
      growth + 4*m*micro + 4*micro ≤ a/512 ∧
      2*a + 2*micro ≤ R/32 ∧
      ∀ k ≤ macroPasses m,
        |macroStart m r₁ k| ≤ 3*r₁ ∧
        |macroStart m r₁ k| + growth + 4*m*micro + 4*micro ≤ R/32 := by
  dsimp only
  obtain ⟨ha,hscale,_,_⟩ := macroNetScale_budgets hr hR
  have herosion := erosion_le_of_micro_le_scheduleMicro hm ha hmicroMax
  obtain ⟨hg,hma,_,_,hslope,hsmall,_,hsize,_⟩ :=
    schedule_budgets hm ha hmicro herosion hscale
  refine ⟨hg,hma,by linarith,herosion,hslope,hsmall,hsize,?_⟩
  intro k hk
  have hstart := abs_macroStart_le hm hr hk
  refine ⟨hstart,?_⟩
  change scheduleGrowth m (macroNetScale r₁) + 4*m*micro + 4*micro ≤ (r₁/12)/512 at hsmall
  linarith

/-- The complete local height budget stays in a half-radius enlargement
of the five-radius strip. This bounds sheets and their microscopic slabs. -/
theorem macro_shifted_height_mem_strip {m : ℕ} (hm : 1 ≤ m) {r₁ R micro : ℝ}
    (hr : 0 < r₁) (hR : 128*r₁ ≤ R) (hmicro : 0 ≤ micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁))
    {k : ℕ} (hk : k ≤ macroPasses m) {u : ℝ}
    (hu : |u| ≤ scheduleGrowth m (macroNetScale r₁) + 4*m*micro + 4*micro) :
    macroStart m r₁ k + u ∈ Set.Icc (-2*r₁-r₁/2) (3*r₁+r₁/2) := by
  obtain ⟨_,_,_,_,_,hsmall,_,_⟩ := macro_schedule_budgets hm hr hR hmicro hmicroMax
  obtain ⟨hlo,hhi⟩ := macroStart_bounds hm hr hk
  obtain ⟨hulo,huhi⟩ := abs_le.mp hu
  change scheduleGrowth m (macroNetScale r₁) + 4*m*micro + 4*micro ≤ (r₁/12)/512 at hsmall
  constructor <;> linarith

/-- The dimension-dependent packing count supplies every required positive
scale, signed-height budget, and the exact total depth. -/
theorem explicit_macro_schedule_budgets (d : ℕ) {r₁ R micro : ℝ}
    (hr : 0 < r₁) (hR : 128*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r₁)) :
    let m := packingBound d 32
    let a := macroNetScale r₁
    let growth := scheduleGrowth m a
    0 < a ∧ 0 < growth ∧ 0 < scheduleMicro m a ∧
      micro < a ∧ micro ≤ 3*(2*a) ∧ 12*m*micro ≤ growth ∧
      256*a ≤ R ∧ 8*a ≤ R ∧ 6*(2*a) = r₁ ∧
      (growth+4*m*micro) * (8*(m : ℝ)/a) ≤ 1/48 ∧
      growth+4*m*micro+4*micro ≤ a/512 ∧
      2*a+2*micro ≤ R/32 ∧
      macroStart m r₁ 0 = -2*r₁ ∧
      macroStart m r₁ (macroPasses m) = 3*r₁ ∧
      macroPasses m*m = 61440*m^2 ∧
      scheduleMicro m a = r₁/(294912*(m : ℝ)^2) ∧
      ∀ k ≤ macroPasses m,
        |macroStart m r₁ k| ≤ 3*r₁ ∧
        |macroStart m r₁ k|+growth+4*m*micro+4*micro ≤ R/32 := by
  dsimp only
  have hm := one_le_packingBound_thirtyTwo d
  obtain ⟨ha,hscale,height,hrecipe⟩ := macroNetScale_budgets hr hR
  obtain ⟨hg,hma,hmrecipe,herosion,hslope,hsmall,hsize,hstart⟩ :=
    macro_schedule_budgets hm hr hR hmicro.le hmicroMax
  exact ⟨ha,hg,scheduleMicro_pos hm ha,hma,hmrecipe,herosion,hscale,height,hrecipe,
    hslope,hsmall,hsize,macroStart_zero _ _,macroStart_last hm _,macro_total_depth _,
    scheduleMicro_macroNetScale_eq _ _,hstart⟩

end ExtendibilityPaper.Geometry.TameGrowth

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.macroStart_succ,
      ``ExtendibilityPaper.Geometry.TameGrowth.macroStart_last,
      ``ExtendibilityPaper.Geometry.TameGrowth.macro_schedule_budgets,
      ``ExtendibilityPaper.Geometry.TameGrowth.macro_shifted_height_mem_strip,
      ``ExtendibilityPaper.Geometry.TameGrowth.explicit_macro_schedule_budgets] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
