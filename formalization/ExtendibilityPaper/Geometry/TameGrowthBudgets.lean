import ExtendibilityPaper.Geometry.TameGrowthPacking

/-!
# Explicit compatible scales for the growth construction

The overlap bound is at least one. Taking growth `a/(1024m)` and microscopic
radius at most `growth/(12m)` satisfies the local slope and collar budgets.
For a concrete nonempty choice take `a=R/16384` and microscopic radius
`growth/(24m)`. The enlarged support radius `12a` then fits in the proved
physical chart ball of radius `R/512`.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.TameGrowth

/-- The actual packing color bound is always positive at ratio thirty-two. -/
theorem one_le_packingBound_thirtyTwo (d : ℕ) : 1 ≤ packingBound d 32 := by
  unfold packingBound
  apply Nat.one_le_ceil_iff.mpr
  positivity

/-- Growth amplitude associated with a net scale and overlap bound. -/
def scheduleGrowth (m : ℕ) (a : ℝ) : ℝ := a / (1024 * m)

/-- A strictly positive admissible microscopic threshold, with factor two
slack in the total erosion budget. -/
def scheduleMicro (m : ℕ) (a : ℝ) : ℝ := scheduleGrowth m a / (24 * m)

/-- One explicit source-net scale fitting all chart and support budgets. -/
def sourceNetScale (R : ℝ) : ℝ := R / 16384

theorem scheduleGrowth_pos {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    0 < scheduleGrowth m a := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  unfold scheduleGrowth
  positivity

theorem scheduleMicro_pos {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    0 < scheduleMicro m a := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hg := scheduleGrowth_pos hm ha
  unfold scheduleMicro
  positivity

/-- The explicit threshold uses half of the allowed erosion budget. -/
theorem scheduleMicro_erosion_eq {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    12 * m * scheduleMicro m a = scheduleGrowth m a / 2 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm))
  unfold scheduleMicro
  field_simp
  ring

/-- All local sheet and slab inequalities follow from one microscopic
budget. The slope bound here is stronger than the required `1/48`. -/
theorem schedule_budgets {m : ℕ} (hm : 1 ≤ m) {a micro R : ℝ}
    (ha : 0 < a) (hmicro : 0 ≤ micro)
    (herosion : 12 * m * micro ≤ scheduleGrowth m a) (hscale : 256 * a ≤ R) :
    0 < scheduleGrowth m a ∧
    micro < a ∧
    0 < scheduleGrowth m a + 4*m*micro ∧
    (scheduleGrowth m a + 4*m*micro) * (8 * (m : ℝ) / a) ≤ 1/96 ∧
    (scheduleGrowth m a + 4*m*micro) * (8 * (m : ℝ) / a) ≤ 1/48 ∧
    scheduleGrowth m a + 4*m*micro + 4*micro ≤ a/512 ∧
    scheduleGrowth m a + 4*m*micro + 4*micro ≤ R/32 ∧
    2*a + 2*micro ≤ R/32 ∧
    scheduleGrowth m a + 4*m*micro + 2*micro ≤ R/32 - 2*micro := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hg := scheduleGrowth_pos hm ha
  have hgm : scheduleGrowth m a * m = a/1024 := by
    unfold scheduleGrowth
    field_simp
  have hgle : scheduleGrowth m a ≤ a/1024 := by
    nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hm')]
  have hmic : 12*micro ≤ scheduleGrowth m a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hmicro]
  have hamplitude : scheduleGrowth m a + 4*m*micro ≤ (4/3:ℝ)*scheduleGrowth m a := by
    linarith
  have hampm := mul_le_mul_of_nonneg_right hamplitude hmpos.le
  have hslope : (scheduleGrowth m a + 4*m*micro) * (8 * (m : ℝ) / a) ≤ 1/96 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha).mpr
    nlinarith
  have hheight : scheduleGrowth m a + 4*m*micro + 4*micro ≤ a/512 := by
    linarith
  have hmicra : micro < a := by linarith
  refine ⟨hg,hmicra,?_,hslope,?_,hheight,?_,?_,?_⟩
  · positivity
  · exact hslope.trans (by norm_num)
  · linarith
  · linarith
  · linarith

/-- Every microscopic radius up to the positive explicit threshold satisfies
the erosion budget used in `schedule_budgets`. -/
theorem erosion_le_of_micro_le_scheduleMicro {m : ℕ} (hm : 1 ≤ m)
    {a micro : ℝ} (ha : 0 < a) (hmicro : micro ≤ scheduleMicro m a) :
    12 * m * micro ≤ scheduleGrowth m a := by
  have h := mul_le_mul_of_nonneg_left hmicro (show (0 : ℝ) ≤ 12*m by positivity)
  rw [scheduleMicro_erosion_eq hm] at h
  linarith [scheduleGrowth_pos hm ha]

/-- In terms of curvature radius the microscopic threshold is an explicit
positive dimension-only multiple of `R`. -/
theorem scheduleMicro_sourceNetScale_eq (m : ℕ) (R : ℝ) :
    scheduleMicro m (sourceNetScale R) = R / (402653184 * (m : ℝ)^2) := by
  unfold scheduleMicro scheduleGrowth sourceNetScale
  ring

/-- The chosen source scale satisfies both the graph-chart budget and the
physical support-ball budget. -/
theorem sourceNetScale_budgets {R : ℝ} (hR : 0 < R) :
    0 < sourceNetScale R ∧ 256 * sourceNetScale R ≤ R ∧
      12 * sourceNetScale R ≤ R / 512 := by
  unfold sourceNetScale
  constructor
  · positivity
  constructor <;> linarith

/-- Fully explicit nonempty scales, with all local height, slope and support
constraints proved from the curvature radius and dimension. -/
theorem explicit_uniform_schedule_budgets (d : ℕ) {R : ℝ} (hR : 0 < R) :
    let m := packingBound d 32
    let a := sourceNetScale R
    let growth := scheduleGrowth m a
    let micro := scheduleMicro m a
    0 < a ∧ 0 < growth ∧ 0 < micro ∧ micro < a ∧
      12*m*micro ≤ growth ∧ 256*a ≤ R ∧ 12*a ≤ R/512 ∧
      0 < growth + 4*m*micro ∧
      (growth + 4*m*micro) * (8 * (m : ℝ) / a) ≤ 1/48 ∧
      growth + 4*m*micro + 4*micro ≤ a/512 ∧
      growth + 4*m*micro + 4*micro ≤ R/32 ∧
      2*a + 2*micro ≤ R/32 ∧
      growth + 4*m*micro + 2*micro ≤ R/32 - 2*micro := by
  dsimp only
  have hm := one_le_packingBound_thirtyTwo d
  obtain ⟨ha,hscale,hsupport⟩ := sourceNetScale_budgets hR
  have hmicro := scheduleMicro_pos hm ha
  have herosion := erosion_le_of_micro_le_scheduleMicro hm ha (le_refl (scheduleMicro _ _))
  obtain ⟨hg,hma,hamp,_,hslope,hsmall,hheight,hbox,hbuffer⟩ :=
    schedule_budgets hm ha hmicro.le herosion hscale
  exact ⟨ha,hg,hmicro,hma,herosion,hscale,hsupport,hamp,hslope,hsmall,hheight,hbox,hbuffer⟩

end ExtendibilityPaper.Geometry.TameGrowth
