import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureMacro

/-! Explicit dimension-only budgets for the constructed microscopic circuit,
round causal enclosure, and collar reconstruction. These arithmetic implications
do not assert that the remaining local transport comparisons are proved. -/
noncomputable section
namespace ExtendibilityPaper.MainScales
open Geometry Geometry.TameGrowth

/-- Number of colors in the actual dimension-controlled packing schedule. -/
def colors (d : ℕ) : ℕ := packingBound d 32

/-- The reference-scale factor needed by the actual full causal enclosure. -/
def curvatureBudget (d : ℕ) : ℝ :=
  causalRoundCurvatureFactor (macroRoundHorizontalFactor (colors d)) (13/2)

def microscopic (d : ℕ) : ℝ := 1/(294912*(colors d : ℝ)^2)

def macroscopic (d : ℕ) : ℝ := 1/curvatureBudget d

theorem colors_pos (d : ℕ) : 0 < colors d :=
  one_le_packingBound_thirtyTwo d

theorem curvatureBudget_ge (d : ℕ) : 512 ≤ curvatureBudget d := by
  have h := causalRoundFactor_one (macroRoundHorizontalFactor (colors d)) (13/2)
  unfold curvatureBudget causalRoundCurvatureFactor
  nlinarith [sq_nonneg (causalRoundFactor (macroRoundHorizontalFactor (colors d)) (13/2))]

theorem curvatureBudget_pos (d : ℕ) : 0 < curvatureBudget d :=
  lt_of_lt_of_le (by norm_num) (curvatureBudget_ge d)

theorem microscopic_pos (d : ℕ) : 0 < microscopic d := by
  have h : 0 < (colors d : ℝ) := by exact_mod_cast colors_pos d
  unfold microscopic
  positivity

theorem macroscopic_pos (d : ℕ) : 0 < macroscopic d :=
  one_div_pos.mpr (curvatureBudget_pos d)

/-- The summary's order of quantifiers is literal: both positive constants
are chosen from the spatial dimension before any shape, scale, or spin system. -/
theorem constants_positive (d : ℕ) : 0 < microscopic d ∧ 0 < macroscopic d :=
  ⟨microscopic_pos d,macroscopic_pos d⟩

theorem microscopic_bound {d : ℕ} {micro r : ℝ}
    (h : micro ≤ microscopic d*r) :
    micro ≤ r/(294912*(packingBound d 32 : ℝ)^2) := by
  simpa only [microscopic,colors,one_div,div_eq_mul_inv,one_mul,mul_comm] using h

theorem curvature_bound {d : ℕ} {r R : ℝ}
    (h : r ≤ macroscopic d*R) :
    causalRoundCurvatureFactor (macroRoundHorizontalFactor (packingBound d 32)) (13/2)*r ≤ R := by
  have h' : r ≤ R/curvatureBudget d := by
    simpa only [macroscopic,one_div,div_eq_mul_inv,one_mul,mul_comm] using h
  have h'' := (le_div_iff₀ (curvatureBudget_pos d)).mp h'
  simpa only [curvatureBudget,colors,mul_comm] using h''

theorem reconstruction_bound {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (h : r ≤ macroscopic d*R) : 512*r ≤ R := by
  have hb := mul_le_mul_of_nonneg_right (curvatureBudget_ge d) hr.le
  exact hb.trans (curvature_bound h)

theorem reference_le_data {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (h : r ≤ macroscopic d*R) : r ≤ R := by
  have hb := reconstruction_bound hr h
  linarith

theorem working_width_lt {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (h : r ≤ macroscopic d*R) : 8*r < R := by
  have hb := reconstruction_bound hr h
  linarith

end ExtendibilityPaper.MainScales

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.MainScales.constants_positive,
      ``ExtendibilityPaper.MainScales.microscopic_bound,
      ``ExtendibilityPaper.MainScales.curvature_bound,
      ``ExtendibilityPaper.MainScales.reconstruction_bound,
      ``ExtendibilityPaper.MainScales.reference_le_data,
      ``ExtendibilityPaper.MainScales.working_width_lt] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
