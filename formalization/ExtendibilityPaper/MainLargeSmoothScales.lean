import ExtendibilityPaper.MainAnnulusScales
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleTameness

/-!
# Dimension-only scales for large smooth recovery

These constants are chosen before any spin system, global state, shape, or
physical scale. The microscopic constant is exactly the existing common
one. The thickness multiplier converts the actual dimension-only tame
radius of the compatible host into the common annulus transport budget.
This module proves arithmetic implications only, not a recovery theorem.
-/

noncomputable section

namespace ExtendibilityPaper.MainLargeSmoothScales

open Geometry

/-- The common microscopic constant `c`, used in `micro ≤ c * r`. -/
def microscopic (d : ℕ) : ℝ := (MainScales.constants d).microscopic

/-- The thickness multiplier `A`, used in `A * r ≤ a`. It converts the host's
tame radius `regularCompatibleTameRatio d * a` into the common macroscopic budget. -/
def thicknessMultiplier (d : ℕ) : ℝ :=
  1 / ((MainScales.constants d).macroscopic * regularCompatibleTameRatio d)

/-- The reach multiplier `S = 4`, used in `S * a ≤ R` for both boundary and equator. -/
def reachMultiplier (_d : ℕ) : ℝ := 4

theorem microscopic_eq_common (d : ℕ) :
    microscopic d = (MainScales.constants d).microscopic := rfl

theorem microscopic_pos (d : ℕ) : 0 < microscopic d :=
  (MainScales.constants d).microscopic_pos

theorem thicknessMultiplier_pos (d : ℕ) : 0 < thicknessMultiplier d :=
  one_div_pos.mpr (mul_pos (MainScales.constants d).macroscopic_pos
    (regularCompatibleTameRatio_pos d))

theorem reachMultiplier_pos (d : ℕ) : 0 < reachMultiplier d := by
  norm_num [reachMultiplier]

theorem four_le_reachMultiplier (d : ℕ) : 4 ≤ reachMultiplier d := le_rfl

theorem reciprocal_le_thicknessMultiplier (d : ℕ) :
    1 / ((MainScales.constants d).macroscopic * regularCompatibleTameRatio d) ≤
      thicknessMultiplier d := le_rfl

/-- The three positive constants depend literally on the dimension alone. -/
theorem constants_positive (d : ℕ) :
    0 < microscopic d ∧ 0 < thicknessMultiplier d ∧ 0 < reachMultiplier d ∧
      4 ≤ reachMultiplier d :=
  ⟨microscopic_pos d, thicknessMultiplier_pos d, reachMultiplier_pos d,
    four_le_reachMultiplier d⟩

theorem thickness_pos {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 0 < a :=
  (mul_pos (thicknessMultiplier_pos d) hr).trans_le hthick

theorem thickness_le_quarter {d : ℕ} {a R : ℝ}
    (hreach : reachMultiplier d * a ≤ R) : a ≤ R / 4 := by
  change 4 * a ≤ R at hreach
  linarith

/-- The full actual tame radius of the constructed host meets the common
transport and annulus scale hypothesis, without changing any constants. -/
theorem macroscopic_bound {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) :
    r ≤ (MainScales.constants d).macroscopic * regularCompatibleTameRadius d a := by
  have hpos := mul_pos (MainScales.constants d).macroscopic_pos
    (regularCompatibleTameRatio_pos d)
  have hdiv :
      r / ((MainScales.constants d).macroscopic * regularCompatibleTameRatio d) ≤ a := by
    simpa only [thicknessMultiplier, one_div, div_eq_mul_inv, one_mul, mul_comm] using hthick
  have h := (div_le_iff₀ hpos).mp hdiv
  rw [regularCompatibleTameRadius_eq_ratio d (thickness_pos hr hthick).le]
  convert h using 1
  ring

theorem tameRadius_pos {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 0 < regularCompatibleTameRadius d a :=
  regularCompatibleTameRadius_pos d (thickness_pos hr hthick)

theorem annulus_bound {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 2048 * r ≤ regularCompatibleTameRadius d a :=
  MainScales.constants_annulus_scale hr (macroscopic_bound hr hthick)

theorem reconstruction_bound {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 512 * r ≤ regularCompatibleTameRadius d a / 4 :=
  MainScales.constants_annulus_reconstruction_bound hr (macroscopic_bound hr hthick)

theorem working_width_lt_quarter {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 8 * r < regularCompatibleTameRadius d a / 4 :=
  MainScales.constants_annulus_working_width_lt hr (macroscopic_bound hr hthick)

/-- The actual closed working buffer fits strictly below the host's
one-1024th thickness budget; this also covers every smaller copy buffer. -/
theorem working_width_lt_thickness {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 8 * r < a / 1024 := by
  have h := annulus_bound hr hthick
  have hQ := regularCompatibleTameRadius_le_scale d a
  linarith

theorem working_width_lt_readout {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 8 * r < a / 512 := by
  have h := working_width_lt_thickness hr hthick
  have ha := thickness_pos hr hthick
  linarith

theorem tameRadius_le_readout {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : regularCompatibleTameRadius d a ≤ a / 512 := by
  have h := regularCompatibleTameRadius_le_scale d a
  have ha := thickness_pos hr hthick
  linarith

/-- The original recipe thickness contains the complete fixed reference
collar, with room for both sides of that collar. -/
theorem two_mul_tameRadius_le_thickness {d : ℕ} {r a : ℝ} (hr : 0 < r)
    (hthick : thicknessMultiplier d * r ≤ a) : 2 * regularCompatibleTameRadius d a ≤ a := by
  have h := regularCompatibleTameRadius_le_scale d a
  have ha := thickness_pos hr hthick
  linarith

theorem microscopic_bound {d : ℕ} {micro r : ℝ}
    (hsmall : micro ≤ microscopic d * r) :
    micro ≤ r / (294912 * (Geometry.packingBound d 32 : ℝ) ^ 2) :=
  MainScales.constants_annulus_microscopic_bound hsmall

/-- All currently required scale implications for the actual host,
readout completions, and annulus reconstruction in one statement. -/
theorem bounds {d : ℕ} {micro r a R : ℝ} (hr : 0 < r)
    (hsmall : micro ≤ microscopic d * r)
    (hthick : thicknessMultiplier d * r ≤ a) (hreach : reachMultiplier d * a ≤ R) :
    0 < a ∧ a ≤ R / 4 ∧ 0 < R ∧ 0 < regularCompatibleTameRadius d a ∧
      r ≤ (MainScales.constants d).macroscopic * regularCompatibleTameRadius d a ∧
      2048 * r ≤ regularCompatibleTameRadius d a ∧
      512 * r ≤ regularCompatibleTameRadius d a / 4 ∧
      8 * r < regularCompatibleTameRadius d a / 4 ∧
      8 * r < a / 1024 ∧ 8 * r < a / 512 ∧
      regularCompatibleTameRadius d a ≤ a / 512 ∧
      2 * regularCompatibleTameRadius d a ≤ a ∧
      micro ≤ r / (294912 * (Geometry.packingBound d 32 : ℝ) ^ 2) := by
  have ha := thickness_pos hr hthick
  have haR := thickness_le_quarter hreach
  exact ⟨ha, haR, by linarith, tameRadius_pos hr hthick, macroscopic_bound hr hthick,
    annulus_bound hr hthick, reconstruction_bound hr hthick,
    working_width_lt_quarter hr hthick, working_width_lt_thickness hr hthick,
    working_width_lt_readout hr hthick, tameRadius_le_readout hr hthick,
    two_mul_tameRadius_le_thickness hr hthick, microscopic_bound hsmall⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``microscopic, ``thicknessMultiplier, ``reachMultiplier,
      ``microscopic_eq_common, ``microscopic_pos, ``thicknessMultiplier_pos,
      ``reachMultiplier_pos, ``four_le_reachMultiplier, ``reciprocal_le_thicknessMultiplier,
      ``constants_positive, ``thickness_pos, ``thickness_le_quarter, ``macroscopic_bound,
      ``tameRadius_pos, ``annulus_bound, ``reconstruction_bound, ``working_width_lt_quarter,
      ``working_width_lt_thickness, ``working_width_lt_readout, ``tameRadius_le_readout,
      ``two_mul_tameRadius_le_thickness, ``microscopic_bound, ``bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.MainLargeSmoothScales
