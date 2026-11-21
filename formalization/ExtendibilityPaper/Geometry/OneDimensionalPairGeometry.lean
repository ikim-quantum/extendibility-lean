import ExtendibilityPaper.Geometry.OneDimensionalCoordinates
import ExtendibilityPaper.Geometry.RegionConfiguration
import Mathlib.Analysis.Convex.Segment

/-! # Recovery for arbitrary named endpoints on the physical line

The input endpoint and the discarded-side endpoint are arbitrary distinct
points.  Their separation is unrestricted.  An actual oriented line chart
identifies the literal open-segment recipe with the existing point-base
graph recipe; no chart or target enclosing radius is an assumption.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.OneDimensionalPairRecovery
open Geometry Geometry.MicroRecipe
open OneDimensional

variable (x y : Ambient 1)

/-- The order of the two arguments names the input and discarded sides. -/
def configuration (a : ℝ) : Configuration (Ambient 1) :=
  Configuration.fromRegions (openSegment ℝ x y) (ball x a) (ball y a)

@[simp] theorem configuration_input (a : ℝ) :
    (configuration x y a).input = ball x a := Configuration.fromRegions_input _ _ _

@[simp] theorem configuration_discardedSide (a : ℝ) :
    (configuration x y a).discardedSide = ball y a :=
  Configuration.fromRegions_discardedSide _ _ _

theorem configuration_support (a : ℝ) :
    (configuration x y a).support = (openSegment ℝ x y ∪ ball x a) ∪ ball y a :=
  Configuration.fromRegions_support _ _ _

variable (hxy : x ≠ y)

include hxy

private theorem gap_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)

def direction : Ambient 1 := ‖y - x‖⁻¹ • (y - x)

theorem direction_norm : ‖direction x y‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (gap_pos x y hxy))]
  exact inv_mul_cancel₀ (gap_pos x y hxy).ne'

def coordinates : ℝ ≃ₜ Ambient 1 := line x (direction x y) (direction_norm x y hxy)

@[simp] theorem coordinates_apply (t : ℝ) :
    coordinates x y hxy t = x + (t / ‖y - x‖) • (y - x) := by
  simp only [coordinates, line_apply, direction, smul_smul, div_eq_mul_inv]

@[simp] theorem coordinates_zero : coordinates x y hxy 0 = x := by
  simp only [coordinates_apply, zero_div, zero_smul, add_zero]

@[simp] theorem coordinates_gap : coordinates x y hxy ‖y-x‖ = y := by
  simp only [coordinates_apply, div_self (gap_pos x y hxy).ne', one_smul, add_sub_cancel]

theorem coordinates_image_Ioo :
    coordinates x y hxy '' Ioo 0 ‖y-x‖ = openSegment ℝ x y := by
  rw [openSegment_eq_image']
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / ‖y-x‖, ⟨div_pos ht.1 (gap_pos x y hxy),
      (div_lt_one (gap_pos x y hxy)).mpr ht.2⟩, ?_⟩
    exact (coordinates_apply x y hxy t).symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * ‖y-x‖, ⟨mul_pos ht.1 (gap_pos x y hxy), ?_⟩, ?_⟩
    · simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 (gap_pos x y hxy)
    · rw [coordinates_apply, mul_div_cancel_right₀ _ (gap_pos x y hxy).ne']

theorem coordinates_image_Icc :
    coordinates x y hxy '' Icc 0 ‖y-x‖ = segment ℝ x y := by
  rw [segment_eq_image']
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / ‖y-x‖, ⟨div_nonneg ht.1 (gap_pos x y hxy).le,
      (div_le_one (gap_pos x y hxy)).mpr ht.2⟩, ?_⟩
    exact (coordinates_apply x y hxy t).symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t * ‖y-x‖, ⟨mul_nonneg ht.1 (gap_pos x y hxy).le, ?_⟩, ?_⟩
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (gap_pos x y hxy).le
    · rw [coordinates_apply, mul_div_cancel_right₀ _ (gap_pos x y hxy).ne']

/-- In the actual one-dimensional ambient space the open segment is the
physical interior of the closed interval with these endpoints. -/
theorem interior_segment : interior (segment ℝ x y) = openSegment ℝ x y := by
  rw [← coordinates_image_Icc x y hxy,
    ← (coordinates x y hxy).image_interior, interior_Icc]
  exact coordinates_image_Ioo x y hxy

theorem configuration_isBounded (a : ℝ) :
    Bornology.IsBounded (configuration x y a).support := by
  rw [configuration_support]
  have hs : Bornology.IsBounded (openSegment ℝ x y) := by
    rw [← coordinates_image_Ioo x y hxy]
    exact ((isCompact_Icc.image (coordinates x y hxy).continuous).isBounded).subset
      (image_mono Ioo_subset_Icc_self)
  exact (hs.union isBounded_ball).union isBounded_ball

def lens : GraphLens (Ambient 0) := constantLens 0 ‖y-x‖ (gap_pos x y hxy)

def chart : (Ambient 0 × ℝ) ≃ₜ Ambient 1 :=
  (Homeomorph.uniqueProd (Ambient 0) ℝ).trans (coordinates x y hxy)

theorem chart_affine : EqOn (chart x y hxy)
    (fun p => x + p.2 • direction x y) (lens x y hxy).closedLens := by
  intro p _
  exact line_apply x (direction x y) (direction_norm x y hxy) p.2

theorem chart_interior :
    chart x y hxy '' (lens x y hxy).interior = openSegment ℝ x y := by
  rw [← coordinates_image_Ioo x y hxy]
  exact recipe_interior x (direction x y) (direction_norm x y hxy)
    0 ‖y-x‖ 1 (‖y-x‖+1) (gap_pos x y hxy) zero_lt_one (by simp)

theorem chart_lowerSheet : chart x y hxy '' (lens x y hxy).lowerSheet = {x} := by
  rw [(lens x y hxy).image_lowerSheet_eq_singleton (chart x y hxy)]
  exact congrArg singleton (coordinates_zero x y hxy)

theorem chart_upperSheet : chart x y hxy '' (lens x y hxy).upperSheet = {y} := by
  rw [(lens x y hxy).image_upperSheet_eq_singleton (chart x y hxy)]
  exact congrArg singleton (coordinates_gap x y hxy)

/-- Equality of every region, with the originally named endpoint roles. -/
theorem configuration_eq_pushforward (a : ℝ) :
    configuration x y a = (lens x y hxy).pushforwardConfiguration (chart x y hxy) a := by
  change Configuration.fromRegions _ _ _ = Configuration.fromRegions _ _ _
  rw [chart_interior, chart_lowerSheet, chart_upperSheet, thickening_singleton,
    thickening_singleton]

end ExtendibilityPaper.OneDimensionalPairRecovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.OneDimensionalPairRecovery.interior_segment,
      ``ExtendibilityPaper.OneDimensionalPairRecovery.configuration_isBounded,
      ``ExtendibilityPaper.OneDimensionalPairRecovery.configuration_eq_pushforward] do
    unless (← getEnv).contains decl do throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
