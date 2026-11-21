import ExtendibilityPaper.Geometry.MicroRecipe
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extending graph heights from the closed unit disk

The radial projection onto the closed unit ball is nonexpansive in a real
inner-product space. Its proof uses the projection variational inequality and
does not require completeness. Composing disk heights with this projection
preserves their Lipschitz constants, their exact disk values, and their common
boundary values; the two extended heights agree everywhere outside the disk.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Radial metric projection onto the closed unit ball. -/
def unitBallProjection (x : E) : E := (max 1 ‖x‖)⁻¹ • x

theorem unitBallProjection_eq_self (x : E) (hx : ‖x‖ ≤ 1) :
    unitBallProjection x = x := by
  simp [unitBallProjection, max_eq_left hx]

theorem unitBallProjection_norm_of_one_le (x : E) (hx : 1 ≤ ‖x‖) :
    ‖unitBallProjection x‖ = 1 := by
  have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  simp only [unitBallProjection, max_eq_right hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

theorem unitBallProjection_norm_le (x : E) : ‖unitBallProjection x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · rwa [unitBallProjection_eq_self x hx]
  · exact (unitBallProjection_norm_of_one_le x (le_of_not_ge hx)).le

/-- The radial projection satisfies the characterizing projection inequality. -/
theorem unitBallProjection_variational (x z : E) (hz : ‖z‖ ≤ 1) :
    inner ℝ (x - unitBallProjection x) (z - unitBallProjection x) ≤ 0 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [unitBallProjection_eq_self x hx, sub_self, inner_zero_left]
  · have hxgt : 1 < ‖x‖ := lt_of_not_ge hx
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans hxgt
    have hp : ‖unitBallProjection x‖ = 1 := unitBallProjection_norm_of_one_le x hxgt.le
    have hscale : ‖x‖ • unitBallProjection x = x := by
      simp only [unitBallProjection, max_eq_right hxgt.le, smul_smul,
        mul_inv_cancel₀ hxpos.ne', one_smul]
    have hdiff : x - unitBallProjection x = (‖x‖ - 1) • unitBallProjection x := by
      rw [sub_smul, one_smul, hscale]
    have hinner : inner ℝ (unitBallProjection x) z ≤ 1 := by
      have h := real_inner_le_norm (unitBallProjection x) z
      rw [hp, one_mul] at h
      exact h.trans hz
    rw [hdiff, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hp,
      one_pow]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxgt.le) (sub_nonpos.mpr hinner)

/-- Nonexpansiveness of radial projection, derived directly from its
variational inequalities at the two projected points. -/
theorem unitBallProjection_dist_le (x y : E) :
    dist (unitBallProjection x) (unitBallProjection y) ≤ dist x y := by
  let p := unitBallProjection x
  let q := unitBallProjection y
  have hx := unitBallProjection_variational x q (unitBallProjection_norm_le y)
  have hy := unitBallProjection_variational y p (unitBallProjection_norm_le x)
  have hx' : 0 ≤ inner ℝ (x - p) (p - q) := by
    have hneg : q - p = -(p - q) := by abel
    change inner ℝ (x - p) (q - p) ≤ 0 at hx
    rw [hneg, inner_neg_right] at hx
    linarith
  change inner ℝ (y - q) (p - q) ≤ 0 at hy
  have hid : inner ℝ (x - y) (p - q) = inner ℝ (p - q) (p - q) +
      inner ℝ (x - p) (p - q) - inner ℝ (y - q) (p - q) := by
    simp only [inner_sub_left]
    ring
  have hsq : ‖p - q‖ ^ 2 ≤ inner ℝ (x - y) (p - q) := by
    rw [hid, real_inner_self_eq_norm_sq]
    linarith
  have hcs := real_inner_le_norm (x - y) (p - q)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖p - q‖ ≤ ‖x - y‖
  by_cases hzero : ‖p - q‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · have hpos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith

theorem unitBallProjection_lipschitz : LipschitzWith 1 (unitBallProjection (E := E)) :=
  LipschitzWith.mk_one unitBallProjection_dist_le

/-- The radial projection with its codomain restricted to the actual disk. -/
def unitDiskProjection (x : E) : Metric.closedBall (0 : E) 1 :=
  ⟨unitBallProjection x, by simpa using unitBallProjection_norm_le x⟩

@[simp] theorem unitDiskProjection_coe (x : Metric.closedBall (0 : E) 1) :
    unitDiskProjection x.val = x := by
  apply Subtype.ext
  exact unitBallProjection_eq_self x.val (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property)

theorem unitDiskProjection_lipschitz : LipschitzWith 1 (unitDiskProjection (E := E)) := by
  apply LipschitzWith.mk_one
  exact unitBallProjection_dist_le

/-- Extend a disk height by radial projection, with no denominator involving
partition weights and no exceptional region left undefined. -/
def extendDiskHeight (h : Metric.closedBall (0 : E) 1 → ℝ) (x : E) : ℝ :=
  h (unitDiskProjection x)

@[simp] theorem extendDiskHeight_coe (h : Metric.closedBall (0 : E) 1 → ℝ)
    (x : Metric.closedBall (0 : E) 1) : extendDiskHeight h x.val = h x := by
  simp [extendDiskHeight]

theorem extendDiskHeight_lipschitz (h : Metric.closedBall (0 : E) 1 → ℝ)
    {K : NNReal} (hh : LipschitzWith K h) : LipschitzWith K (extendDiskHeight h) := by
  change LipschitzWith K (h ∘ unitDiskProjection)
  simpa only [mul_one] using hh.comp unitDiskProjection_lipschitz

theorem extendDiskHeight_eq_of_one_le
    (lower upper : Metric.closedBall (0 : E) 1 → ℝ)
    (hboundary : ∀ x : Metric.closedBall (0 : E) 1,
      ‖x.val‖ = 1 → lower x = upper x) (x : E) (hx : 1 ≤ ‖x‖) :
    extendDiskHeight lower x = extendDiskHeight upper x :=
  hboundary (unitDiskProjection x) (unitBallProjection_norm_of_one_le x hx)

namespace GraphLens

/-- Half-Lipschitz heights on the closed disk suffice to construct a globally
defined graph lens. The extensions agree everywhere outside the unit disk. -/
def ofDisk (lower upper : Metric.closedBall (0 : E) 1 → ℝ)
    (hlower : LipschitzWith (1 / 2) lower) (hupper : LipschitzWith (1 / 2) upper)
    (hboundary : ∀ x : Metric.closedBall (0 : E) 1,
      ‖x.val‖ = 1 → lower x = upper x)
    (hinterior : ∀ x : Metric.closedBall (0 : E) 1,
      ‖x.val‖ < 1 → lower x < upper x) : GraphLens E where
  lower := extendDiskHeight lower
  upper := extendDiskHeight upper
  lower_lipschitz := extendDiskHeight_lipschitz lower hlower
  upper_lipschitz := extendDiskHeight_lipschitz upper hupper
  boundary_eq x hx := extendDiskHeight_eq_of_one_le lower upper hboundary x hx.ge
  interior_lt x hx := by
    have hp : (unitDiskProjection x).val = x := unitBallProjection_eq_self x hx.le
    exact hinterior (unitDiskProjection x) (by rwa [hp])

variable (lower upper : Metric.closedBall (0 : E) 1 → ℝ)
variable (hlower : LipschitzWith (1 / 2) lower) (hupper : LipschitzWith (1 / 2) upper)
variable (hboundary : ∀ x : Metric.closedBall (0 : E) 1,
  ‖x.val‖ = 1 → lower x = upper x)
variable (hinterior : ∀ x : Metric.closedBall (0 : E) 1,
  ‖x.val‖ < 1 → lower x < upper x)

@[simp] theorem ofDisk_lower_coe (x : Metric.closedBall (0 : E) 1) :
    (ofDisk lower upper hlower hupper hboundary hinterior).lower x.val = lower x :=
  extendDiskHeight_coe lower x

@[simp] theorem ofDisk_upper_coe (x : Metric.closedBall (0 : E) 1) :
    (ofDisk lower upper hlower hupper hboundary hinterior).upper x.val = upper x :=
  extendDiskHeight_coe upper x

theorem ofDisk_eq_outside (x : E) (hx : 1 ≤ ‖x‖) :
    (ofDisk lower upper hlower hupper hboundary hinterior).lower x =
      (ofDisk lower upper hlower hupper hboundary hinterior).upper x :=
  extendDiskHeight_eq_of_one_le lower upper hboundary x hx

/-- The lower disk is exactly the graph of the original subtype height. -/
theorem ofDisk_lowerSheet :
    (ofDisk lower upper hlower hupper hboundary hinterior).lowerSheet =
      Set.range (fun x : Metric.closedBall (0 : E) 1 => (x.val, lower x)) := by
  ext p
  constructor
  · intro hp
    let x : Metric.closedBall (0 : E) 1 :=
      ⟨p.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.1⟩
    refine ⟨x, Prod.ext rfl ?_⟩
    exact (ofDisk_lower_coe lower upper hlower hupper hboundary hinterior x).symm.trans hp.2.symm
  · rintro ⟨x, rfl⟩
    refine ⟨?_, (ofDisk_lower_coe lower upper hlower hupper hboundary hinterior x).symm⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

/-- The upper disk is exactly the graph of the original subtype height. -/
theorem ofDisk_upperSheet :
    (ofDisk lower upper hlower hupper hboundary hinterior).upperSheet =
      Set.range (fun x : Metric.closedBall (0 : E) 1 => (x.val, upper x)) := by
  ext p
  constructor
  · intro hp
    let x : Metric.closedBall (0 : E) 1 :=
      ⟨p.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.1⟩
    refine ⟨x, Prod.ext rfl ?_⟩
    exact (ofDisk_upper_coe lower upper hlower hupper hboundary hinterior x).symm.trans hp.2.symm
  · rintro ⟨x, rfl⟩
    refine ⟨?_, (ofDisk_upper_coe lower upper hlower hupper hboundary hinterior x).symm⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.property

/-- Interior membership retains the original two strict height inequalities. -/
theorem ofDisk_mem_interior_coe (x : Metric.closedBall (0 : E) 1) (t : ℝ) :
    (x.val, t) ∈ (ofDisk lower upper hlower hupper hboundary hinterior).interior ↔
      ‖x.val‖ < 1 ∧ lower x < t ∧ t < upper x := by
  change (‖x.val‖ < 1 ∧ _ < t ∧ t < _) ↔ _
  rw [ofDisk_lower_coe, ofDisk_upper_coe]

omit [InnerProductSpace ℝ E] in
/-- Graph disks depend only on the heights inside the closed unit disk. -/
theorem lowerSheet_eq_of_agree_on_disk (g ĝ : GraphLens E)
    (hl : ∀ x : E, ‖x‖ ≤ 1 → g.lower x = ĝ.lower x) : g.lowerSheet = ĝ.lowerSheet := by
  ext p
  change (‖p.1‖ ≤ 1 ∧ p.2 = g.lower p.1) ↔ (‖p.1‖ ≤ 1 ∧ p.2 = ĝ.lower p.1)
  exact and_congr_right fun hp => by rw [hl p.1 hp]

omit [InnerProductSpace ℝ E] in
theorem upperSheet_eq_of_agree_on_disk (g ĝ : GraphLens E)
    (hu : ∀ x : E, ‖x‖ ≤ 1 → g.upper x = ĝ.upper x) : g.upperSheet = ĝ.upperSheet := by
  ext p
  change (‖p.1‖ ≤ 1 ∧ p.2 = g.upper p.1) ↔ (‖p.1‖ ≤ 1 ∧ p.2 = ĝ.upper p.1)
  exact and_congr_right fun hp => by rw [hu p.1 hp]

omit [InnerProductSpace ℝ E] in
theorem interior_eq_of_agree_on_disk (g ĝ : GraphLens E)
    (hl : ∀ x : E, ‖x‖ ≤ 1 → g.lower x = ĝ.lower x)
    (hu : ∀ x : E, ‖x‖ ≤ 1 → g.upper x = ĝ.upper x) : g.interior = ĝ.interior := by
  ext p
  change (‖p.1‖ < 1 ∧ g.lower p.1 < p.2 ∧ p.2 < g.upper p.1) ↔
    (‖p.1‖ < 1 ∧ ĝ.lower p.1 < p.2 ∧ p.2 < ĝ.upper p.1)
  exact and_congr_right fun hp => by rw [hl p.1 hp.le, hu p.1 hp.le]

/-- Changing the heights only outside the disk leaves the literal BCDE
configuration unchanged, at every physical scale and thickness. -/
theorem configuration_eq_of_agree_on_disk (g ĝ : GraphLens E)
    (hl : ∀ x : E, ‖x‖ ≤ 1 → g.lower x = ĝ.lower x)
    (hu : ∀ x : E, ‖x‖ ≤ 1 → g.upper x = ĝ.upper x)
    (f : GraphFrame E F) (center : F) (r a : ℝ) :
    g.configuration f center r a = ĝ.configuration f center r a := by
  have hL : g.physicalLower f center r = ĝ.physicalLower f center r := by
    unfold physicalLower
    rw [lowerSheet_eq_of_agree_on_disk g ĝ hl]
  have hU : g.physicalUpper f center r = ĝ.physicalUpper f center r := by
    unfold physicalUpper
    rw [upperSheet_eq_of_agree_on_disk g ĝ hu]
  have hI : g.physicalInterior f center r = ĝ.physicalInterior f center r := by
    unfold physicalInterior
    rw [interior_eq_of_agree_on_disk g ĝ hl hu]
  unfold configuration
  simp only [hL, hU, hI]

end GraphLens
end ExtendibilityPaper.Geometry.MicroRecipe
