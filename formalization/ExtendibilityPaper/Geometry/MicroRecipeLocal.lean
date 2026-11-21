import ExtendibilityPaper.Geometry.MicroRecipeNormalFrame
import ExtendibilityPaper.Geometry.MicroRecipeExtension
import ExtendibilityPaper.Geometry.MicroRecipeLocalProvenance
import ExtendibilityPaper.Geometry.MicroRecipeStandard
import ExtendibilityPaper.Geometry.MicroRecipePoint

/-!
# Normalizing graph data controlled only on their actual disk

The microscopic sphere uses a closed disk. Its height estimates need only
hold there; no global regularity of a coordinate partition is assumed.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

section Normalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact affine parametrization of a positive-radius closed disk. -/
def scaleDisk (base : E) (r : ℝ) (hr : 0 < r)
    (u : Metric.closedBall (0 : E) 1) : Metric.closedBall base r :=
  ⟨base + r • u.val, by
    change dist (base + r • u.val) base ≤ r
    rw [dist_affine_scale_base base u.val r hr.le]
    have hu : ‖u.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using u.property
    nlinarith⟩

@[simp] theorem scaleDisk_coe (base : E) (r : ℝ) (hr : 0 < r)
    (u : Metric.closedBall (0 : E) 1) :
    (scaleDisk base r hr u : E) = base + r • u.val := rfl

theorem scaleDisk_dist (base : E) (r : ℝ) (hr : 0 < r)
    (u v : Metric.closedBall (0 : E) 1) :
    dist (scaleDisk base r hr u) (scaleDisk base r hr v) = r * dist u v := by
  change dist (base + r • u.val) (base + r • v.val) = r * dist u.val v.val
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]

/-- Height normalization, with the domain restricted to the actual unit disk. -/
def normalizedDiskHeight (base : E) (r : ℝ) (hr : 0 < r) (h : E → ℝ)
    (u : Metric.closedBall (0 : E) 1) : ℝ :=
  r⁻¹ • h (scaleDisk base r hr u)

/-- A Lipschitz estimate on the original closed disk is sufficient. -/
theorem normalizedDiskHeight_lipschitz (base : E) (r : ℝ) (hr : 0 < r)
    (h : E → ℝ) {K : NNReal} (hh : LipschitzOnWith K h (Metric.closedBall base r)) :
    LipschitzWith K (normalizedDiskHeight base r hr h) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (r⁻¹ • h (scaleDisk base r hr u))
    (r⁻¹ • h (scaleDisk base r hr v)) ≤ _
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  calc
    _ ≤ r⁻¹ * (K * dist (scaleDisk base r hr u) (scaleDisk base r hr v)) :=
      mul_le_mul_of_nonneg_left
        (hh.dist_le_mul _ (scaleDisk base r hr u).property _ (scaleDisk base r hr v).property)
        (inv_nonneg.mpr hr.le)
    _ = K * dist u v := by
      rw [scaleDisk_dist]
      field_simp [hr.ne']

theorem normalizedDiskHeight_boundary_eq (base : E) (r : ℝ) (hr : 0 < r)
    (lower upper : E → ℝ)
    (hboundary : ∀ x, dist x base = r → lower x = upper x)
    (u : Metric.closedBall (0 : E) 1) (hu : ‖u.val‖ = 1) :
    normalizedDiskHeight base r hr lower u = normalizedDiskHeight base r hr upper u := by
  unfold normalizedDiskHeight
  rw [hboundary (scaleDisk base r hr u) (by
    rw [scaleDisk_coe, dist_affine_scale_base base u.val r hr.le, hu, mul_one])]

theorem normalizedDiskHeight_interior_lt (base : E) (r : ℝ) (hr : 0 < r)
    (lower upper : E → ℝ)
    (hinterior : ∀ x, dist x base < r → lower x < upper x)
    (u : Metric.closedBall (0 : E) 1) (hu : ‖u.val‖ < 1) :
    normalizedDiskHeight base r hr lower u < normalizedDiskHeight base r hr upper u := by
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hr)
  apply hinterior
  rw [scaleDisk_coe, dist_affine_scale_base base u.val r hr.le]
  nlinarith

end Normalization

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local half-Lipschitz disk data give a complete microscopic lens. The
radial extensions agree outside the disk and preserve all original disk values. -/
def ofLocalDisk (base : E) (r : ℝ) (hr : 0 < r) (lower upper : E → ℝ)
    (hlower : LipschitzOnWith (1 / 2) lower (Metric.closedBall base r))
    (hupper : LipschitzOnWith (1 / 2) upper (Metric.closedBall base r))
    (hboundary : ∀ x, dist x base = r → lower x = upper x)
    (hinterior : ∀ x, dist x base < r → lower x < upper x) : GraphLens E :=
  ofDisk (normalizedDiskHeight base r hr lower) (normalizedDiskHeight base r hr upper)
    (normalizedDiskHeight_lipschitz base r hr lower hlower)
    (normalizedDiskHeight_lipschitz base r hr upper hupper)
    (normalizedDiskHeight_boundary_eq base r hr lower upper hboundary)
    (normalizedDiskHeight_interior_lt base r hr lower upper hinterior)

variable (base : E) (r : ℝ) (hr : 0 < r) (lower upper : E → ℝ)
variable (hlower : LipschitzOnWith (1 / 2) lower (Metric.closedBall base r))
variable (hupper : LipschitzOnWith (1 / 2) upper (Metric.closedBall base r))
variable (hboundary : ∀ x, dist x base = r → lower x = upper x)
variable (hinterior : ∀ x, dist x base < r → lower x < upper x)

local notation "g" => ofLocalDisk base r hr lower upper hlower hupper hboundary hinterior

theorem ofLocalDisk_lower_on_disk (x : E) (hx : ‖x‖ ≤ 1) :
    (g).lower x = rescaledHeight base r lower x := by
  let u : Metric.closedBall (0 : E) 1 := ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx⟩
  change (ofDisk _ _ _ _ _ _).lower u.val = _
  rw [ofDisk_lower_coe]
  rfl

theorem ofLocalDisk_upper_on_disk (x : E) (hx : ‖x‖ ≤ 1) :
    (g).upper x = rescaledHeight base r upper x := by
  let u : Metric.closedBall (0 : E) 1 := ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx⟩
  change (ofDisk _ _ _ _ _ _).upper u.val = _
  rw [ofDisk_upper_coe]
  rfl

/-- Agreement outside the disk is proved by the extension construction, so
local input data need no artificial global off-disk assumption. -/
theorem ofLocalDisk_eq_outside (x : E) (hx : 1 ≤ ‖x‖) : (g).lower x = (g).upper x :=
  ofDisk_eq_outside _ _ _ _ _ _ x hx

/-- At the disk center, the normalized height gap rescales to the original gap exactly. -/
theorem ofLocalDisk_center_gap :
    r * ((g).upper 0 - (g).lower 0) = upper base - lower base := by
  rw [ofLocalDisk_lower_on_disk base r hr lower upper hlower hupper hboundary hinterior 0
      (by simp),
    ofLocalDisk_upper_on_disk base r hr lower upper hlower hupper hboundary hinterior 0
      (by simp)]
  simp only [rescaledHeight, smul_zero, add_zero, smul_eq_mul]
  field_simp [hr.ne']

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The global extension leaves the original physical lower disk unchanged. -/
theorem ofLocalDisk_physicalLower (f : GraphFrame E F) (ambientOrigin : F) :
    (g).physicalLower f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphSheet (Metric.closedBall base r) lower :=
  (g).physicalLower_eq_raw_of_on_disk base r hr lower
    (ofLocalDisk_lower_on_disk base r hr lower upper hlower hupper hboundary hinterior)
    f ambientOrigin

theorem ofLocalDisk_physicalUpper (f : GraphFrame E F) (ambientOrigin : F) :
    (g).physicalUpper f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphSheet (Metric.closedBall base r) upper :=
  (g).physicalUpper_eq_raw_of_on_disk base r hr upper
    (ofLocalDisk_upper_on_disk base r hr lower upper hlower hupper hboundary hinterior)
    f ambientOrigin

/-- The physical lens is the region strictly between the original local graphs. -/
theorem ofLocalDisk_physicalInterior (f : GraphFrame E F) (ambientOrigin : F) :
    (g).physicalInterior f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) '' rawInterior base r lower upper :=
  (g).physicalInterior_eq_raw_of_on_disk base r hr lower upper
    (ofLocalDisk_lower_on_disk base r hr lower upper hlower hupper hboundary hinterior)
    (ofLocalDisk_upper_on_disk base r hr lower upper hlower hupper hboundary hinterior)
    f ambientOrigin

/-- A gate constructed from locally controlled raw graphs has exact sphere-
recipe provenance, including its actual physical neighborhoods. -/
theorem ofLocalDisk_configuration_toGate (f : GraphFrame E F) (ambientOrigin : F)
    {a : ℝ} (ha : 0 < a) :
    ((g).configuration f (ambientOrigin + f.chart (base, 0)) r a).toGate =
      Gate.replacement
        ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphBand (Metric.closedBall base r) lower upper)
        (Metric.thickening a ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphSheet (Metric.closedBall base r) lower))
        (Metric.thickening a ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphSheet (Metric.closedBall base r) upper)) :=
  (g).configuration_toGate_eq_raw_of_on_disk base r hr lower upper
    (ofLocalDisk_lower_on_disk base r hr lower upper hlower hupper hboundary hinterior)
    (ofLocalDisk_upper_on_disk base r hr lower upper hlower hupper hboundary hinterior)
    f ambientOrigin ha

/-- The constructed local-disk configuration belongs to the fixed-scale
standard graph family. The only dimensional input is an actual equator point. -/
theorem ofLocalDisk_mem_standardGraphConfigurations (f : GraphFrame E F)
    (ambientOrigin : F) {a : ℝ} (ha : 0 < a) (hascale : a ≤ 3 * r)
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    (g).configuration f (ambientOrigin + f.chart (base, 0)) r a ∈
      standardGraphConfigurations E F a (6 * r) := by
  let q : StandardGraphRecipe E F a (6 * r) :=
    { lens := g
      frame := f
      translation := ambientOrigin + f.chart (base, 0)
      equator := x₀
      equator_norm := hx₀
      radius_pos := mul_pos (by norm_num) hr
      thickness_pos := ha
      thickness_le := by linarith }
  refine ⟨q, ?_⟩
  change (g).configuration f (ambientOrigin + f.chart (base, 0)) ((6 * r) / 6) a = _
  congr 1
  ring

/-- In the point-horizontal case the actual raw endpoint gap replaces the
equator estimate, with the same fixed standard graph scale. -/
theorem ofLocalDisk_mem_standardPointGraphConfigurations [Subsingleton E]
    (f : GraphFrame E F) (ambientOrigin : F) {a : ℝ}
    (ha : 0 < a) (hascale : a ≤ 3 * r)
    (hgap : upper base - lower base + a ≤ 6 * r) :
    (g).configuration f (ambientOrigin + f.chart (base, 0)) r a ∈
      standardPointGraphConfigurations E F a (6 * r) := by
  let q : StandardPointGraphRecipe E F a (6 * r) :=
    { lens := g
      frame := f
      translation := ambientOrigin + f.chart (base, 0)
      radius_pos := mul_pos (by norm_num) hr
      thickness_pos := ha
      thickness_le := by linarith
      gap_enclosed := by
        rw [show 6 * r / 6 = r by ring,
          ofLocalDisk_center_gap base r hr lower upper hlower hupper hboundary hinterior]
        exact hgap }
  refine ⟨q, ?_⟩
  change (g).configuration f (ambientOrigin + f.chart (base, 0)) ((6 * r) / 6) a = _
  congr 1
  ring

end Extension

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
