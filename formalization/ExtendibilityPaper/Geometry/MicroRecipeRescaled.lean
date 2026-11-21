import ExtendibilityPaper.Geometry.MicroRecipeNormalFrame
import ExtendibilityPaper.Geometry.MicroRecipeGate

/-!
# Physical provenance of normalized graph recipes

Normalizing a graph disk changes its coordinates, not its physical sheets or
the region between them. The explicit affine coordinate equivalence below
identifies the normalized recipe with the original disk and graph heights.
-/

noncomputable section
open Set

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Undo unit-disk normalization, scaling both horizontal and vertical coordinates. -/
def diskCoordinates (base : E) (r : ℝ) (hr : r ≠ 0) : (E × ℝ) ≃ₜ (E × ℝ) where
  toFun p := (base + r • p.1, r * p.2)
  invFun p := (r⁻¹ • (p.1 - base), r⁻¹ * p.2)
  left_inv p := by ext <;> simp [hr]
  right_inv p := by ext <;> simp [hr]
  continuous_toFun := (continuous_const.add (continuous_fst.const_smul r)).prodMk
    (continuous_const.mul continuous_snd)
  continuous_invFun := ((continuous_fst.sub continuous_const).const_smul r⁻¹).prodMk
    (continuous_const.mul continuous_snd)

@[simp] theorem diskCoordinates_apply (base : E) (r : ℝ) (hr : r ≠ 0) (p : E × ℝ) :
    diskCoordinates base r hr p = (base + r • p.1, r * p.2) := rfl

theorem physicalMap_diskCoordinates (f : GraphFrame E F) (ambientOrigin : F)
    (base : E) (r : ℝ) (hr : r ≠ 0) (p : E × ℝ) :
    physicalMap f (ambientOrigin + f.chart (base, 0)) r p =
      ambientOrigin + f.chart (diskCoordinates base r hr p) := by
  have hc : diskCoordinates base r hr p = (base, 0) + r • p := by
    ext <;> simp
  rw [hc, map_add, map_smul]
  simp only [physicalMap, add_assoc]

theorem diskCoordinates_mem_graphSheet_iff (base : E) (r : ℝ) (hr : 0 < r)
    (h : E → ℝ) (p : E × ℝ) :
    diskCoordinates base r hr.ne' p ∈ TameGrowth.graphSheet (Metric.closedBall base r) h ↔
      p ∈ graphSheetClosedBall (rescaledHeight base r h) := by
  change (dist (base + r • p.1) base ≤ r ∧ r * p.2 = h (base + r • p.1)) ↔
    ‖p.1‖ ≤ 1 ∧ p.2 = r⁻¹ * h (base + r • p.1)
  rw [dist_affine_scale_base base p.1 r hr.le]
  have hnorm : r * ‖p.1‖ ≤ r ↔ ‖p.1‖ ≤ 1 := by
    simpa only [mul_one] using
      (mul_le_mul_iff_right₀ hr : r * ‖p.1‖ ≤ r * 1 ↔ ‖p.1‖ ≤ 1)
  rw [hnorm]
  apply and_congr_right
  intro _
  constructor
  · intro he
    have hh := congrArg (fun t : ℝ => r⁻¹ * t) he
    simpa [← mul_assoc, hr.ne'] using hh
  · intro he
    rw [he, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem diskCoordinates_image_graphSheet (base : E) (r : ℝ) (hr : 0 < r)
    (h : E → ℝ) :
    diskCoordinates base r hr.ne' '' graphSheetClosedBall (rescaledHeight base r h) =
      TameGrowth.graphSheet (Metric.closedBall base r) h := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (diskCoordinates_mem_graphSheet_iff base r hr h q).mpr hq
  · intro hp
    refine ⟨(diskCoordinates base r hr.ne').symm p, ?_,
      (diskCoordinates base r hr.ne').apply_symm_apply p⟩
    exact (diskCoordinates_mem_graphSheet_iff base r hr h _).mp (by simpa using hp)

/-- The raw strict lens over the original disk. -/
def rawInterior (base : E) (r : ℝ) (lower upper : E → ℝ) : Set (E × ℝ) :=
  {p | dist p.1 base < r ∧ lower p.1 < p.2 ∧ p.2 < upper p.1}

theorem diskCoordinates_mem_rawInterior_iff (base : E) (r : ℝ) (hr : 0 < r)
    (lower upper : E → ℝ) (p : E × ℝ) :
    diskCoordinates base r hr.ne' p ∈ rawInterior base r lower upper ↔
      ‖p.1‖ < 1 ∧ rescaledHeight base r lower p.1 < p.2 ∧
        p.2 < rescaledHeight base r upper p.1 := by
  change (dist (base + r • p.1) base < r ∧ lower (base + r • p.1) < r * p.2 ∧
      r * p.2 < upper (base + r • p.1)) ↔ _
  rw [dist_affine_scale_base base p.1 r hr.le]
  have hnorm : r * ‖p.1‖ < r ↔ ‖p.1‖ < 1 := by
    simpa only [mul_one] using
      (mul_lt_mul_iff_right₀ hr : r * ‖p.1‖ < r * 1 ↔ ‖p.1‖ < 1)
  simp only [hnorm, rescaledHeight, smul_eq_mul, ← div_eq_inv_mul,
    div_lt_iff₀ hr, lt_div_iff₀ hr, mul_comm r p.2]

theorem diskCoordinates_mem_graphBand_iff (base : E) (r : ℝ) (hr : 0 < r)
    (lower upper : E → ℝ) (p : E × ℝ) :
    diskCoordinates base r hr.ne' p ∈
        TameGrowth.graphBand (Metric.closedBall base r) lower upper ↔
      p ∈ TameGrowth.graphBand (Metric.closedBall 0 1)
        (rescaledHeight base r lower) (rescaledHeight base r upper) := by
  change (dist (base + r • p.1) base ≤ r ∧ lower (base + r • p.1) < r * p.2 ∧
      r * p.2 ≤ upper (base + r • p.1)) ↔
    dist p.1 0 ≤ 1 ∧ rescaledHeight base r lower p.1 < p.2 ∧
      p.2 ≤ rescaledHeight base r upper p.1
  rw [dist_affine_scale_base base p.1 r hr.le, dist_zero_right]
  have hnorm : r * ‖p.1‖ ≤ r ↔ ‖p.1‖ ≤ 1 := by
    simpa only [mul_one] using
      (mul_le_mul_iff_right₀ hr : r * ‖p.1‖ ≤ r * 1 ↔ ‖p.1‖ ≤ 1)
  simp only [hnorm, rescaledHeight, smul_eq_mul, ← div_eq_inv_mul,
    div_lt_iff₀ hr, le_div_iff₀ hr, mul_comm r p.2]

theorem diskCoordinates_image_rawInterior (base : E) (r : ℝ) (hr : 0 < r)
    (lower upper : E → ℝ) :
    diskCoordinates base r hr.ne' ''
        {p | ‖p.1‖ < 1 ∧ rescaledHeight base r lower p.1 < p.2 ∧
          p.2 < rescaledHeight base r upper p.1} = rawInterior base r lower upper := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (diskCoordinates_mem_rawInterior_iff base r hr lower upper q).mpr hq
  · intro hp
    refine ⟨(diskCoordinates base r hr.ne').symm p, ?_,
      (diskCoordinates base r hr.ne').apply_symm_apply p⟩
    exact (diskCoordinates_mem_rawInterior_iff base r hr lower upper _).mp (by simpa using hp)

theorem diskCoordinates_image_graphBand (base : E) (r : ℝ) (hr : 0 < r)
    (lower upper : E → ℝ) :
    diskCoordinates base r hr.ne' '' TameGrowth.graphBand (Metric.closedBall 0 1)
        (rescaledHeight base r lower) (rescaledHeight base r upper) =
      TameGrowth.graphBand (Metric.closedBall base r) lower upper := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (diskCoordinates_mem_graphBand_iff base r hr lower upper q).mpr hq
  · intro hp
    refine ⟨(diskCoordinates base r hr.ne').symm p, ?_,
      (diskCoordinates base r hr.ne').apply_symm_apply p⟩
    exact (diskCoordinates_mem_graphBand_iff base r hr lower upper _).mp (by simpa using hp)

theorem physicalMap_image_diskCoordinates (f : GraphFrame E F) (ambientOrigin : F)
    (base : E) (r : ℝ) (hr : r ≠ 0) (S : Set (E × ℝ)) :
    physicalMap f (ambientOrigin + f.chart (base, 0)) r '' S =
      (fun p => ambientOrigin + f.chart p) '' (diskCoordinates base r hr '' S) := by
  have hfun : physicalMap f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) ∘ diskCoordinates base r hr :=
    funext (physicalMap_diskCoordinates f ambientOrigin base r hr)
  rw [hfun, Set.image_comp]

section Lens

variable (base : E) (r : ℝ) (hr : 0 < r) (lower upper : E → ℝ)
variable (hlower : LipschitzWith (1 / 2) lower) (hupper : LipschitzWith (1 / 2) upper)
variable (hboundary : ∀ x : E, dist x base = r → lower x = upper x)
variable (hinterior : ∀ x : E, dist x base < r → lower x < upper x)

local notation "g" => rescaledLens base r hr lower upper hlower hupper hboundary hinterior

/-- Normalization preserves the original physical lower graph disk exactly. -/
theorem rescaledLens_physicalLower (f : GraphFrame E F) (ambientOrigin : F) :
    (g).physicalLower f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphSheet (Metric.closedBall base r) lower := by
  change physicalMap f (ambientOrigin + f.chart (base, 0)) r ''
    graphSheetClosedBall (rescaledHeight base r lower) = _
  rw [physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne',
    diskCoordinates_image_graphSheet base r hr lower]

/-- Normalization preserves the original physical upper graph disk exactly. -/
theorem rescaledLens_physicalUpper (f : GraphFrame E F) (ambientOrigin : F) :
    (g).physicalUpper f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphSheet (Metric.closedBall base r) upper := by
  change physicalMap f (ambientOrigin + f.chart (base, 0)) r ''
    graphSheetClosedBall (rescaledHeight base r upper) = _
  rw [physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne',
    diskCoordinates_image_graphSheet base r hr upper]

/-- The normalized physical interior is exactly the strict original graph lens. -/
theorem rescaledLens_physicalInterior (f : GraphFrame E F) (ambientOrigin : F) :
    (g).physicalInterior f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) '' rawInterior base r lower upper := by
  change physicalMap f (ambientOrigin + f.chart (base, 0)) r ''
    {p | ‖p.1‖ < 1 ∧ rescaledHeight base r lower p.1 < p.2 ∧
      p.2 < rescaledHeight base r upper p.1} = _
  rw [physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne',
    diskCoordinates_image_rawInterior base r hr lower upper]

theorem rescaledLens_physicalGraphBand (f : GraphFrame E F) (ambientOrigin : F) :
    physicalMap f (ambientOrigin + f.chart (base, 0)) r ''
        TameGrowth.graphBand (Metric.closedBall 0 1) (g).lower (g).upper =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphBand (Metric.closedBall base r) lower upper := by
  rw [physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne']
  exact congrArg (Set.image (fun p => ambientOrigin + f.chart p))
    (diskCoordinates_image_graphBand base r hr lower upper)

/-- The off-patch agreement is transported from the original disk, so that
normalization introduces no extra growth outside the gate patch. -/
theorem rescaledLens_eq_off_closedBall
    (houtside : ∀ x, x ∉ Metric.closedBall base r → lower x = upper x)
    (u : E) (hu : u ∉ Metric.closedBall (0 : E) 1) : (g).lower u = (g).upper u := by
  have hn : 1 < ‖u‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hu
  have hout : base + r • u ∉ Metric.closedBall base r := by
    rw [Metric.mem_closedBall, dist_affine_scale_base base u r hr.le, not_le]
    nlinarith
  change r⁻¹ • lower (base + r • u) = r⁻¹ • upper (base + r • u)
  rw [houtside _ hout]

/-- The resulting BCDE gate is precisely the replacement across the original
physical graph band, with the original lower and upper neighborhoods. -/
theorem rescaledLens_configuration_toGate (f : GraphFrame E F) (ambientOrigin : F)
    {a : ℝ} (ha : 0 < a) :
    ((g).configuration f (ambientOrigin + f.chart (base, 0)) r a).toGate =
      Gate.replacement
        ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphBand (Metric.closedBall base r) lower upper)
        (Metric.thickening a ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphSheet (Metric.closedBall base r) lower))
        (Metric.thickening a ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphSheet (Metric.closedBall base r) upper)) := by
  rw [(g).configuration_toGate_eq_graphBand f (ambientOrigin + f.chart (base, 0)) r ha,
    rescaledLens_physicalGraphBand, rescaledLens_physicalLower, rescaledLens_physicalUpper]

end Lens

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
