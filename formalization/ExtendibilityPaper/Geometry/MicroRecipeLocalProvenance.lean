import ExtendibilityPaper.Geometry.MicroRecipeRescaled

/-!
# Physical provenance from height agreement only on the disk

A globally extended graph lens gives exactly the original local physical
recipe whenever its heights agree with the normalized raw heights on the
closed unit disk. No regularity of the raw heights outside that disk is
assumed or used.
-/

noncomputable section
open Set

namespace ExtendibilityPaper.Geometry.MicroRecipe.GraphLens

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (g : GraphLens E) (base : E) (r : ℝ) (hr : 0 < r)
variable (lower upper : E → ℝ)
variable (hlower : ∀ x, ‖x‖ ≤ 1 → g.lower x = rescaledHeight base r lower x)
variable (hupper : ∀ x, ‖x‖ ≤ 1 → g.upper x = rescaledHeight base r upper x)

include hlower in
/-- A lower sheet only depends on the height values on its closed base disk. -/
theorem lowerSheet_eq_rescaled_of_on_disk :
    g.lowerSheet = graphSheetClosedBall (rescaledHeight base r lower) := by
  ext p
  change (‖p.1‖ ≤ 1 ∧ p.2 = g.lower p.1) ↔
    (‖p.1‖ ≤ 1 ∧ p.2 = rescaledHeight base r lower p.1)
  exact and_congr_right (fun hx => by rw [hlower p.1 hx])

include hupper in
/-- An upper sheet only depends on the height values on its closed base disk. -/
theorem upperSheet_eq_rescaled_of_on_disk :
    g.upperSheet = graphSheetClosedBall (rescaledHeight base r upper) := by
  ext p
  change (‖p.1‖ ≤ 1 ∧ p.2 = g.upper p.1) ↔
    (‖p.1‖ ≤ 1 ∧ p.2 = rescaledHeight base r upper p.1)
  exact and_congr_right (fun hx => by rw [hupper p.1 hx])

include hlower hupper in
theorem interior_eq_rescaled_of_on_disk :
    g.interior = {p | ‖p.1‖ < 1 ∧ rescaledHeight base r lower p.1 < p.2 ∧
      p.2 < rescaledHeight base r upper p.1} := by
  ext p
  change (‖p.1‖ < 1 ∧ g.lower p.1 < p.2 ∧ p.2 < g.upper p.1) ↔ _
  exact and_congr_right (fun hx => by rw [hlower p.1 hx.le, hupper p.1 hx.le])

include hlower hupper in
theorem graphBand_eq_rescaled_of_on_disk :
    TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper =
      TameGrowth.graphBand (Metric.closedBall 0 1)
        (rescaledHeight base r lower) (rescaledHeight base r upper) := by
  ext p
  change (p.1 ∈ Metric.closedBall 0 1 ∧ g.lower p.1 < p.2 ∧ p.2 ≤ g.upper p.1) ↔ _
  apply and_congr_right
  intro hx
  have hn : ‖p.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [hlower p.1 hn, hupper p.1 hn]

include hr hlower in
/-- Local height agreement identifies the entire lower sheet in physical coordinates. -/
theorem physicalLower_eq_raw_of_on_disk (f : GraphFrame E F) (ambientOrigin : F) :
    g.physicalLower f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphSheet (Metric.closedBall base r) lower := by
  change physicalMap f (ambientOrigin + f.chart (base, 0)) r '' g.lowerSheet = _
  rw [g.lowerSheet_eq_rescaled_of_on_disk base r lower hlower,
    physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne',
    diskCoordinates_image_graphSheet base r hr lower]

include hr hupper in
/-- Local height agreement identifies the entire upper sheet in physical coordinates. -/
theorem physicalUpper_eq_raw_of_on_disk (f : GraphFrame E F) (ambientOrigin : F) :
    g.physicalUpper f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphSheet (Metric.closedBall base r) upper := by
  change physicalMap f (ambientOrigin + f.chart (base, 0)) r '' g.upperSheet = _
  rw [g.upperSheet_eq_rescaled_of_on_disk base r upper hupper,
    physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne',
    diskCoordinates_image_graphSheet base r hr upper]

include hr hlower hupper in
/-- The physical interior depends only on the normalized height data on the disk. -/
theorem physicalInterior_eq_raw_of_on_disk (f : GraphFrame E F) (ambientOrigin : F) :
    g.physicalInterior f (ambientOrigin + f.chart (base, 0)) r =
      (fun p => ambientOrigin + f.chart p) '' rawInterior base r lower upper := by
  change physicalMap f (ambientOrigin + f.chart (base, 0)) r '' g.interior = _
  rw [g.interior_eq_rescaled_of_on_disk base r lower upper hlower hupper,
    physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne',
    diskCoordinates_image_rawInterior base r hr lower upper]

include hr hlower hupper in
theorem physicalGraphBand_eq_raw_of_on_disk (f : GraphFrame E F) (ambientOrigin : F) :
    physicalMap f (ambientOrigin + f.chart (base, 0)) r ''
        TameGrowth.graphBand (Metric.closedBall 0 1) g.lower g.upper =
      (fun p => ambientOrigin + f.chart p) ''
        TameGrowth.graphBand (Metric.closedBall base r) lower upper := by
  rw [g.graphBand_eq_rescaled_of_on_disk base r lower upper hlower hupper,
    physicalMap_image_diskCoordinates f ambientOrigin base r hr.ne',
    diskCoordinates_image_graphBand base r hr lower upper]

include hr hlower hupper in
/-- Global height extensions agreeing on the disk produce exactly the original
local graph-band gate, including its physical metric neighborhoods. -/
theorem configuration_toGate_eq_raw_of_on_disk (f : GraphFrame E F) (ambientOrigin : F)
    {a : ℝ} (ha : 0 < a) :
    (g.configuration f (ambientOrigin + f.chart (base, 0)) r a).toGate =
      Gate.replacement
        ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphBand (Metric.closedBall base r) lower upper)
        (Metric.thickening a ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphSheet (Metric.closedBall base r) lower))
        (Metric.thickening a ((fun p => ambientOrigin + f.chart p) ''
          TameGrowth.graphSheet (Metric.closedBall base r) upper)) := by
  rw [g.configuration_toGate_eq_graphBand f (ambientOrigin + f.chart (base, 0)) r ha,
    g.physicalGraphBand_eq_raw_of_on_disk base r hr lower upper hlower hupper,
    g.physicalLower_eq_raw_of_on_disk base r hr lower hlower,
    g.physicalUpper_eq_raw_of_on_disk base r hr upper hupper]

end ExtendibilityPaper.Geometry.MicroRecipe.GraphLens
