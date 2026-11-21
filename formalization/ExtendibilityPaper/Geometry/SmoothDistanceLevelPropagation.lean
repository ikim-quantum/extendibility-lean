import ExtendibilityPaper.Geometry.SmoothDistanceLevelShift
import ExtendibilityPaper.Geometry.PositiveStepPropagation

/-! # Propagation of actual roundification through an interval of widths

One fixed fine smoothing kernel is used throughout. Each nearby pair of
levels is connected by the proved actual smooth graph isotopy. Finite
subdivision propagates roundification to any larger permitted width.
-/
noncomputable section
open Set Metric MeasureTheory
namespace ExtendibilityPaper.Geometry.SmoothDistanceLevelShift
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) (R : ℝ)
  (hreach : ∀ z∈thickening R S, ∃! p : E, p∈S ∧ dist z p=infDist z S)

include hS hne hreach in
theorem roundifiable_of_le {v w η : ℝ} (hv : 0<v) (hvw : v≤w) (hwR : w≤R/8)
    (hη : 0<η) (hηv : η≤v/32768) {c : E}
    (hround : SmoothRoundIsotopy.Roundifiable {z | smoothDistance S η hη z≤v}
      {z | smoothDistance S η hη z<v} c) :
    SmoothRoundIsotopy.Roundifiable {z | smoothDistance S η hη z≤w}
      {z | smoothDistance S η hη z<w} c := by
  apply PositiveStepPropagation.propagate (δ:=v/32768) hvw (by positivity) hround
  intro a ha b hb hab hba hPa
  exact roundifiable hS hne R hreach hv ha.1 hab (hb.2.trans hwR) hba hη hηv hPa

end ExtendibilityPaper.Geometry.SmoothDistanceLevelShift

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothDistanceLevelShift.roundifiable_of_le
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
