import ExtendibilityPaper.Geometry.NearestPointDerivative
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Distance levels and boundaries of metric tubes

In a real normed space the frontier of a positive-radius thickening is the
distance level, even without reach. For compact sets with unique nearest
points, the level below reach has nonzero derivative. Ordinary distance is
differentiable there with derivative of norm one. No higher smoothness or
curvature bound is asserted.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.NearestPoint

section Frontier
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The frontier identity includes the empty-set case without introducing a
spurious level at positive distance. It needs neither compactness nor reach. -/
theorem frontier_thickening_eq_infDist_level (S : Set E) {w : ℝ} (hw : 0 < w) :
    frontier (thickening w S) = {x : E | infDist x S = w} := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [hw.ne]
  rw [isOpen_thickening.frontier_eq,closure_thickening hw]
  ext x
  rw [mem_sdiff,mem_cthickening_iff,mem_thickening_iff_infDist_lt hne]
  have he : infEDist x S ≤ ENNReal.ofReal w ↔ infDist x S ≤ w :=
    ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) hw.le
  rw [he]
  simp only [not_lt,mem_ofPred_eq,le_antisymm_iff]

end Frontier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

/-- A positive-distance level below reach consists of regular points of the
actual ambient squared-distance function. -/
theorem fderiv_infDist_sq_ne_zero_on_level (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x : E} (hx : infDist x S = w) :
    fderiv ℝ (fun z : E => infDist z S ^ 2) x ≠ 0 := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · simp only [he,infDist_empty] at hx
      linarith
    · exact hne
  exact fderiv_infDist_sq_ne_zero hS R hreach
    ((mem_thickening_iff_infDist_lt hne).mpr (hx.trans_lt hwR)) (hw.trans_eq hx.symm)

/-- In particular, every point on the tube frontier below reach is regular. -/
theorem fderiv_infDist_sq_ne_zero_on_frontier (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {w : ℝ} (hw : 0 < w) (hwR : w < R) {x : E}
    (hx : x ∈ frontier (thickening w S)) :
    fderiv ℝ (fun z : E => infDist z S ^ 2) x ≠ 0 := by
  apply fderiv_infDist_sq_ne_zero_on_level hS R hreach hw hwR
  simpa only [frontier_thickening_eq_infDist_level S hw,mem_ofPred_eq] using hx

/-- Ordinary distance has the normalized displacement as derivative away
from the compact set and inside its reach neighborhood. -/
theorem hasFDerivAt_infDist (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {x : E} (hx : x ∈ thickening R S) (hd : 0 < infDist x S) :
    HasFDerivAt (fun z : E => infDist z S)
      ((infDist x S)⁻¹ • innerSL ℝ (x-(map hS R ⟨x,hx⟩).val)) x := by
  have hh := (hasFDerivAt_infDist_sq hS R hreach hx).sqrt (pow_ne_zero 2 hd.ne')
  have hs (z : E) : Real.sqrt (infDist z S ^ 2) = infDist z S :=
    Real.sqrt_sq infDist_nonneg
  have hc : (1 / (2 * infDist x S)) * 2 = (infDist x S)⁻¹ := by
    field_simp
  simpa only [hs,smul_smul,hc] using hh

/-- The gradient of ordinary distance has unit norm on the positive-distance
part of the reach neighborhood. -/
theorem norm_fderiv_infDist (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ x ∈ thickening R S,
      ∃! y : E, y ∈ S ∧ dist x y = infDist x S)
    {x : E} (hx : x ∈ thickening R S) (hd : 0 < infDist x S) :
    ‖fderiv ℝ (fun z : E => infDist z S) x‖ = 1 := by
  rw [(hasFDerivAt_infDist hS R hreach hx hd).fderiv,norm_smul,innerSL_apply_norm,
    Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  have he : ‖x-(map hS R ⟨x,hx⟩).val‖ = infDist x S :=
    (dist_eq_norm _ _).symm.trans (map_dist hS R ⟨x,hx⟩)
  rw [he,inv_mul_cancel₀ hd.ne']

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.frontier_thickening_eq_infDist_level,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_sq_ne_zero_on_level,
      ``ExtendibilityPaper.Geometry.NearestPoint.fderiv_infDist_sq_ne_zero_on_frontier,
      ``ExtendibilityPaper.Geometry.NearestPoint.hasFDerivAt_infDist,
      ``ExtendibilityPaper.Geometry.NearestPoint.norm_fderiv_infDist] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
