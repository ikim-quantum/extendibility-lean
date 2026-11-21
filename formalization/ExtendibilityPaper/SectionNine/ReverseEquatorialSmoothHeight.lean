import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothProjection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth nearest-projection correction of a height function

The piecewise linear cutoff of the continuous correction is replaced by a
smooth plateau in the squared distance. Near the compact set the corrected
height still reads the original height at the nearest point, and past the
chosen width it is the original height. When the nearest projection is
smooth on the tube of the reach radius, the corrected height is smooth
everywhere. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Topology Function
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.ReverseEquatorialCut

/-- A smooth plateau, equal to one up to one quarter and to zero from one on. -/
def plateau (t : ℝ) : ℝ := Real.smoothTransition ((4 - 4*t)/3)

theorem plateau_nonneg (t : ℝ) : 0 ≤ plateau t := Real.smoothTransition.nonneg _

theorem plateau_le_one (t : ℝ) : plateau t ≤ 1 := Real.smoothTransition.le_one _

theorem plateau_eq_one {t : ℝ} (ht : t ≤ 1/4) : plateau t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem plateau_eq_zero {t : ℝ} (ht : 1 ≤ t) : plateau t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const 3)

/-- A left inverse near a point forces an injective differential. -/
theorem injective_fderiv_of_leftInverse {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : F → F'} {h : F' → F} {x : F}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (g x))
    (hleft : ∀ᶠ y in 𝓝 x, h (g y) = y) : Injective (fderiv ℝ g x) := by
  have hcomp : HasFDerivAt (fun y => h (g y)) ((fderiv ℝ h (g x)).comp (fderiv ℝ g x)) x :=
    hh.hasFDerivAt.comp x hg.hasFDerivAt
  have hid : HasFDerivAt (fun y => h (g y)) (ContinuousLinearMap.id ℝ F) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hleft
  have he := hcomp.unique hid
  intro u v huv
  have hu := congrArg (fun L : F →L[ℝ] F => L u) he
  have hv := congrArg (fun L : F →L[ℝ] F => L v) he
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
  rw [← hu, ← hv, huv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

/-- The height read at the nearest point within half the width, and the
original height beyond the full width, with a smooth transition. -/
def smoothHeight (hS : IsCompact S) (R w : ℝ) (μ : E → ℝ) (z : E) : ℝ :=
  μ z + plateau (infDist z S ^ 2 / w ^ 2) * (μ (NearestPoint.extension hS R z) - μ z)

theorem smoothHeight_of_near (hS : IsCompact S) (R : ℝ) {w : ℝ} (hw : 0 < w) (μ : E → ℝ)
    {z : E} (hz : infDist z S ≤ w/2) :
    smoothHeight hS R w μ z = μ (NearestPoint.extension hS R z) := by
  unfold smoothHeight
  have h0 : (0:ℝ) ≤ infDist z S := infDist_nonneg
  rw [plateau_eq_one ((div_le_iff₀ (by positivity)).mpr (by nlinarith))]
  ring

theorem smoothHeight_of_far (hS : IsCompact S) (R : ℝ) {w : ℝ} (hw : 0 < w) (μ : E → ℝ)
    {z : E} (hz : w ≤ infDist z S) : smoothHeight hS R w μ z = μ z := by
  unfold smoothHeight
  rw [plateau_eq_zero ((le_div_iff₀ (by positivity)).mpr (by nlinarith))]
  ring

theorem smoothHeight_of_mem (hS : IsCompact S) {R : ℝ} (hR : 0 < R) (w : ℝ) (μ : E → ℝ)
    {z : E} (hz : z ∈ S) : smoothHeight hS R w μ z = μ z := by
  unfold smoothHeight
  rw [extension_of_mem_set hS hR hz]
  ring

theorem abs_smoothHeight_sub_le (hS : IsCompact S) (R : ℝ) {w : ℝ} (hw : 0 < w)
    {μ : E → ℝ} {K : NNReal} (hμ : LipschitzWith K μ) (z : E) :
    |smoothHeight hS R w μ z - μ z| ≤ K * w := by
  have hK : (0:ℝ) ≤ K := K.coe_nonneg
  by_cases hz : w ≤ infDist z S
  · rw [smoothHeight_of_far hS R hw μ hz, sub_self, abs_zero]
    exact mul_nonneg hK hw.le
  · have hlt : infDist z S < w := not_le.mp hz
    have hd := hμ.dist_le_mul (NearestPoint.extension hS R z) z
    rw [Real.dist_eq, dist_comm] at hd
    have hd' := hd.trans (mul_le_mul_of_nonneg_left
      ((dist_extension_le hS R z).trans hlt.le) hK)
    have he : smoothHeight hS R w μ z - μ z =
        plateau (infDist z S ^ 2 / w ^ 2) * (μ (NearestPoint.extension hS R z) - μ z) := by
      unfold smoothHeight
      ring
    rw [he, abs_mul, abs_of_nonneg (plateau_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (plateau_le_one _)).trans hd'

/-- The smooth correction is smooth wherever the nearest projection is
smooth on the whole tube of a radius above the width. -/
theorem contDiff_smoothHeight (hS : IsCompact S) {R w : ℝ} (hw : 0 < w) (hwR : w < R)
    (hπ : ContDiffOn ℝ ∞ (NearestPoint.extension hS R) (thickening R S))
    {μ : E → ℝ} (hμ : ContDiff ℝ ∞ μ) : ContDiff ℝ ∞ (smoothHeight hS R w μ) := by
  rcases S.eq_empty_or_nonempty with hempty | hne
  · have he : smoothHeight hS R w μ = μ := by
      funext z
      have hz : z ∉ thickening R S := by
        intro h
        obtain ⟨y, hy, _⟩ := mem_thickening_iff.mp h
        rw [hempty] at hy
        exact hy
      have hx : NearestPoint.extension hS R z = z := by
        simp [NearestPoint.extension, hz]
      unfold smoothHeight
      rw [hx]
      ring
    rw [he]
    exact hμ
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : infDist z S < R
    · have hopen : IsOpen (thickening R S) := isOpen_thickening
      have hmem : z ∈ thickening R S := (mem_thickening_iff_infDist_lt hne).mpr hz
      have hsq : ContDiffOn ℝ ∞ (fun x => ‖x - NearestPoint.extension hS R x‖ ^ 2)
          (thickening R S) := (contDiff_norm_sq ℝ).comp_contDiffOn (contDiffOn_id.sub hπ)
      have hc : ContDiffOn ℝ ∞ (fun x => μ x +
          plateau (‖x - NearestPoint.extension hS R x‖ ^ 2 / w ^ 2) *
            (μ (NearestPoint.extension hS R x) - μ x)) (thickening R S) :=
        hμ.contDiffOn.add ((contDiff_plateau.comp_contDiffOn (hsq.div_const _)).mul
          ((hμ.comp_contDiffOn hπ).sub hμ.contDiffOn))
      have hc' : ContDiffOn ℝ ∞ (smoothHeight hS R w μ) (thickening R S) := by
        apply hc.congr
        intro x hx
        unfold smoothHeight
        rw [← dist_extension hS hx, dist_eq_norm]
      exact hc'.contDiffAt (hopen.mem_nhds hmem)
    · have hopen : IsOpen {x : E | w < infDist x S} :=
        isOpen_lt continuous_const (continuous_infDist_pt S)
      have hmem : z ∈ {x : E | w < infDist x S} := hwR.trans_le (not_lt.mp hz)
      have heq : smoothHeight hS R w μ =ᶠ[𝓝 z] μ := by
        filter_upwards [hopen.mem_nhds hmem] with x hx
        exact smoothHeight_of_far hS R hw μ (le_of_lt hx)
      exact hμ.contDiffAt.congr_of_eventuallyEq heq

end ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiff_plateau,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.injective_fderiv_of_leftInverse,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.smoothHeight_of_near,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.smoothHeight_of_far,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.abs_smoothHeight_sub_le,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiff_smoothHeight] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
