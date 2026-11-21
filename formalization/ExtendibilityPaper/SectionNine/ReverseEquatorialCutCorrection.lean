import ExtendibilityPaper.Geometry.NearestPointReach
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! # Nearest-projection correction of a height function

Near a compact set with reach the corrected height reads the original
height at the nearest point, so it is constant along normal segments. Past
the chosen width it is the original height. The correction is continuous,
moves the height by at most the Lipschitz constant times the width, and
agrees with the original height on the set itself. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Topology
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.Geometry

/-- A piecewise linear cutoff, equal to one up to one half and to zero
from one on. -/
def cutoff (t : ℝ) : ℝ := max 0 (min 1 (2 - 2*t))

theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := le_max_left _ _

theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one {t : ℝ} (ht : t ≤ 1/2) : cutoff t = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutoff_eq_zero {t : ℝ} (ht : 1 ≤ t) : cutoff t = 0 := by
  unfold cutoff
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}

/-- The height read at the nearest point within half the width, and the
original height beyond the full width. -/
def correctedHeight (hS : IsCompact S) (R w : ℝ) (μ : E → ℝ) (z : E) : ℝ :=
  μ z + cutoff (infDist z S / w) * (μ (NearestPoint.extension hS R z) - μ z)

theorem correctedHeight_of_near (hS : IsCompact S) (R : ℝ) {w : ℝ} (hw : 0 < w) (μ : E → ℝ)
    {z : E} (hz : infDist z S ≤ w/2) :
    correctedHeight hS R w μ z = μ (NearestPoint.extension hS R z) := by
  unfold correctedHeight
  rw [cutoff_eq_one ((div_le_iff₀ hw).mpr (by linarith))]
  ring

theorem correctedHeight_of_far (hS : IsCompact S) (R : ℝ) {w : ℝ} (hw : 0 < w) (μ : E → ℝ)
    {z : E} (hz : w ≤ infDist z S) : correctedHeight hS R w μ z = μ z := by
  unfold correctedHeight
  rw [cutoff_eq_zero ((le_div_iff₀ hw).mpr (by linarith))]
  ring

omit [InnerProductSpace ℝ E] in
theorem extension_of_mem_set (hS : IsCompact S) {R : ℝ} (hR : 0 < R) {z : E} (hz : z ∈ S) :
    NearestPoint.extension hS R z = z := by
  have hm : z ∈ thickening R S := mem_thickening_iff.mpr ⟨z, hz, by simpa using hR⟩
  rw [NearestPoint.extension_of_mem hS hm]
  exact NearestPoint.map_eq_self hS hR z hz

/-- The rim itself is left where it was. -/
theorem correctedHeight_of_mem (hS : IsCompact S) {R : ℝ} (hR : 0 < R) (w : ℝ) (μ : E → ℝ)
    {z : E} (hz : z ∈ S) : correctedHeight hS R w μ z = μ z := by
  unfold correctedHeight
  rw [extension_of_mem_set hS hR hz]
  ring

omit [InnerProductSpace ℝ E] in
theorem extension_mem (hS : IsCompact S) {R : ℝ} {z : E} (hz : z ∈ thickening R S) :
    NearestPoint.extension hS R z ∈ S := by
  rw [NearestPoint.extension_of_mem hS hz]
  exact (NearestPoint.map hS R ⟨z, hz⟩).property

omit [InnerProductSpace ℝ E] in
theorem dist_extension (hS : IsCompact S) {R : ℝ} {z : E} (hz : z ∈ thickening R S) :
    dist z (NearestPoint.extension hS R z) = infDist z S := by
  rw [NearestPoint.extension_of_mem hS hz]
  exact NearestPoint.map_dist hS R ⟨z, hz⟩

omit [InnerProductSpace ℝ E] in
theorem dist_extension_le (hS : IsCompact S) (R : ℝ) (z : E) :
    dist z (NearestPoint.extension hS R z) ≤ infDist z S := by
  by_cases hz : z ∈ thickening R S
  · exact (dist_extension hS hz).le
  · have he : NearestPoint.extension hS R z = z := by
      simp [NearestPoint.extension, hz]
    rw [he, dist_self]
    exact infDist_nonneg

/-- The correction moves the height by at most the Lipschitz constant
times the smaller of the depth and the width. -/
theorem abs_correctedHeight_sub_le (hS : IsCompact S) (R : ℝ) {w : ℝ} (hw : 0 < w)
    {μ : E → ℝ} {K : NNReal} (hμ : LipschitzWith K μ) (z : E) :
    |correctedHeight hS R w μ z - μ z| ≤ K * min (infDist z S) w := by
  have hK : (0:ℝ) ≤ K := K.coe_nonneg
  by_cases hz : w ≤ infDist z S
  · rw [correctedHeight_of_far hS R hw μ hz, sub_self, abs_zero]
    exact mul_nonneg hK (le_min infDist_nonneg hw.le)
  · have hlt : infDist z S < w := not_le.mp hz
    rw [min_eq_left hlt.le]
    have hd := hμ.dist_le_mul (NearestPoint.extension hS R z) z
    rw [Real.dist_eq, dist_comm] at hd
    have hd' := hd.trans (mul_le_mul_of_nonneg_left (dist_extension_le hS R z) hK)
    have he : correctedHeight hS R w μ z - μ z =
        cutoff (infDist z S / w) * (μ (NearestPoint.extension hS R z) - μ z) := by
      unfold correctedHeight
      ring
    rw [he, abs_mul, abs_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _)).trans hd'

theorem abs_correctedHeight_sub_le_width (hS : IsCompact S) (R : ℝ) {w : ℝ} (hw : 0 < w)
    {μ : E → ℝ} {K : NNReal} (hμ : LipschitzWith K μ) (z : E) :
    |correctedHeight hS R w μ z - μ z| ≤ K * w :=
  (abs_correctedHeight_sub_le hS R hw hμ z).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) K.coe_nonneg)

/-- The corrected height is continuous whenever the width is below reach. -/
theorem continuous_correctedHeight (hS : IsCompact S) {R w : ℝ} (hw : 0 < w) (hwR : w < R)
    (hreach : HasReach S R) {μ : E → ℝ} (hμ : Continuous μ) :
    Continuous (correctedHeight hS R w μ) := by
  rcases S.eq_empty_or_nonempty with hempty | hne
  · have he : correctedHeight hS R w μ = μ := by
      funext z
      have hz : z ∉ thickening R S := by
        intro h
        obtain ⟨y, hy, _⟩ := mem_thickening_iff.mp h
        rw [hempty] at hy
        exact hy
      have hx : NearestPoint.extension hS R z = z := by
        simp [NearestPoint.extension, hz]
      unfold correctedHeight
      rw [hx]
      ring
    rw [he]
    exact hμ
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : infDist z S < R
    · have hopen : IsOpen (thickening R S) := isOpen_thickening
      have hmem : z ∈ thickening R S := (mem_thickening_iff_infDist_lt hne).mpr hz
      have hext := NearestPoint.continuousOn_extension hS R hreach
      have hc : ContinuousOn (correctedHeight hS R w μ) (thickening R S) := by
        unfold correctedHeight
        refine hμ.continuousOn.add (ContinuousOn.mul ?_ ?_)
        · exact (continuous_cutoff.comp
            ((continuous_infDist_pt S).div_const w)).continuousOn
        · exact (hμ.comp_continuousOn hext).sub hμ.continuousOn
      exact hc.continuousAt (hopen.mem_nhds hmem)
    · have hopen : IsOpen {x : E | w < infDist x S} :=
        isOpen_lt continuous_const (continuous_infDist_pt S)
      have hmem : z ∈ {x : E | w < infDist x S} := hwR.trans_le (not_lt.mp hz)
      have heq : correctedHeight hS R w μ =ᶠ[𝓝 z] μ := by
        filter_upwards [hopen.mem_nhds hmem] with x hx
        exact correctedHeight_of_far hS R hw μ (le_of_lt hx)
      exact hμ.continuousAt.congr heq.symm

end ExtendibilityPaper.SectionNine.ReverseEquatorialCut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.correctedHeight_of_near,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.correctedHeight_of_far,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.correctedHeight_of_mem,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.extension_mem,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.dist_extension,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.abs_correctedHeight_sub_le,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.abs_correctedHeight_sub_le_width,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.continuous_correctedHeight] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
