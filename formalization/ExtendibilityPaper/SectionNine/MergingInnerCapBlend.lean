import ExtendibilityPaper.Geometry.SmoothDistanceReferenceSublevel
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier
import ExtendibilityPaper.Geometry.SmoothDistanceSublevel

/-!
# Blending a smoothed distance with the exact distance

For a compact set `S` of positive reach the mollified distance `smoothDistance`
has smooth regular levels, but the mollification moves every level by an amount
of the order of the kernel, also far from the singular part of the distance.
Here the mollified distance is replaced by the *exact* distance wherever a
cutoff `χ` equals one:

  `blend S ρ χ = smoothDistance S ρ + χ * (infDist · S - smoothDistance S ρ)`.

Only two properties of the cutoff are used: its topological support lies in an
open set on which the exact distance is smooth, and `ρ` times its gradient
bound is at most `1/4`. Then the blend is smooth, stays within `ρ` of the
exact distance, its `w`-level is regular, and its closed `w`-sublevel is the
image of the mollified `w`-sublevel under an actual ambient diffeomorphism.
Nothing about the shape of `S` enters here.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The mollified distance, replaced by the exact distance where `χ = 1`. -/
def blend (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) (χ : E → ℝ) (z : E) : ℝ :=
  smoothDistance S ρ hρ z + χ z * (infDist z S - smoothDistance S ρ hρ z)

theorem blend_of_one (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) {χ : E → ℝ} {z : E} (h : χ z = 1) :
    blend S ρ hρ χ z = infDist z S := by
  simp only [blend, h, one_mul, add_sub_cancel]

theorem blend_of_zero (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) {χ : E → ℝ} {z : E} (h : χ z = 0) :
    blend S ρ hρ χ z = smoothDistance S ρ hρ z := by
  simp only [blend, h, zero_mul, add_zero]

/-- The blend is as close to the exact distance as the mollification. -/
theorem abs_blend_sub_le (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) {χ : E → ℝ} {z : E}
    (h0 : 0 ≤ χ z) (h1 : χ z ≤ 1) : |blend S ρ hρ χ z - infDist z S| ≤ ρ := by
  have he := smoothDistance_error_le S ρ hρ z
  have hform : blend S ρ hρ χ z - infDist z S =
      (1 - χ z) * (smoothDistance S ρ hρ z - infDist z S) := by
    simp only [blend]; ring
  rw [hform, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
  calc
    _ ≤ 1 * ρ := mul_le_mul (by linarith) he (abs_nonneg _) zero_le_one
    _ = ρ := one_mul ρ

theorem blend_eventuallyEq_of_notMem_tsupport (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) {χ : E → ℝ}
    {z : E} (hz : z ∉ tsupport χ) : blend S ρ hρ χ =ᶠ[𝓝 z] smoothDistance S ρ hρ := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
  exact blend_of_zero S ρ hρ hy

/-- Smoothness needs the exact distance to be smooth only near the support of the cutoff. -/
theorem contDiff_blend (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {O : Set E} (hO : IsOpen O) (hsupp : tsupport χ ⊆ O)
    (hd : ContDiffOn ℝ ∞ (fun z : E => infDist z S) O) : ContDiff ℝ ∞ (blend S ρ hρ χ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · have hdz : ContDiffAt ℝ ∞ (fun z : E => infDist z S) z :=
      hd.contDiffAt (hO.mem_nhds (hsupp hz))
    have hs : ContDiffAt ℝ ∞ (smoothDistance S ρ hρ) z := (contDiff_smoothDistance S ρ hρ).contDiffAt
    exact hs.add (hχ.contDiffAt.mul (hdz.sub hs))
  · exact (contDiff_smoothDistance S ρ hρ).contDiffAt.congr_of_eventuallyEq
      (blend_eventuallyEq_of_notMem_tsupport S ρ hρ hz)

variable {S : Set E} (hS : IsCompact S) (R : ℝ)
  (hreach : ∀ z ∈ thickening R S, ∃! p : E, p ∈ S ∧ dist z p = infDist z S)
  {w ρ : ℝ} (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρsmall : ρ ≤ w/16384)
  {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ z, 0 ≤ χ z) (h1 : ∀ z, χ z ≤ 1)
  {L : ℝ} (hL : ∀ z, ‖fderiv ℝ χ z‖ ≤ L) (hρL : ρ * L ≤ 1/4)
  {O : Set E} (hO : IsOpen O) (hsupp : tsupport χ ⊆ O)
  (hd : ContDiffOn ℝ ∞ (fun z : E => infDist z S) O)

include h0 h1 hρsmall in
/-- Points of the blended level lie in the band where the distance is regular. -/
theorem blend_level_mem_band {z : E} (hz : blend S ρ hρ χ z = w) :
    z ∈ distanceLevelBand S w := by
  have he := abs_le.mp (abs_blend_sub_le S ρ hρ (h0 z) (h1 z))
  rw [hz] at he
  constructor <;> linarith

include hχ hO hsupp hd in
/-- The exact derivative of the blend on the support of the cutoff. -/
theorem hasFDerivAt_blend {z : E} (hz : z ∈ tsupport χ) :
    HasFDerivAt (blend S ρ hρ χ)
      (fderiv ℝ (smoothDistance S ρ hρ) z +
        (χ z • (fderiv ℝ (fun y : E => infDist y S) z - fderiv ℝ (smoothDistance S ρ hρ) z) +
          (infDist z S - smoothDistance S ρ hρ z) • fderiv ℝ χ z)) z := by
  have hdz : HasFDerivAt (fun y : E => infDist y S) (fderiv ℝ (fun y : E => infDist y S) z) z :=
    ((hd.contDiffAt (hO.mem_nhds (hsupp hz))).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt (smoothDistance S ρ hρ) (fderiv ℝ (smoothDistance S ρ hρ) z) z :=
    ((contDiff_smoothDistance S ρ hρ).differentiable (by simp) z).hasFDerivAt
  have hc : HasFDerivAt χ (fderiv ℝ χ z) z := (hχ.differentiable (by simp) z).hasFDerivAt
  exact hs.add (hc.mul (hdz.sub hs))

include hS hreach hw hwR hρsmall hχ h0 h1 hL hρL hO hsupp hd in
/-- The gradient of the blend differs from the mollified gradient by at most `5/16`
on the whole blended level. This is the hypothesis of the reference isotopy. -/
theorem norm_fderiv_blend_sub_le {z : E} (hz : blend S ρ hρ χ z = w) :
    ‖fderiv ℝ (blend S ρ hρ χ) z - fderiv ℝ (smoothDistance S ρ hρ) z‖ ≤ (5/16 : ℝ) := by
  by_cases hzs : z ∈ tsupport χ
  · rw [(hasFDerivAt_blend hρ hχ hO hsupp hd hzs).fderiv, add_sub_cancel_left]
    have hband := blend_level_mem_band hρ hρsmall h0 h1 hz
    have herr := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR ρ hρ (by linarith) hband
    rw [norm_sub_rev] at herr
    have hval := smoothDistance_error_le S ρ hρ z
    rw [abs_sub_comm] at hval
    have hratio : 8*ρ/w ≤ (1/16 : ℝ) := (div_le_iff₀ hw).mpr (by linarith)
    have hLnonneg : 0 ≤ L := (norm_nonneg _).trans (hL z)
    calc
      _ ≤ ‖χ z • (fderiv ℝ (fun y : E => infDist y S) z - fderiv ℝ (smoothDistance S ρ hρ) z)‖ +
          ‖(infDist z S - smoothDistance S ρ hρ z) • fderiv ℝ χ z‖ := norm_add_le _ _
      _ ≤ 1 * (8*ρ/w) + ρ * L := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
        exact add_le_add (mul_le_mul (h1 z) herr (norm_nonneg _) zero_le_one)
          (mul_le_mul hval (hL z) (norm_nonneg _) hρ.le)
      _ ≤ 5/16 := by linarith
  · rw [(blend_eventuallyEq_of_notMem_tsupport S ρ hρ hzs).fderiv_eq, sub_self, norm_zero]
    norm_num

include hS hreach hw hwR hρsmall hχ h0 h1 hL hρL hO hsupp hd in
/-- The blended level is regular, with an explicit gradient bound. -/
theorem norm_fderiv_blend_ge {z : E} (hz : blend S ρ hρ χ z = w) :
    (3/16 : ℝ) ≤ ‖fderiv ℝ (blend S ρ hρ χ) z‖ := by
  have hband := blend_level_mem_band hρ hρsmall h0 h1 hz
  have hhalf := half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ
    (by linarith) hband
  have hdiff := norm_fderiv_blend_sub_le hS R hreach hw hwR hρ hρsmall hχ h0 h1 hL hρL hO hsupp hd hz
  have htri := norm_sub_norm_le (fderiv ℝ (smoothDistance S ρ hρ) z) (fderiv ℝ (blend S ρ hρ χ) z)
  rw [norm_sub_rev] at htri
  linarith

include hS hreach hw hwR hρsmall hχ h0 h1 hL hρL hO hsupp hd in
/-- The frontier of the blended body is exactly the blended level. -/
theorem frontier_blend_sublevel :
    frontier {z : E | blend S ρ hρ χ z ≤ w} = {z : E | blend S ρ hρ χ z = w} := by
  apply SmoothLevel.frontier_closedSublevel (contDiff_blend S ρ hρ hχ hO hsupp hd).continuous
  intro z hz hzero
  have h := norm_fderiv_blend_ge hS R hreach hw hwR hρ hρsmall hχ h0 h1 hL hρL hO hsupp hd hz
  rw [hzero, norm_zero] at h
  norm_num at h

include hS hreach hw hwR hρsmall hχ h0 h1 hL hρL hO hsupp hd in
/-- **The blended body is a diffeomorphic copy of the mollified body.** One actual
ambient diffeomorphism carries the closed and the open mollified sublevel onto
the closed and the open blended sublevel. -/
theorem exists_diffeomorph_blend_sublevel (hne : S.Nonempty) :
    ∃ H : E ≃ₘ[ℝ] E,
      H '' smoothDistanceSublevel S w ρ hρ = {z : E | blend S ρ hρ χ z ≤ w} ∧
      H '' {z : E | smoothDistance S ρ hρ z < w} = {z : E | blend S ρ hρ χ z < w} := by
  have hf := contDiff_blend S ρ hρ hχ hO hsupp hd
  have hvalue : ∀ z, |blend S ρ hρ χ z - infDist z S| ≤ 11*ρ := fun z =>
    (abs_blend_sub_le S ρ hρ (h0 z) (h1 z)).trans (by linarith)
  have hder : ∀ z, blend S ρ hρ χ z = w →
      ‖fderiv ℝ (blend S ρ hρ χ) z - fderiv ℝ (smoothDistance S ρ hρ) z‖ ≤ (5/16 : ℝ) := fun z hz =>
    norm_fderiv_blend_sub_le hS R hreach hw hwR hρ hρsmall hχ h0 h1 hL hρL hO hsupp hd hz
  exact ⟨SmoothDistanceReference.isotopy hS hne R hreach hw hwR hρ hρsmall hρ le_rfl hf hvalue hder 1,
    SmoothDistanceReference.isotopy_one_image_sublevel hS hne R hreach hw hwR hρ hρsmall hρ le_rfl
      hf hvalue hder,
    SmoothDistanceReference.isotopy_one_image_strictSublevel hS hne R hreach hw hwR hρ hρsmall hρ
      le_rfl hf hvalue hder⟩

include h0 h1 in
/-- The blended body lies between the two parallel neighbourhoods of `S`. -/
theorem blend_sublevel_subset_cthickening (hS : IsCompact S) (hne : S.Nonempty) :
    {z : E | blend S ρ hρ χ z ≤ w} ⊆ cthickening (w + ρ) S := by
  intro z hz
  have he := (abs_le.mp (abs_blend_sub_le S ρ hρ (h0 z) (h1 z))).1
  obtain ⟨p, hp, hpd⟩ := hS.exists_infDist_eq_dist hne z
  apply mem_cthickening_of_dist_le z p (w + ρ) S hp
  change blend S ρ hρ χ z ≤ w at hz
  rw [← hpd]
  linarith

include h0 h1 in
theorem cthickening_subset_blend_sublevel (hS : IsCompact S) (hρw : ρ ≤ w) :
    cthickening (w - ρ) S ⊆ {z : E | blend S ρ hρ χ z ≤ w} := by
  rw [hS.cthickening_eq_biUnion_closedBall (sub_nonneg.mpr hρw)]
  intro z hz
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz
  have hdist := (infDist_le_dist_of_mem hp).trans (mem_closedBall.mp hzp)
  have he := (abs_le.mp (abs_blend_sub_le S ρ hρ (h0 z) (h1 z))).2
  change blend S ρ hρ χ z ≤ w
  linarith

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.blend,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.abs_blend_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_blend,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasFDerivAt_blend,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.norm_fderiv_blend_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.norm_fderiv_blend_ge,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.frontier_blend_sublevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_blend_sublevel,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.blend_sublevel_subset_cthickening,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cthickening_subset_blend_sublevel] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
