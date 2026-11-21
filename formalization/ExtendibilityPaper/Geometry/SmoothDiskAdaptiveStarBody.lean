import ExtendibilityPaper.Geometry.SmoothDiskAmbientNormalChart
import ExtendibilityPaper.Geometry.SmoothChartSublevel
import ExtendibilityPaper.Geometry.SmoothDistanceSublevel

/-! # The actual adaptive smooth reference selected by its normal chart

For sufficiently small widths the entire smoothed physical hole is in the
actual chart target. Its selected inverse image is compact, contains zero
strictly, has positive radial derivative on its boundary, and remains in
the chart source even after doubling. These properties are derived from
the actual patch and normal tube, with no confinement certificates assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

def normalChartDistanceFunction (w η : ℝ) (hη : 0<η) (x : Ambient d) : ℝ :=
  smoothDistance (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη
    (F.ambientNormalChart normal n hn hc hTube x)-w

theorem contDiff_normalChartDistanceFunction (w η : ℝ) (hη : 0<η) :
    ContDiff ℝ ∞ (F.normalChartDistanceFunction normal n hn hc hTube w η hη) :=
  ((contDiff_smoothDistance _ η hη).comp
    (F.contDiff_ambientNormalChart normal n hn hc hTube)).sub contDiff_const

theorem normalChartDistanceFunction_sublevel (w η : ℝ) (hη : 0<η) :
    {x | F.normalChartDistanceFunction normal n hn hc hTube w η hη x≤0}=
      (F.ambientNormalChart normal n hn hc hTube) ⁻¹'
        smoothDistanceSublevel (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) w η hη := by
  ext x
  simp only [normalChartDistanceFunction,smoothDistanceSublevel,mem_ofPred_eq,mem_preimage,sub_nonpos]

theorem normalChartDistanceFunction_strictSublevel (w η : ℝ) (hη : 0<η) :
    {x | F.normalChartDistanceFunction normal n hn hc hTube w η hη x<0}=
      (F.ambientNormalChart normal n hn hc hTube) ⁻¹'
        {z | smoothDistance (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη z<w} := by
  ext x
  simp only [normalChartDistanceFunction,mem_ofPred_eq,mem_preimage,sub_neg]

theorem normalChartDistanceFunction_zero_neg {w η : ℝ} (hη : 0<η) (hηw : η<w) :
    F.normalChartDistanceFunction normal n hn hc hTube w η hη 0<0 := by
  have hmem : F.stereographicBoundaryParam n hn 0∈
      F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 :=
    ⟨0,by simp,rfl⟩
  have he := (abs_le.mp (smoothDistance_error_le
    (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)
    η hη (F.stereographicBoundaryParam n hn 0))).2
  rw [infDist_zero_of_mem hmem,sub_zero] at he
  change smoothDistance _ η hη (F.ambientNormalChart normal n hn hc hTube 0)-w<0
  rw [F.ambientNormalChart_zero normal n hn hc hTube]
  linarith

/-- The complete selected body has a literal signed-height bound. -/
theorem normalChartDistanceFunction_height_le {w η : ℝ} (hη : 0<η) {x : Ambient d}
    (hx : x∈(F.ambientNormalChart normal n hn hc hTube).source)
    (hfx : F.normalChartDistanceFunction normal n hn hc hTube w η hη x≤0) :
    |((normalFrame n hn).symm x).2|≤w+η := by
  have hh := F.ambientNormalChart_height_le_patch_distance normal n hn hc hTube hx
  have he := (abs_le.mp (smoothDistance_error_le
    (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη
    (F.ambientNormalChart normal n hn hc hTube x))).1
  change smoothDistance _ η hη (F.ambientNormalChart normal n hn hc hTube x)-w≤0 at hfx
  linarith

theorem double_normalChartDistanceFunction_sublevel_subset_source {w η : ℝ} (hη : 0<η)
    (hsmall : 2*(w+η)<R) :
    (fun x : Ambient d => (2:ℝ) • x) ''
      ((F.ambientNormalChart normal n hn hc hTube).source ∩
        {x | F.normalChartDistanceFunction normal n hn hc hTube w η hη x≤0}) ⊆
      (F.ambientNormalChart normal n hn hc hTube).source := by
  rintro _ ⟨x,⟨hx,hfx⟩,rfl⟩
  have hh := F.normalChartDistanceFunction_height_le normal n hn hc hTube hη hx hfx
  rw [ambientNormalChart_source]
  change |((normalFrame n hn).symm ((2:ℝ) • x)).2|<R
  simp only [map_smul,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

/-- A complete, derived geometric package for the actual adaptive reference.
The original kernel radius is only an upper bound and may remain fixed. -/
theorem exists_adaptive_normalChart_starBody (hR : 0<R)
    (hreach : ∀ z∈thickening R
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1),
      ∃! q : Ambient d,
        q∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ∧
        dist z q=infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)) :
    ∃ w₀>0, w₀≤R/8 ∧ ∀ w, 0<w → w≤w₀ → ∀ ρ, 0<ρ →
      ∃ (η : ℝ) (hη : 0<η), η≤ρ ∧ η≤w/64 ∧
      let e := F.ambientNormalChart normal n hn hc hTube
      let f := F.normalChartDistanceFunction normal n hn hc hTube w η hη
      ContDiff ℝ ∞ f ∧ IsCompact (e.source ∩ {x | f x≤0}) ∧
      (0:Ambient d)∈e.source ∧ f 0<0 ∧
      (∀ x∈e.source, f x=0 → 0<fderiv ℝ f x x) ∧
      ((fun x : Ambient d => (2:ℝ) • x) '' (e.source ∩ {x | f x≤0})⊆e.source) ∧
      e '' (e.source ∩ {x | f x≤0})=
        smoothDistanceSublevel (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) w η hη ∧
      e '' (e.source ∩ {x | f x<0})=
        {z | smoothDistance (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη z<w} := by
  let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
  let e := F.ambientNormalChart normal n hn hc hTube
  have hS : IsCompact S := (isCompact_closedBall (0:normalHyperplane n) 1).image
    (F.contDiff_stereographicBoundaryParam n hn).continuous
  have hSne : S.Nonempty := ⟨F.stereographicBoundaryParam n hn 0,0,by simp,rfl⟩
  have hSU : S⊆e.target := by
    rw [ambientNormalChart_target]
    exact F.stereographicPatch_subset_normalChart_target normal n hn hc hR hTube
  obtain ⟨a,ha,haU⟩ := hS.exists_cthickening_subset_open e.open_target hSU
  obtain ⟨b,hb,hbR,hbrad⟩ :=
    F.exists_adaptive_smoothDistance_ambient_radial_level normal n hn hc hR hTube hreach
  refine ⟨min b (a/4),by positivity,(min_le_left _ _).trans hbR,?_⟩
  intro w hw hww ρ hρ
  have hwb : w≤b := hww.trans (min_le_left _ _)
  have hwR : w≤R/8 := hwb.trans hbR
  have hwa : w≤a/4 := hww.trans (min_le_right _ _)
  obtain ⟨η,hη,hηρ,hηw,_,hrad⟩ := hbrad w hw hwb ρ hρ
  have hsubU : smoothDistanceSublevel S w η hη⊆e.target :=
    (smoothDistanceSublevel_subset_cthickening hS hSne w η hη).trans
      ((cthickening_mono (by linarith : w+η≤a) S).trans haU)
  have hstrictU : {z | smoothDistance S η hη z<w}⊆e.target := by
    intro z hz
    apply hsubU
    change smoothDistance S η hη z≤w
    exact (show smoothDistance S η hη z<w from hz).le
  refine ⟨η,hη,hηρ,hηw,F.contDiff_normalChartDistanceFunction normal n hn hc hTube w η hη,?_,
    F.zero_mem_ambientNormalChart_source normal n hn hc hTube hR,
    F.normalChartDistanceFunction_zero_neg normal n hn hc hTube hη (by linarith),?_,
    F.double_normalChartDistanceFunction_sublevel_subset_source normal n hn hc hTube hη (by linarith),?_,?_⟩
  · rw [F.normalChartDistanceFunction_sublevel normal n hn hc hTube]
    exact SmoothChartSublevel.isCompact_source_preimage e hsubU
      (isCompact_smoothDistanceSublevel hS hSne w η hη)
  · intro x hx hfx
    have hxt : |((normalFrame n hn).symm x).2|<R := by
      simpa only [ambientNormalChart_source,mem_ofPred_eq] using hx
    apply hrad x hxt
    exact sub_eq_zero.mp hfx
  · rw [F.normalChartDistanceFunction_sublevel normal n hn hc hTube]
    exact SmoothChartSublevel.image_source_preimage e hsubU
  · rw [F.normalChartDistanceFunction_strictSublevel normal n hn hc hTube]
    exact SmoothChartSublevel.image_source_preimage e hstrictU

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalChartDistanceFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_normalChartDistanceFunction,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalChartDistanceFunction_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalChartDistanceFunction_strictSublevel,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalChartDistanceFunction_zero_neg,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalChartDistanceFunction_height_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.double_normalChartDistanceFunction_sublevel_subset_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_adaptive_normalChart_starBody] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
