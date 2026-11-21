import ExtendibilityPaper.Geometry.SmoothDiskPatchRadialOutward
import ExtendibilityPaper.Geometry.SmoothDistanceRadialTransfer

/-! # An actual smooth reference with positive radial derivative

For every sufficiently small width, a concrete finer smoothing of the
actual patch distance is radially transverse in the stereographic normal
chart. The prescribed original kernel radius is only an upper bound; the
original corrected target is not altered by this reference construction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0<R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hR in
/-- The width threshold and field bound are derived from the actual compact
patch. The explicit adaptive kernel works for any positive original scale. -/
theorem exists_adaptive_smoothDistance_radial_bound
    (hreach : ∀ z∈thickening R
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1),
      ∃! q : Ambient d,
        q∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ∧
        dist z q=infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)) :
    ∃ w₀>0, w₀≤R/8 ∧ ∃ M>0, ∀ w, ∀ _hw : 0<w, w≤w₀ → ∀ ρ, ∀ _hρ : 0<ρ,
      let η := SmoothDistanceRadialTransfer.radius (1/4) M w ρ
      ∃ hη : 0<η, ∀ z∈distanceLevelBand
        (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) w,
        z∈(F.stereographicNormalChart normal n hn hc hTube).target ∧
        ‖F.patchRadialField normal n hn hc hTube z‖≤M ∧
        w/8≤fderiv ℝ (smoothDistance
          (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη) z
          (F.patchRadialField normal n hn hc hTube z) := by
  let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
  let W := F.patchRadialField normal n hn hc hTube
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hS : IsCompact S := (isCompact_closedBall (0:normalHyperplane n) 1).image
    (F.contDiff_stereographicBoundaryParam n hn).continuous
  have hSne : S.Nonempty := ⟨F.stereographicBoundaryParam n hn 0,0,by simp,rfl⟩
  have hSU : S⊆e.target := F.stereographicPatch_subset_normalChart_target normal n hn hc hR hTube
  obtain ⟨a,ha,haU⟩ := hS.exists_cthickening_subset_open e.open_target hSU
  have hW : ContinuousOn W e.target := (F.contDiffOn_patchRadialField normal n hn hc hTube).continuousOn
  obtain ⟨M,hM,hMb⟩ := ((hS.cthickening (r := a)).image_of_continuousOn
    (hW.mono haU)).isBounded.exists_pos_norm_le
  obtain ⟨b,hb,_,hbout⟩ := F.exists_patchRadialField_distance_derivative_lower normal n hn hc hR hTube hreach
  refine ⟨min (R/8) (min (a/4) (b/4)),by positivity,min_le_left _ _,M,hM,?_⟩
  intro w hw hww ρ hρ
  have hwR : w≤R/8 := hww.trans (min_le_left _ _)
  have hwa : w≤a/4 := hww.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwb : w≤b/4 := hww.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨SmoothDistanceRadialTransfer.radius_pos (by norm_num) hM.le hw hρ,?_⟩
  intro z hz
  have hd : 0 < infDist z S := by have := hz.1; dsimp only [S]; linarith
  have hda : infDist z S<a := by have := hz.2; dsimp only [S]; linarith
  have hdb : infDist z S<b := by have := hz.2; dsimp only [S]; linarith
  obtain ⟨hzU,hraw⟩ := hbout z hd hdb
  have hzA : z∈cthickening a S :=
    thickening_subset_cthickening a S ((mem_thickening_iff_infDist_lt hSne).mpr hda)
  have hbound : ‖W z‖≤M := hMb _ ⟨z,hzA,rfl⟩
  refine ⟨hzU,hbound,?_⟩
  have hrawquarter : (1/4:ℝ)*w≤fderiv ℝ (fun y=>infDist y S) z (W z) := by
    have := hz.1
    change infDist z S/2≤_ at hraw
    linarith
  have hh := SmoothDistanceRadialTransfer.lower_bound_at_radius hS R hreach hw hwR hρ
    (by norm_num : (0:ℝ)<1/4) hM.le hz hbound hrawquarter
  convert hh using 1
  ring

/-- Chain rule in the literal max-product chart coordinates. -/
theorem fderiv_smoothDistance_stereographicNormalMap_radial
    {S : Set (Ambient d)} {η : ℝ} (hη : 0<η)
    (p : normalHyperplane n × ℝ) (hp : |p.2|<R) :
    fderiv ℝ (fun q => smoothDistance S η hη (F.stereographicNormalMap normal n hn q)) p p =
      fderiv ℝ (smoothDistance S η hη) (F.stereographicNormalMap normal n hn p)
        (F.patchRadialField normal n hn hc hTube (F.stereographicNormalMap normal n hn p)) := by
  rw [F.patchRadialField_apply_chart normal n hn hc hTube p hp]
  change fderiv ℝ (smoothDistance S η hη ∘ F.stereographicNormalMap normal n hn) p p=_
  rw [fderiv_comp p ((contDiff_smoothDistance S η hη).differentiable (by simp) _)
    ((F.contDiff_stereographicNormalMap normal n hn).differentiable (by simp) p)]
  rfl

/-- Moving to the actual ambient Euclidean space preserves the same radial
derivative exactly; no Hilbert structure is imposed on the max product. -/
theorem fderiv_smoothDistance_ambientNormalMap_radial
    {S : Set (Ambient d)} {η : ℝ} (hη : 0<η) (x : Ambient d)
    (hx : |((normalFrame n hn).symm x).2|<R) :
    fderiv ℝ (fun y => smoothDistance S η hη
      (F.stereographicNormalMap normal n hn ((normalFrame n hn).symm y))) x x =
      fderiv ℝ (smoothDistance S η hη)
        (F.stereographicNormalMap normal n hn ((normalFrame n hn).symm x))
        (F.patchRadialField normal n hn hc hTube
          (F.stereographicNormalMap normal n hn ((normalFrame n hn).symm x))) := by
  let g := fun q => smoothDistance S η hη (F.stereographicNormalMap normal n hn q)
  have hg : Differentiable ℝ g :=
    ((contDiff_smoothDistance S η hη).comp (F.contDiff_stereographicNormalMap normal n hn)).differentiable (by simp)
  change fderiv ℝ (g ∘ (normalFrame n hn).symm) x x=_
  rw [fderiv_comp x (hg _) (normalFrame n hn).symm.differentiableAt]
  simp only [ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  exact F.fderiv_smoothDistance_stereographicNormalMap_radial normal n hn hc hTube hη _ hx

include hR in
/-- A ready-to-use Euclidean radial-positivity statement for the actual
smooth reference level. The entire physical level lies in the actual chart
target, and the defining function in ambient source coordinates has a
strictly positive radial derivative at every crossing within the strip. -/
theorem exists_adaptive_smoothDistance_ambient_radial_level
    (hreach : ∀ z∈thickening R
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1),
      ∃! q : Ambient d,
        q∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ∧
        dist z q=infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)) :
    ∃ w₀>0, w₀≤R/8 ∧ ∀ w, 0<w → w≤w₀ → ∀ ρ, 0<ρ →
      ∃ (η : ℝ) (hη : 0<η), η≤ρ ∧ η≤w/64 ∧
      (∀ z, smoothDistance
        (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη z=w →
        z∈(F.stereographicNormalChart normal n hn hc hTube).target) ∧
      ∀ x : Ambient d, |((normalFrame n hn).symm x).2|<R →
        smoothDistance (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη
          (F.stereographicNormalMap normal n hn ((normalFrame n hn).symm x))=w →
        0<fderiv ℝ (fun y => smoothDistance
          (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη
          (F.stereographicNormalMap normal n hn ((normalFrame n hn).symm y))-w) x x := by
  obtain ⟨w₀,hw₀,hw₀R,M,hM,hbound⟩ :=
    F.exists_adaptive_smoothDistance_radial_bound normal n hn hc hR hTube hreach
  refine ⟨w₀,hw₀,hw₀R,?_⟩
  intro w hw hww ρ hρ
  obtain ⟨hη,hηbound⟩ := hbound w hw hww ρ hρ
  let η := SmoothDistanceRadialTransfer.radius (1/4) M w ρ
  have hηw : η≤w/64 := SmoothDistanceRadialTransfer.radius_le_width _ _ _ _
  have hband {z : Ambient d}
      (hz : smoothDistance (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) η hη z=w) :
      z∈distanceLevelBand (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) w := by
    have hh := smoothDistance_level_subset_openDistanceLevelBand hw η hη hηw hz
    exact ⟨hh.1.le,hh.2.le⟩
  refine ⟨η,hη,SmoothDistanceRadialTransfer.radius_le_original _ _ _ _,hηw,?_,?_⟩
  · intro z hz
    exact (hηbound z (hband hz)).1
  · intro x hx hxlevel
    have hh := (hηbound _ (hband hxlevel)).2.2
    rw [fderiv_sub_const,F.fderiv_smoothDistance_ambientNormalMap_radial normal n hn hc hTube hη x hx]
    exact (by positivity : (0:ℝ)<w/8).trans_le hh

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_adaptive_smoothDistance_radial_bound,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_smoothDistance_stereographicNormalMap_radial,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_smoothDistance_ambientNormalMap_radial,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_adaptive_smoothDistance_ambient_radial_level] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
