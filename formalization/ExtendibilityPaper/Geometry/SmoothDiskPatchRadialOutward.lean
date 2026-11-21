import ExtendibilityPaper.Geometry.SmoothDiskPatchRadialField
import ExtendibilityPaper.Geometry.SmoothDiskPatchNearestCone
import ExtendibilityPaper.Geometry.CompactTaylorRemainder
import ExtendibilityPaper.Geometry.NormalConeRadialEstimate
import ExtendibilityPaper.Geometry.NearestPointAnnulus

/-! # Actual outward radial motion on sufficiently thin patch neighborhoods

The smooth radial field of the stereographic normal chart points strictly
outward on every sufficiently small positive distance level of the actual
patch. Compactness, the nearest-point normal cone, and a uniform first-order
Taylor estimate prove the bound; radial transversality is not an assumption.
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
theorem stereographicPatch_subset_normalChart_target :
    F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ⊆
      (F.stereographicNormalChart normal n hn hc hTube).target := by
  rintro z ⟨v,_,rfl⟩
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hs : (v,0)∈e.source := ⟨trivial,by simpa using neg_neg_of_pos hR,hR⟩
  have he := e.map_source hs
  change F.stereographicNormalMap normal n hn (v,0)∈e.target at he
  simpa only [stereographicNormalMap,zero_smul,add_zero] using he

include hR in
/-- One shape-dependent radius works for all nearest feet and all outward
normal-cone directions of the entire closed patch. -/
theorem exists_patchRadialField_nearest_pairing_lower :
    ∃ δ>0, ∀ v : normalHyperplane n, ‖v‖≤1 → ∀ z : Ambient d,
      (∀ y∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1,
        dist z (F.stereographicBoundaryParam n hn v)≤dist z y) →
      dist z (F.stereographicBoundaryParam n hn v)<δ →
      z∈(F.stereographicNormalChart normal n hn hc hTube).target ∧
      ‖z-F.stereographicBoundaryParam n hn v‖^2/2≤
        ⟪z-F.stereographicBoundaryParam n hn v,F.patchRadialField normal n hn hc hTube z⟫_ℝ := by
  let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
  let W := F.patchRadialField normal n hn hc hTube
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hS : IsCompact S := (isCompact_closedBall (0:normalHyperplane n) 1).image
    (F.contDiff_stereographicBoundaryParam n hn).continuous
  have hSU : S⊆e.target := F.stereographicPatch_subset_normalChart_target normal n hn hc hR hTube
  have hW : ContDiffOn ℝ ∞ W e.target := F.contDiffOn_patchRadialField normal n hn hc hTube
  have hD : ContinuousOn (fderiv ℝ W) e.target :=
    hW.continuousOn_fderiv_of_isOpen e.open_target (by simp)
  obtain ⟨a,ha,hTaylor⟩ := exists_uniform_taylor_remainder hS e.open_target hSU
    (fun x hx => (hW.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp))
    hD (ε := 1/4) (by norm_num)
  obtain ⟨M,hM,hMb⟩ := (hS.image_of_continuousOn (hD.mono hSU)).isBounded.exists_pos_norm_le
  have hraw := (F.contDiff_patchConormalRaw normal n hn hc hR).continuous
  obtain ⟨B,hB,hBb⟩ := ((isCompact_closedBall (0:normalHyperplane n) 1).image hraw).isBounded.exists_pos_norm_le
  let ell : ℝ := 1/(B+1)
  have hell : 0<ell := by dsimp [ell]; positivity
  have hMp : 0<2*M+1 := by positivity
  refine ⟨min a (ell/(2*M+1)),lt_min ha (div_pos hell hMp),?_⟩
  intro v hv z hmin hz
  let q := F.stereographicBoundaryParam n hn v
  have hq : q∈S := ⟨v,mem_closedBall_zero_iff.mpr hv,rfl⟩
  have hzA : dist z q<a := hz.trans_le (min_le_left _ _)
  obtain ⟨hzU,htaylor⟩ := hTaylor q hq z hzA
  refine ⟨hzU,?_⟩
  obtain ⟨t,s,hs,hcomp,hres,hnorm⟩ := F.nearest_patch_residual_cone normal n hn hc hR hv hmin
  have hCn : ‖F.patchConormal normal n hn v‖≤1 := by
    by_cases hv0 : v=0
    · rw [hv0,patchConormal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      by_cases hh : ‖F.patchConormalRaw normal n hn 0‖=0
      · simp only [hh,inv_zero,mul_zero,zero_le_one]
      · rw [inv_mul_cancel₀ hh]
    · exact (F.norm_patchConormal normal n hn hc hR hv0).le
  have hbase : s*ell≤⟪z-q,W q⟫_ℝ := by
    rw [hres,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    have hzero := F.inner_normal_patchRadialField_boundary normal n hn hc hR hTube v
    change ⟪F.stereographicNormal normal n hn v,W q⟫_ℝ=0 at hzero
    rw [hzero,mul_zero,zero_add]
    by_cases hs0 : s=0
    · simp only [hs0,zero_mul,le_refl]
    · have hv1 : ‖v‖=1 := by
        have := (mul_eq_zero.mp hcomp).resolve_left hs0
        linarith
      have hv0 : v≠0 := by intro h; simp [h] at hv1
      have hrawpos := norm_pos_iff.mpr (F.patchConormalRaw_ne_zero normal n hn hc hR hv0)
      have hbnd : ‖F.patchConormalRaw normal n hn v‖≤B+1 :=
        (hBb _ ⟨v,mem_closedBall_zero_iff.mpr hv,rfl⟩).trans (by linarith)
      apply mul_le_mul_of_nonneg_left _ hs
      change ell≤⟪F.patchConormal normal n hn v,F.patchRadialField normal n hn hc hTube
        (F.stereographicBoundaryParam n hn v)⟫_ℝ
      rw [F.inner_conormal_patchRadialField_boundary normal n hn hc hR hTube,hv1,one_pow,mul_one]
      simpa only [ell,one_div] using one_div_le_one_div_of_le hrawpos hbnd
  have hsmall : (2*M+1)*‖z-q‖≤ell := by
    have hzB : ‖z-q‖≤ell/(2*M+1) :=
      (show dist z q<ell/(2*M+1) from hz.trans_le (min_le_right _ _)).le
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hMp).mp hzB)
  exact normal_cone_radial_inner_lower
    (F.stereographicNormal normal n hn v) (F.patchConormal normal n hn v)
    (z-q) (W q) (W z) (fderiv ℝ W q) t s M ell
    (F.norm_stereographicNormal normal n hn v) hCn hs hM.le hres hnorm hbase
    (hMb _ ⟨q,hq,rfl⟩)
    (F.inner_normal_fderiv_patchRadialField_normal normal n hn hc hR hTube v)
    hsmall (by simpa only [div_eq_mul_inv,mul_comm,one_mul] using htaylor)

include hR in
/-- Actual radial transversality of the raw distance on a full positive
distance tube, with one radius for the whole closed patch. -/
theorem exists_patchRadialField_distance_derivative_lower
    (hreach : ∀ z∈thickening R
      (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1),
      ∃! q : Ambient d,
        q∈F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 ∧
        dist z q=infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)) :
    ∃ δ>0, δ≤R ∧ ∀ z : Ambient d,
      0 < infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) →
      infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)<δ →
      z∈(F.stereographicNormalChart normal n hn hc hTube).target ∧
      infDist z (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)/2≤
        fderiv ℝ (fun x => infDist x
          (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1)) z
          (F.patchRadialField normal n hn hc hTube z) := by
  let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
  have hS : IsCompact S := (isCompact_closedBall (0:normalHyperplane n) 1).image
    (F.contDiff_stereographicBoundaryParam n hn).continuous
  have hSne : S.Nonempty := ⟨F.stereographicBoundaryParam n hn 0,0,by simp,rfl⟩
  obtain ⟨a,ha,haout⟩ := F.exists_patchRadialField_nearest_pairing_lower normal n hn hc hR hTube
  refine ⟨min a R,lt_min ha hR,min_le_right _ _,?_⟩
  intro z hd hz
  have hzR : z∈thickening R S := (mem_thickening_iff_infDist_lt hSne).mpr
    (hz.trans_le (min_le_right _ _))
  have hq : NearestPoint.extension hS R z∈S := by
    rw [NearestPoint.extension_of_mem hS hzR]
    exact (NearestPoint.map hS R ⟨z,hzR⟩).property
  obtain ⟨v,hv,hveq⟩ := hq
  have hdist : dist z (F.stereographicBoundaryParam n hn v)=infDist z S := by
    rw [hveq,NearestPoint.extension_of_mem hS hzR]
    exact NearestPoint.map_dist hS R ⟨z,hzR⟩
  have hmin : ∀ y∈S, dist z (F.stereographicBoundaryParam n hn v)≤dist z y := by
    intro y hy
    rw [hdist]
    exact infDist_le_dist_of_mem hy
  have hza : dist z (F.stereographicBoundaryParam n hn v)<a :=
    hdist.trans_lt (hz.trans_le (min_le_left _ _))
  obtain ⟨hzU,hpair⟩ := haout v (mem_closedBall_zero_iff.mp hv) z hmin hza
  refine ⟨hzU,?_⟩
  rw [← dist_eq_norm,hdist] at hpair
  change infDist z S/2≤fderiv ℝ (fun x=>infDist x S) z _
  rw [NearestPoint.fderiv_infDist_eq_inner_distanceNormal hS R hreach hzR hd]
  change infDist z S/2≤⟪NearestPoint.distanceNormal hS R z,
    F.patchRadialField normal n hn hc hTube z⟫_ℝ
  rw [NearestPoint.distanceNormal,← hveq,real_inner_smul_left,mul_comm,← div_eq_mul_inv]
  apply (le_div_iff₀ hd).mpr
  nlinarith

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicPatch_subset_normalChart_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_patchRadialField_nearest_pairing_lower,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_patchRadialField_distance_derivative_lower] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
