import ExtendibilityPaper.SectionNine.ReverseArmMetricLevelWall
import ExtendibilityPaper.SectionNine.ReverseArmClipNormal

/-! # Ascent, uniform reach and sandwich of the rounded metric level

For the hole over the upper patch with wall radius `c = 3a/2` and rounding
`η ≤ a^2/128`, every point of the rounded metric level has a unit direction
along which each active branch increases at rate at least `a/2`. At signed
height at least `3a/4` in absolute value the direction is the foot normal
on the side of the point: the tangent ball estimate gives the rate for the
wall and for the slab together. At smaller height the slab branch is
inactive and the direction is the unit displacement from the nearest point
of the patch. The reach theorem then holds with no ascent hypothesis, at
the radius `a/(8*(2 + 72*C*a^2/η))`. For `η = a^2/128` this is
`a/(8*(2 + 9216*C))` with `C` the constant of the smooth maximum. The zero
sublevel lies between the sharp holes of wall radii `sqrt(c^2 - 3η/2)` and
`c`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 80000
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel RoundBall
  ReverseCompletedArm ReverseCompletedArmTameness ReverseArmHeightWall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The ascent direction of the rounded metric level at rate `a/2`. -/
theorem metricLevel_ascent {R a η : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ha : 0 < a) (h8 : 8*a ≤ R) (hη : 0 < η)
    (hηa : η ≤ a^2/128) (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) :
    ∃ u : Ambient d, ‖u‖ ≤ 1 ∧
      (patchWall (range F.boundaryMap) a x - patchWall (F.upperPatch i) (3/2*a) x < η →
        a/2 ≤ fderiv ℝ (patchWall (F.upperPatch i) (3/2*a)) x u) ∧
      (patchWall (F.upperPatch i) (3/2*a) x - patchWall (range F.boundaryMap) a x < η →
        a/2 ≤ fderiv ℝ (patchWall (range F.boundaryMap) a) x u) := by
  have hru : HasReach (F.upperPatch i) R := F.upperPatch_hasReach i htame hΓ
  have hrb : HasReach (range F.boundaryMap) R := by
    rw [F.boundaryMap_range_eq_frontier]
    exact F.frontier_hasReach htame
  obtain ⟨hR,ν,_,tube⟩ := htame
  have hSu := F.isCompact_upperPatch i
  have hnu := upperPatch_nonempty F i
  have hSb := F.isCompact_boundary
  have hnb := ReverseArmPhysicalDefiners.boundary_nonempty F
  have hc : (0:ℝ) ≤ 3/2*a := by positivity
  have hx' : smoothMaximum η (patchWall (F.upperPatch i) (3/2*a) x)
      (patchWall (range F.boundaryMap) a x) = 0 := hx
  have hmax := max_le_smoothMaximum hη (patchWall (F.upperPatch i) (3/2*a) x)
    (patchWall (range F.boundaryMap) a x)
  have hadd := smoothMaximum_le_max_add hη (patchWall (F.upperPatch i) (3/2*a) x)
    (patchWall (range F.boundaryMap) a x)
  rw [hx'] at hmax hadd
  have hdu : infDist x (F.upperPatch i) ≤ 3/2*a :=
    (patchWall_nonpos_iff hc x).mp ((le_max_left _ _).trans hmax)
  have hdb : infDist x (range F.boundaryMap) ≤ a :=
    (patchWall_nonpos_iff ha.le x).mp ((le_max_right _ _).trans hmax)
  have hxu : x ∈ thickening R (F.upperPatch i) :=
    (mem_thickening_iff_infDist_lt hnu).mpr (by linarith)
  have hxb : x ∈ thickening R (range F.boundaryMap) :=
    (mem_thickening_iff_infDist_lt hnb).mpr (by linarith)
  set qu := (NearestPoint.map hSu R ⟨x,hxu⟩).val with hqu
  set qb := (NearestPoint.map hSb R ⟨x,hxb⟩).val with hqb
  have hqu_mem : qu ∈ range F.boundaryMap :=
    image_subset_range _ _ (NearestPoint.map hSu R ⟨x,hxu⟩).property
  have hqb_mem : qb ∈ range F.boundaryMap := (NearestPoint.map hSb R ⟨x,hxb⟩).property
  have hqu_d : dist x qu = infDist x (F.upperPatch i) := NearestPoint.map_dist hSu R ⟨x,hxu⟩
  have hqb_d : dist x qb = infDist x (range F.boundaryMap) :=
    NearestPoint.map_dist hSb R ⟨x,hxb⟩
  have hDU (u : Ambient d) : fderiv ℝ (patchWall (F.upperPatch i) (3/2*a)) x u =
      2 * ⟪x - qu,u⟫_ℝ := by
    rw [(patchWall_hasFDerivAt hSu hru (3/2*a) hxu).fderiv]
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    rfl
  have hDV (u : Ambient d) : fderiv ℝ (patchWall (range F.boundaryMap) a) x u =
      2 * ⟪x - qb,u⟫_ℝ := by
    rw [(patchWall_hasFDerivAt hSb hrb a hxb).fderiv]
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
    rfl
  have hxc : x ∈ collar F R := hxb
  rw [collar_eq_tube F ν R] at hxc
  obtain ⟨⟨p,n⟩,⟨_,hn⟩,hpn⟩ := hxc
  have hnabs : infDist x (range F.boundaryMap) = |n| := by
    rw [← hpn]
    exact tube_infDist F ν tube p n (abs_lt.mpr hn)
  by_cases hbig : 3*a/4 ≤ |n|
  · have hhigh : |n| ≤ 2*a := by rw [← hnabs]; linarith
    have c1 := ReverseArmClip.cap_clip_normal_component F ν tube p hqu_mem ha h8 hbig hhigh
      (by rw [hpn, hqu_d]; linarith)
    have c2 := ReverseArmClip.cap_clip_normal_component F ν tube p hqb_mem ha h8 hbig hhigh
      (by rw [hpn, hqb_d]; linarith)
    rw [hpn] at c1 c2
    refine ⟨if 0 ≤ n then ν.map p else -ν.map p,?_,fun _ => ?_,fun _ => ?_⟩
    · split_ifs
      · exact le_of_eq (ν.norm_one p)
      · rw [norm_neg]
        exact le_of_eq (ν.norm_one p)
    · rw [hDU]
      linarith
    · rw [hDV]
      linarith
  · have hsmall : |n| < 3*a/4 := not_le.mp hbig
    have hV : patchWall (range F.boundaryMap) a x < -(7/16*a^2) := by
      unfold patchWall
      rw [hnabs]
      nlinarith [abs_nonneg n]
    have ha2 : 0 < a^2 := by positivity
    have hU : -(η/2) ≤ patchWall (F.upperPatch i) (3/2*a) x := by
      rcases le_max_iff.mp (by linarith : -(η/2) ≤ max (patchWall (F.upperPatch i) (3/2*a) x)
        (patchWall (range F.boundaryMap) a x)) with h | h
      · exact h
      · linarith
    have hsq : (a/4)^2 ≤ infDist x (F.upperPatch i)^2 := by
      have hU' : -(η/2) ≤ infDist x (F.upperPatch i)^2 - (3/2*a)^2 := hU
      nlinarith
    have hdpos : a/4 ≤ infDist x (F.upperPatch i) :=
      (sq_le_sq₀ (by positivity) infDist_nonneg).mp hsq
    have hD0 : 0 < dist x qu := by rw [hqu_d]; linarith
    refine ⟨(dist x qu)⁻¹ • (x - qu),?_,fun _ => ?_,fun h => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD0), ← dist_eq_norm,
        inv_mul_cancel₀ hD0.ne']
    · rw [hDU, real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm]
      have e : 2*((dist x qu)⁻¹ * dist x qu^2) = 2*dist x qu := by
        field_simp
      rw [e, hqu_d]
      linarith
    · exfalso
      linarith

/-- Uniform reach of the rounded metric level, with no ascent hypothesis. -/
theorem metricLevel_reach_uniform {R a η : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ha : 0 < a) (h8 : 8*a ≤ R) (hη : 0 < η)
    (hηa : η ≤ a^2/128) :
    InjOn (fun p : Ambient d × ℝ => p.1 + p.2 • normal (metricLevel F i η a (3/2*a)) p.1)
      ({x | metricLevel F i η a (3/2*a) x = 0} ×ˢ
        Ioo (-(a/(8*(2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η))))
          (a/(8*(2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η)))) := by
  have hC := smoothMaximumDerivativeConstant.coe_nonneg
  have hK : 2 ≤ 2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η := by
    have : 0 ≤ 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η := by positivity
    linarith
  set K := 2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η with hKdef
  have hK0 : 0 < K := by linarith
  have e1 : 2*(a/(8*K)) = a/(4*K) := by field_simp; ring
  have e2 : 2*(a/(8*K))*K = a/4 := by field_simp; ring
  apply metricLevel_reach F i htame hΓ ha h8 (by positivity) (by linarith) hη
    (by positivity : 0 < a/2) (by positivity)
  · rw [e1, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [e2]
    linarith
  · exact metricLevel_ascent F i htame hΓ ha h8 hη hηa

/-- The zero sublevel of the rounded metric level lies between the sharp
holes of wall radii `sqrt(c^2 - 3η/2)` and `c`. -/
theorem metricLevel_sandwich {a c η : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hη : 0 < η)
    (hηc : 3/2*η ≤ c^2) :
    MetricSandwich F (EuclideanSpace.single i (1:ℝ)) a (Real.sqrt (c^2 - 3/2*η)) c
      {x | metricLevel F i η a c x ≤ 0} := by
  have h := roundedMax_sandwich F (EuclideanSpace.single i (1:ℝ)) hη hc hηc
    (V := patchWall (range F.boundaryMap) a)
    (slab_eq_sublevel F (EuclideanSpace.single i (1:ℝ)) (norm_pole i) ha).symm
  rw [nearPatch_pole] at h
  exact h

end ExtendibilityPaper.SectionNine.ReverseArmMetricLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_ascent,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_reach_uniform,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_sandwich] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_reach_uniform
