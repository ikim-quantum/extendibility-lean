import ExtendibilityPaper.SectionNine.MergingPhysicalNormalCollar
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceCurvature

/-! Pointwise curvature estimates on the two types of rounded rim and
the parallel spherical face of the physical tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem normal_derivative_of_centered_bound {f : Ambient d → ℝ} {x} {K m : ℝ}
    (smooth : ContinuousAt (fderiv ℝ f) x) (reg : m ≤ ‖fderiv ℝ f x‖) (hm : 0<m)
    (hK : 0≤K) (varies : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ K*‖z-x‖) :
    ‖fderiv ℝ (SmoothLevel.normal f) x‖ ≤ 4*K/m := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  have near := smooth.norm.eventually (Ioi_mem_nhds (show m/2 < ‖fderiv ℝ f x‖ by linarith))
  filter_upwards [near,varies] with z hz h
  have hz' : m/2 ≤ ‖SmoothLevel.scalarGradient f z‖ := by rw [SmoothLevel.norm_scalarGradient]; exact le_of_lt hz
  have hx : m/2 ≤ ‖SmoothLevel.scalarGradient f x‖ := by rw [SmoothLevel.norm_scalarGradient]; linarith
  have v := NearestPoint.norm_normalized_sub_le_two_div (half_pos hm) hz' hx
  have normeq : ‖SmoothLevel.scalarGradient f z-SmoothLevel.scalarGradient f x‖=‖fderiv ℝ f z-fderiv ℝ f x‖ := by
    simp only [SmoothLevel.scalarGradient,← map_sub,LinearIsometryEquiv.norm_map]
  calc
    _ ≤ (2/(m/2))*‖SmoothLevel.scalarGradient f z-SmoothLevel.scalarGradient f x‖ := v
    _ ≤ (2/(m/2))*(K*‖z-x‖) := by rw [normeq]; exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem scaled_rim_curvature {a c D : ℝ} (ha : 0<a) (hc : 0<c) (cap : c≤1/32)
    (h : D ≤ 4*(64/(c*a)+3/a)/(1/3)) : c*a/1000*D ≤ 1 := by
  calc
    _ ≤ c*a/1000*(4*(64/(c*a)+3/a)/(1/3)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (768+36*c)/1000 := by field_simp; ring
    _ ≤ 1 := by linarith

variable (F : SmoothDiskEmbedding d) (i : Fin d) (ν : F.toImmersedRegion.UnitNormal)
    {s b c : ℝ} (hs : 0<s) (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "rimSet" => fun j => F.boundaryMap '' rim i j

theorem reentrant_normal_derivative (H : TubeData F i ν s b c) (hc : c≤1/64) (j : Bool) {x}
    (fr : x∈reentrantTrenchPatch F outN outTube (rimSet j) b c) :
    c*b/1000*‖fderiv ℝ (SmoothLevel.normal (reentrantTrench F outN outTube (rimSet j) b c)) x‖ ≤ 1 := by
  let U := thickening s (rimSet j)
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have rimNE := physical_rim_nonempty F i H.dim j
  have hit := mem_rim_tube_of_near F i ν H fr.2
  have height : ContDiffOn ℝ ∞ (F.signedNormalHeight outN outTube) U := fun z hz =>
    (F.contDiffAt_signedNormalHeight _ _ curv (thickening_subset_of_subset s (image_subset_range _ _) hz)).contDiffWithinAt
  have top : ContDiffOn ℝ ∞ (seamTop F outN outTube b) U := height.sub contDiffOn_const
  have wall : ContDiffOn ℝ ∞ (seamWall F outN outTube (rimSet j) b) U :=
    (contDiffOn_const.sub (contDiffOn_trenchFunction_rim F outN outTube i j curv hs (H.reach j) b)).div_const b
  have smooth : ContDiffOn ℝ ∞ (reentrantTrench F outN outTube (rimSet j) b c) U :=
    (contDiff_smoothMin _).comp_contDiffOn (top.neg.prodMk wall)
  apply scaled_rim_curvature H.hb H.hc0 H.hc1
  apply normal_derivative_of_centered_bound (((smooth _ hit).contDiffAt (isOpen_thickening.mem_nhds hit)).fderiv_right (m:=0) (by simp)).continuousAt
    (reentrant_trench_gradient F outN outTube (isCompact_rimImage F i j) rimNE (image_subset_range _ _) (H.reach j) curv H.hb H.hbs H.hc0 hc fr) (by norm_num)
    (by have := H.hb; have := H.hc0; positivity)
  filter_upwards [closedBall_mem_nhds x (show 0<b/16 by linarith [H.hb])] with z hz
  exact (reentrantTrench_fderiv_segment_bound F outN outTube (isCompact_rimImage F i j) rimNE
    (image_subset_range _ _) (H.reach j) curv H.hb H.hbs H.hc0 fr.2 (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    z (right_mem_segment ℝ x z)).2.2

theorem convex_rim_normal_derivative (H : TubeData F i ν s b c) (j : Bool) {x}
    (fr : x∈roundedTrenchPatch F outN outTube (rimSet j) b c) :
    c*b/1000*‖fderiv ℝ (SmoothLevel.normal (roundedTrench F outN outTube (rimSet j) b c)) x‖ ≤ 1 := by
  have curv := F.outwardNormal_curvatureBound ν hs tube H.curv
  have rimNE := physical_rim_nonempty F i H.dim j
  have hit := mem_rim_tube_of_near F i ν H fr.2
  have smooth := contDiffOn_roundedTrench_rim F outN outTube i j curv hs (H.reach j) b c
  apply scaled_rim_curvature H.hb H.hc0 H.hc1
  apply normal_derivative_of_centered_bound (((smooth _ hit).contDiffAt (isOpen_thickening.mem_nhds hit)).fderiv_right (m:=0) (by simp)).continuousAt
    (rounded_trench_gradient F outN outTube (isCompact_rimImage F i j) rimNE (image_subset_range _ _) (H.reach j) curv H.hb H.hbs H.hc0 H.hc1 fr) (by norm_num)
    (by have := H.hb; have := H.hc0; positivity)
  filter_upwards [closedBall_mem_nhds x (show 0<b/16 by linarith [H.hb])] with z hz
  exact (roundedTrench_fderiv_segment_bound F outN outTube (isCompact_rimImage F i j) rimNE
    (image_subset_range _ _) (H.reach j) curv H.hb H.hbs H.hc0 fr.2 (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    z (right_mem_segment ℝ x z)).2

include hs in
/-- Parallel levels use the gradient of the actual signed distance, which
already has unit norm throughout the tube. -/
theorem signed_normal_derivative (curv : F.toImmersedRegion.CurvatureBound ν s) {x : Ambient d}
    (hx : x∈thickening s (range F.boundaryMap)) (height : |F.signedNormalHeight ν tube x|≤s/2)
    (k : ℝ) :
    ‖fderiv ℝ (SmoothLevel.normal (fun z => F.signedNormalHeight ν tube z-k)) x‖ ≤ 2/s ∧
    ‖fderiv ℝ (SmoothLevel.normal (fun z => -F.signedNormalHeight ν tube z)) x‖ ≤ 2/s := by
  let f := F.signedNormalHeight ν tube
  have smooth z (hz : z∈thickening s (range F.boundaryMap)) : DifferentiableAt ℝ f z :=
    (F.contDiffAt_signedNormalHeight ν tube curv hz).differentiableAt (by simp)
  have val z (hz : z∈thickening s (range F.boundaryMap)) : ‖SmoothLevel.scalarGradient f z‖=1 := by
    rw [SmoothLevel.norm_scalarGradient]; exact F.norm_fderiv_signedNormalHeight ν tube curv hz
  have bound := F.norm_fderiv_scalarGradient_signedNormalHeight_le_two_div ν tube curv hs hx height
  have eq : SmoothLevel.normal (fun z => f z-k) =ᶠ[𝓝 x] SmoothLevel.scalarGradient f := by
    filter_upwards [isOpen_thickening.mem_nhds hx] with z hz
    have de := ((smooth z hz).hasFDerivAt.sub_const k).fderiv
    have same : SmoothLevel.scalarGradient (fun z => f z-k) z=SmoothLevel.scalarGradient f z :=
      congrArg (InnerProductSpace.toDual ℝ (Ambient d)).symm de
    rw [SmoothLevel.normal,same,val _ hz,inv_one,one_smul]
  have negEq : SmoothLevel.normal (fun z => -f z) =ᶠ[𝓝 x] (-SmoothLevel.scalarGradient f) := by
    filter_upwards [isOpen_thickening.mem_nhds hx] with z hz
    have de := ((smooth z hz).hasFDerivAt.neg).fderiv
    have same : SmoothLevel.scalarGradient (fun z => -f z) z= -SmoothLevel.scalarGradient f z := by
      change (InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ (-f) z)=_
      rw [de,map_neg]; rfl
    rw [SmoothLevel.normal,same,norm_neg,val _ hz,inv_one,one_smul]; rfl
  constructor
  · exact (eq.fderiv_eq (𝕜:=ℝ)) ▸ bound
  · change ‖fderiv ℝ (SmoothLevel.normal (fun z => -f z)) x‖ ≤ _
    rw [negEq.fderiv_eq,fderiv_neg,norm_neg]
    exact bound

theorem tube_normal_derivative (H : TubeData F i ν s b c) {G : Ambient d → ℝ}
    (germ : G =ᶠ[𝓝ˢ (frontier (roundedTubeBody F i ν hs tube b c))] wholeTrench F i ν hs tube b c)
    {x} (fr : x∈frontier (roundedTubeBody F i ν hs tube b c)) :
    c*b/1000*‖fderiv ℝ (SmoothLevel.normal G) x‖ ≤ 1 := by
  have hg := wholeTrench_germ F i ν hs tube germ fr
  have front := fr
  rw [frontier_roundedTubeBody F i ν hs tube H] at front
  rcases near_or_far F i H.hb x with ⟨j,hj⟩|far
  · have eq := wholeTrench_eventuallyEq_near F i ν hs tube H hj
    rw [SmoothLevel.fderiv_normal_eq_of_eventuallyEq (hg.trans eq)]
    exact convex_rim_normal_derivative F i ν hs tube H j ⟨eq.self_of_nhds.symm.trans front.2,hj⟩
  · have eq := wholeTrench_eventuallyEq_top F i ν hs tube H far
    rw [SmoothLevel.fderiv_normal_eq_of_eventuallyEq (hg.trans eq)]
    have hzero := eq.self_of_nhds.symm.trans front.2
    change F.signedNormalHeight outN outTube x-b/2=0 at hzero
    have ht : |F.signedNormalHeight outN outTube x|≤s/2 := by
      rw [show F.signedNormalHeight outN outTube x=b/2 by linarith,abs_of_nonneg (by linarith [H.hb])]; linarith [H.hbs]
    have estimate := (signed_normal_derivative F outN hs outTube (F.outwardNormal_curvatureBound ν hs tube H.curv) front.1 ht (b/2)).1
    have cb : 0 ≤ c*b/1000 := by have := H.hb; have := H.hc0; positivity
    apply (mul_le_mul_of_nonneg_left estimate cb).trans
    rw [← mul_div_assoc,div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right H.hc1 H.hb.le,H.hbs]

end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.convex_rim_normal_derivative
