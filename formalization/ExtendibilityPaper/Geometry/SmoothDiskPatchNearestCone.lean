import ExtendibilityPaper.Geometry.SmoothDiskPatchConormal
import ExtendibilityPaper.Geometry.ClosedBallNearestCone

/-!
# Necessity of the actual smooth patch normal cone

A nearest residual to the literal closed-disk image is an arbitrary
hypersurface-normal component plus a nonnegative outward conormal component
at the rim. In the patch interior its conormal component vanishes. These are
consequences of nearest-point minimality; no tube membership or reach is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
include hc hR

/-- The transported radial covector has exactly the expected adjoint readout. -/
theorem adjoint_patchConormalRaw (v : normalHyperplane n) :
    (fderiv ℝ (F.stereographicBoundaryParam n hn) v).adjoint
      (F.patchConormalRaw normal n hn v) = v := by
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact F.patchConormalRaw_pairing normal n hn hc hR v u

/-- The orthogonal complement of the actual chart tangent image is the
hypersurface normal line, proved using its full derivative equivalence. -/
theorem eq_smul_stereographicNormal_of_annihilates_tangent
    (v : normalHyperplane n) {w : Ambient d}
    (hw : ∀ u : normalHyperplane n,
      ⟪w,fderiv ℝ (F.stereographicBoundaryParam n hn) v u⟫_ℝ = 0) :
    ∃ t : ℝ, w = t • F.stereographicNormal normal n hn v := by
  let A := fderiv ℝ (F.stereographicBoundaryParam n hn) v
  let N := F.stereographicNormal normal n hn v
  let e := F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR)
  let u := e.symm w
  have he : A u.1 + u.2 • N = w := by
    have hh := F.stereographicNormalDerivativeEquiv_zero_apply normal n hn hc hR v u
    change e u = A u.1 + u.2 • N at hh
    exact hh.symm.trans (e.apply_symm_apply w)
  have htan : ⟪N,A u.1⟫_ℝ = 0 :=
    (F.stereographicNormal_derivative_control normal n hn hc v).1 u.1
  have horth := hw u.1
  change ⟪w,A u.1⟫_ℝ = 0 at horth
  rw [← he,inner_add_left,real_inner_smul_left,htan,mul_zero,add_zero,
    real_inner_self_eq_norm_sq] at horth
  have hzero : A u.1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (A u.1)])
  refine ⟨u.2,?_⟩
  simpa only [hzero,zero_add] using he.symm

/-- The adjoint cone condition yields the actual physical normal/conormal decomposition. -/
theorem eq_normal_add_rawConormal_of_adjoint (v : normalHyperplane n) {w : Ambient d} {c : ℝ}
    (hw : (fderiv ℝ (F.stereographicBoundaryParam n hn) v).adjoint w = c • v) :
    ∃ t : ℝ, w = t • F.stereographicNormal normal n hn v + c • F.patchConormalRaw normal n hn v := by
  have horth : ∀ u : normalHyperplane n,
      ⟪w-c • F.patchConormalRaw normal n hn v,
        fderiv ℝ (F.stereographicBoundaryParam n hn) v u⟫_ℝ = 0 := by
    intro u
    rw [inner_sub_left,real_inner_smul_left,F.patchConormalRaw_pairing normal n hn hc hR]
    rw [← ContinuousLinearMap.adjoint_inner_left,hw,real_inner_smul_left,sub_self]
  obtain ⟨t,ht⟩ := F.eq_smul_stereographicNormal_of_annihilates_tangent normal n hn hc hR v horth
  refine ⟨t,?_⟩
  exact sub_eq_iff_eq_add.mp ht

/-- Actual nearest-point minimality supplies a nonnegative conormal
coefficient and complementary slackness in the source disk. -/
theorem nearest_patch_residual_raw_cone {v : normalHyperplane n} {z : Ambient d}
    (hv : ‖v‖ ≤ 1)
    (hmin : ∀ y ∈ F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1,
      dist z (F.stereographicBoundaryParam n hn v) ≤ dist z y) :
    ∃ t c : ℝ, 0 ≤ c ∧
      z-F.stereographicBoundaryParam n hn v =
        t • F.stereographicNormal normal n hn v + c • F.patchConormalRaw normal n hn v ∧
      c*(1-‖v‖) = 0 := by
  obtain ⟨c,hc0,hcA,hcomp⟩ := nearest_image_closedBall_fderiv_adjoint_cone
    (mem_closedBall_zero_iff.mpr hv)
    ((F.contDiff_stereographicBoundaryParam n hn).differentiable (by simp) v) hmin
  obtain ⟨t,ht⟩ := F.eq_normal_add_rawConormal_of_adjoint normal n hn hc hR v hcA
  exact ⟨t,c,hc0,ht,hcomp⟩

/-- At an interior minimizing parameter, every actual nearest residual is
purely normal to the hypersurface. This includes the zero-dimensional disk. -/
theorem nearest_patch_residual_interior {v : normalHyperplane n} {z : Ambient d}
    (hv : ‖v‖ < 1)
    (hmin : ∀ y ∈ F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1,
      dist z (F.stereographicBoundaryParam n hn v) ≤ dist z y) :
    ∃ t : ℝ, z-F.stereographicBoundaryParam n hn v = t • F.stereographicNormal normal n hn v ∧
      ‖z-F.stereographicBoundaryParam n hn v‖^2 = t^2 := by
  obtain ⟨t,c,hc0,ht,hcomp⟩ := F.nearest_patch_residual_raw_cone normal n hn hc hR hv.le hmin
  have hcZ : c = 0 := (mul_eq_zero.mp hcomp).resolve_right (sub_pos.mpr hv).ne'
  have he : z-F.stereographicBoundaryParam n hn v = t • F.stereographicNormal normal n hn v := by
    simpa only [hcZ,zero_smul,add_zero] using ht
  refine ⟨t,he,?_⟩
  rw [he,norm_smul,F.norm_stereographicNormal normal n hn,mul_one,Real.norm_eq_abs,sq_abs]

/-- The actual unit normal and unit conormal are an orthonormal pair on the
rim, giving the exact Euclidean norm formula for every cone vector. -/
theorem norm_patchNormalCone_sq {v : normalHyperplane n} (hv : v ≠ 0) (t s : ℝ) :
    ‖t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v‖^2 =
      t^2+s^2 := by
  have horth : ⟪F.stereographicNormal normal n hn v,F.patchConormal normal n hn v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact F.patchConormal_orthogonal normal n hn hc hR v
  rw [norm_add_sq_real,real_inner_smul_left,inner_smul_right,horth,mul_zero,mul_zero,
    mul_zero,add_zero,norm_smul,norm_smul,F.norm_stereographicNormal normal n hn,
    F.norm_patchConormal normal n hn hc hR hv,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs]

/-- Every nearest residual at the actual patch rim has the exact outward
normal-cone form and the corresponding Pythagorean norm identity. -/
theorem nearest_patch_residual_rim {v : normalHyperplane n} {z : Ambient d}
    (hv : ‖v‖ = 1)
    (hmin : ∀ y ∈ F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1,
      dist z (F.stereographicBoundaryParam n hn v) ≤ dist z y) :
    ∃ t s : ℝ, 0 ≤ s ∧
      z-F.stereographicBoundaryParam n hn v =
        t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v ∧
      ‖z-F.stereographicBoundaryParam n hn v‖^2 = t^2+s^2 := by
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  obtain ⟨t,c,hc0,ht,_⟩ := F.nearest_patch_residual_raw_cone normal n hn hc hR hv.le hmin
  let s := c*‖F.patchConormalRaw normal n hn v‖
  have hq : ‖F.patchConormalRaw normal n hn v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (F.patchConormalRaw_ne_zero normal n hn hc hR hv0)
  have he : s • F.patchConormal normal n hn v = c • F.patchConormalRaw normal n hn v := by
    rw [patchConormal,smul_smul]
    dsimp only [s]
    rw [mul_assoc,mul_inv_cancel₀ hq,mul_one]
  refine ⟨t,s,mul_nonneg hc0 (norm_nonneg _),ht.trans ?_,?_⟩
  · rw [he]
  · rw [ht,← he]
    exact F.norm_patchNormalCone_sq normal n hn hc hR hv0 t s

/-- Uniform form for the actual capped-disk model, with complementary
slackness covering rim and interior, including the source origin. -/
theorem nearest_patch_residual_cone {v : normalHyperplane n} {z : Ambient d}
    (hv : ‖v‖ ≤ 1)
    (hmin : ∀ y ∈ F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1,
      dist z (F.stereographicBoundaryParam n hn v) ≤ dist z y) :
    ∃ t s : ℝ, 0 ≤ s ∧ s*(1-‖v‖) = 0 ∧
      z-F.stereographicBoundaryParam n hn v =
        t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v ∧
      ‖z-F.stereographicBoundaryParam n hn v‖^2 = t^2+s^2 := by
  rcases lt_or_eq_of_le hv with hvlt | hveq
  · obtain ⟨t,ht,hnorm⟩ := F.nearest_patch_residual_interior normal n hn hc hR hvlt hmin
    exact ⟨t,0,le_rfl,by simp,by simpa only [zero_smul,add_zero] using ht,
      by simpa only [zero_pow (by norm_num : 2 ≠ 0),add_zero] using hnorm⟩
  · obtain ⟨t,s,hs,he,hnorm⟩ := F.nearest_patch_residual_rim normal n hn hc hR hveq hmin
    exact ⟨t,s,hs,by rw [hveq]; ring,he,hnorm⟩

/-- The actual physical cone coefficients are unique under complementary
slackness, even at the source origin where the conormal is totalized by zero. -/
theorem patchNormalCone_coefficients_unique (v : normalHyperplane n) {t s u r : ℝ}
    (hs : s*(1-‖v‖) = 0) (hr : r*(1-‖v‖) = 0)
    (he : t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v =
      u • F.stereographicNormal normal n hn v + r • F.patchConormal normal n hn v) :
    t = u ∧ s = r := by
  by_cases hv : v = 0
  · have hs0 : s = 0 := by simpa [hv] using hs
    have hr0 : r = 0 := by simpa [hv] using hr
    rw [hs0,hr0,zero_smul,add_zero,add_zero] at he
    have hpair := congrArg (fun w => ⟪F.stereographicNormal normal n hn v,w⟫_ℝ) he
    simp only [inner_smul_right,real_inner_self_eq_norm_sq,F.norm_stereographicNormal,
      one_pow,mul_one] at hpair
    exact ⟨hpair,hs0.trans hr0.symm⟩
  · have hz : (t-u) • F.stereographicNormal normal n hn v +
        (s-r) • F.patchConormal normal n hn v = 0 := by
      calc
        _ = (t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v) -
          (u • F.stereographicNormal normal n hn v + r • F.patchConormal normal n hn v) := by module
        _ = 0 := sub_eq_zero.mpr he
    have hnorm := F.norm_patchNormalCone_sq normal n hn hc hR hv (t-u) (s-r)
    rw [hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at hnorm
    constructor <;> nlinarith [sq_nonneg (t-u),sq_nonneg (s-r)]

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.adjoint_patchConormalRaw,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eq_smul_stereographicNormal_of_annihilates_tangent,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eq_normal_add_rawConormal_of_adjoint,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.nearest_patch_residual_raw_cone,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.nearest_patch_residual_interior,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_patchNormalCone_sq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.nearest_patch_residual_rim,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.nearest_patch_residual_cone,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchNormalCone_coefficients_unique] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
