import ExtendibilityPaper.Geometry.SmoothHoledBall
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The actual normals and curvature of a smooth holed ball

The two boundary components are separated in the literal zero level.
The product defining function gives the inward-facing hole normal and the
outward radial sphere normal. Their actual derivatives transfer curvature.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter NormedSpace
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The inner component has the opposite orientation to the hole boundary. -/
theorem normal_inner {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {w L : ℝ} {c z : E} (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L)
    (hz : g z = w) :
    SmoothLevel.normal (definingFunction g w c L) z = -SmoothLevel.normal g z := by
  have hb : ‖z-c‖ < L := by simpa only [mem_ball,dist_eq_norm] using hhole hz.le
  have hq : ‖z-c‖^2-L^2 < 0 := by nlinarith [norm_nonneg (z-c)]
  have hd : SmoothLevel.scalarGradient (definingFunction g w c L) z =
      (‖z-c‖^2-L^2) • SmoothLevel.scalarGradient g z := by
    simp only [SmoothLevel.scalarGradient,fderiv_definingFunction hg,hz,sub_self,
      zero_smul,zero_add,map_smul]
  simpa only [SmoothLevel.normal,hd,NormedSpace.normalize] using
    normalize_smul_of_neg hq (SmoothLevel.scalarGradient g z)

/-- The outer component has the literal outward unit radial normal. -/
theorem normal_outer {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {w L : ℝ} {c z : E} (_hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L)
    (hz : z ∈ sphere c L) :
    SmoothLevel.normal (definingFunction g w c L) z = L⁻¹ • (z-c) := by
  have hn : ‖z-c‖ = L := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hgw : w < g z := by
    by_contra h
    have hb : dist z c < L := hhole (le_of_not_gt h)
    exact (ne_of_lt hb) hz
  have hd : SmoothLevel.scalarGradient (definingFunction g w c L) z =
      ((g z-w)*2) • (z-c) := by
    apply (InnerProductSpace.toDual ℝ E).injective
    simp only [SmoothLevel.scalarGradient,LinearIsometryEquiv.apply_symm_apply,
      map_smul,fderiv_definingFunction hg,hn,sub_self,
      zero_smul,add_zero,smul_smul]
    rfl
  have hpos : 0 < (g z-w)*2 := mul_pos (sub_pos.mpr hgw) (by norm_num)
  simpa only [SmoothLevel.normal,hd,NormedSpace.normalize,hn] using
    normalize_smul_of_pos hpos (z-c)

section Euclidean
variable {d : ℕ} [NeZero d] {g : Ambient d → ℝ} {w L : ℝ} {c : Ambient d}
variable (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
  (hhole : {z | g z ≤ w} ⊆ ball c L)
  (hreg : ∀ z : {z : Ambient d | g z = w}, 0 < ‖fderiv ℝ g z.val‖)

/-- The smooth unit normal is the actual normalized gradient of the product. -/
def unitNormal :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (immersedRegion hg hL hhole hreg).UnitNormal := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  exact {
    map := SmoothLevel.levelNormalMap (contDiff_definingFunction hg w c L)
      (norm_fderiv_pos_zero hg hL hhole hreg)
    norm_one := fun z => SmoothLevel.norm_normal _ (norm_fderiv_pos_zero hg hL hhole hreg z)
    orthogonal := SmoothLevel.level_normal_orthogonal (contDiff_definingFunction hg w c L)
      (norm_fderiv_pos_zero hg hL hhole hreg) }

include hL hhole in
omit [NeZero d] in
/-- Near an inner boundary point the other component is excluded by the outer radius. -/
theorem eventually_inner (z : Boundary g w c L) (hz : g z.val = w) :
    ∀ᶠ y : Boundary g w c L in 𝓝 z, g y.val = w := by
  have hb : ‖z.val-c‖ < L := by simpa only [mem_ball,dist_eq_norm] using hhole hz.le
  have hc : Continuous (fun y : Boundary g w c L => ‖y.val-c‖) :=
    (continuous_subtype_val.sub continuous_const).norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hb)] with y hy
  have he : y.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact y.property
  rcases he with he | he
  · exact he
  · have hn : ‖y.val-c‖ = L := by simpa only [mem_sphere,dist_eq_norm] using he
    exact (ne_of_lt hy hn).elim

include hg hL hhole in
omit [NeZero d] in
/-- Near an outer boundary point the other component is excluded by the hole value. -/
theorem eventually_outer (z : Boundary g w c L) (hz : z.val ∈ sphere c L) :
    ∀ᶠ y : Boundary g w c L in 𝓝 z, y.val ∈ sphere c L := by
  have hgw : w < g z.val := by
    by_contra h
    have hb : dist z.val c < L := hhole (le_of_not_gt h)
    exact (ne_of_lt hb) hz
  have hc : Continuous (fun y : Boundary g w c L => g y.val) :=
    hg.continuous.comp continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hgw)] with y hy
  have he : y.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact y.property
  rcases he with he | he
  · exact (ne_of_gt hy he).elim
  · exact he

/-- The inner normal derivative is the negative derivative of the hole normal
composed with the actual inclusion tangent. -/
theorem unitNormal_derivative_inner (z : Boundary g w c L) (hz : g z.val = w) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (unitNormal hg hL hhole hreg).derivative z =
      (-(fderiv ℝ (SmoothLevel.normal g) z.val)).comp
        ((immersedRegion hg hL hhole hreg).boundaryDerivative z) := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let := boundary_isManifold hg hL hhole hreg
  have hi := ((SmoothLevel.contMDiff_level_coe (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)).mdifferentiableAt (x := z) (by simp)).hasMFDerivAt
  have hn := ((SmoothLevel.contDiffAt_normal hg (hreg ⟨z.val,hz⟩)).differentiableAt
    (by simp)).hasFDerivAt.neg
  have hc := hn.hasMFDerivAt.comp z hi
  have he : (fun y => (unitNormal hg hL hhole hreg).map y) =ᶠ[𝓝 z]
      (fun y : Boundary g w c L => -SmoothLevel.normal g y.val) := by
    filter_upwards [eventually_inner hL hhole z hz] with y hy
    exact normal_inner hg hL hhole hy
  exact (hc.congr_of_eventuallyEq_abuse he).mfderiv

/-- The outer normal derivative is the ambient inclusion derivative divided by L. -/
theorem unitNormal_derivative_outer (z : Boundary g w c L) (hz : z.val ∈ sphere c L) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (unitNormal hg hL hhole hreg).derivative z =
      L⁻¹ • (immersedRegion hg hL hhole hreg).boundaryDerivative z := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  let := boundary_isManifold hg hL hhole hreg
  have hi := ((SmoothLevel.contMDiff_level_coe (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)).mdifferentiableAt (x := z) (by simp)).hasMFDerivAt
  have hn := ((hasFDerivAt_id (𝕜 := ℝ) z.val).sub_const c).const_smul L⁻¹
  have hc := hn.hasMFDerivAt.comp z hi
  have he : (fun y => (unitNormal hg hL hhole hreg).map y) =ᶠ[𝓝 z]
      (fun y : Boundary g w c L => L⁻¹ • (y.val-c)) := by
    filter_upwards [eventually_outer hg hL hhole z hz] with y hy
    exact normal_outer hg hL hhole hy
  trans ((L⁻¹ • ContinuousLinearMap.id ℝ (Ambient d)).comp
    ((immersedRegion hg hL hhole hreg).boundaryDerivative z))
  · exact (hc.congr_of_eventuallyEq_abuse he).mfderiv
  · ext v
    rfl


/-- Every inner inclusion tangent lies in the derivative kernel of the
original hole defining function. -/
theorem boundaryDerivative_inner_kernel (z : Boundary g w c L) (hz : g z.val = w) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    ∀ v : TangentSpace (𝓡 (d-1)) z,
      fderiv ℝ g z.val ((immersedRegion hg hL hhole hreg).boundaryDerivative z v) = 0 := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  have hb : ‖z.val-c‖ < L := by simpa only [mem_ball,dist_eq_norm] using hhole hz.le
  have hq : ‖z.val-c‖^2-L^2 < 0 := by nlinarith [norm_nonneg (z.val-c)]
  intro v
  have hk := SmoothLevel.level_coe_derivative_kernel (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg) z v
  rw [fderiv_definingFunction hg,hz,sub_self,zero_smul,zero_add,
    smul_apply,smul_eq_mul] at hk
  exact (mul_eq_zero.mp hk).resolve_left hq.ne

/-- A shape bound on actual hole tangents transfers to the holed region;
the outer sphere contributes its exact radius L. -/
theorem curvatureBound {r : ℝ} (_hr : 0 ≤ r) (hrL : r ≤ L)
    (hshape : ∀ z : Ambient d, g z = w → ∀ v : Ambient d,
      fderiv ℝ g z v = 0 → r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤ ‖v‖) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (immersedRegion hg hL hhole hreg).CurvatureBound (unitNormal hg hL hhole hreg) r := by
  let := sourceChartedSpace hg hL hhole hreg
  let := boundaryChartedSpace hg hL hhole hreg
  intro z v
  have hz : z.val ∈ {z | g z = w} ∪ sphere c L := by
    rw [← zero_level_eq hL]
    exact z.property
  rcases hz with hz | hz
  · rw [unitNormal_derivative_inner hg hL hhole hreg z hz,
      ContinuousLinearMap.comp_apply,neg_apply,norm_neg]
    exact hshape z.val hz _ (boundaryDerivative_inner_kernel hg hL hhole hreg z hz v)
  · rw [unitNormal_derivative_outer hg hL hhole hreg z hz,
      smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    have hfactor : r * L⁻¹ ≤ 1 := (mul_inv_le_iff₀ hL).mpr (by simpa using hrL)
    calc
      r * (L⁻¹ * ‖(immersedRegion hg hL hhole hreg).boundaryDerivative z v‖) =
          (r * L⁻¹) * ‖(immersedRegion hg hL hhole hreg).boundaryDerivative z v‖ := by ring
      _ ≤ 1 * ‖(immersedRegion hg hL hhole hreg).boundaryDerivative z v‖ :=
        mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      _ = _ := one_mul _

/-- The common ambient normal-derivative estimate is a sufficient, proved
specialization of the tangent shape condition. -/
theorem curvatureBound_of_normal_fderiv_bound {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ L)
    (hshape : ∀ z : Ambient d, g z = w → r * ‖fderiv ℝ (SmoothLevel.normal g) z‖ ≤ 1) :
    letI := sourceChartedSpace hg hL hhole hreg
    letI := boundaryChartedSpace hg hL hhole hreg
    (immersedRegion hg hL hhole hreg).CurvatureBound (unitNormal hg hL hhole hreg) r := by
  apply curvatureBound hg hL hhole hreg hr hrL
  intro z hz v _
  calc
    r * ‖fderiv ℝ (SmoothLevel.normal g) z v‖ ≤
        r * (‖fderiv ℝ (SmoothLevel.normal g) z‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((fderiv ℝ (SmoothLevel.normal g) z).le_opNorm v) hr
    _ = (r * ‖fderiv ℝ (SmoothLevel.normal g) z‖) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hshape z hz) (norm_nonneg _)
    _ = ‖v‖ := one_mul _

end Euclidean
end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.normal_inner,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.normal_outer,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.unitNormal,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.eventually_inner,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.eventually_outer,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.unitNormal_derivative_inner,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.unitNormal_derivative_outer,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.boundaryDerivative_inner_kernel,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.curvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.curvatureBound_of_normal_fderiv_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
