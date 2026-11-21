import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity
import ExtendibilityPaper.Geometry.SmoothLevelNormal

/-!
# Uniform curvature bounds for the actual signed boundary distance

The bound is intrinsic to the physical normal tube: the derivative of the
signed-height differential has norm at most `1 / (R - |height|)`. In particular
it is at most `2 / R` throughout the closed half-radius band. The estimate does
not contain the derivative norm of any source parametrization.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry

section LinearEstimate
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Curvature controls the normal variation by the full physical joint
normal-coordinate derivative, including arbitrary vertical increments. -/
theorem normal_variation_le_joint_derivative (A B : V →L[ℝ] E) (n : E)
    (hAtan : ∀ v, ⟪n,A v⟫_ℝ = 0) (hBtan : ∀ v, ⟪n,B v⟫_ℝ = 0)
    {R : ℝ} (hc : ∀ v, R * ‖B v‖ ≤ ‖A v‖) (t : ℝ) (u : V × ℝ) :
    (R - |t|) * ‖B u.1‖ ≤ ‖jointNormalDerivative A B n t u‖ := by
  have horth : ⟪A u.1 + t • B u.1,u.2 • n⟫_ℝ = 0 := by
    rw [inner_smul_right,real_inner_comm,inner_add_right,inner_smul_right,
      hAtan,hBtan]
    ring
  have hsq := norm_add_sq_real (A u.1 + t • B u.1) (u.2 • n)
  rw [horth] at hsq
  have hl : ‖A u.1 + t • B u.1‖ ≤ ‖jointNormalDerivative A B n t u‖ := by
    change ‖A u.1 + t • B u.1‖ ≤ ‖A u.1 + t • B u.1 + u.2 • n‖
    nlinarith [norm_nonneg (A u.1 + t • B u.1),
      norm_nonneg (A u.1 + t • B u.1 + u.2 • n),sq_nonneg ‖u.2 • n‖]
  have htri := norm_sub_le (A u.1 + t • B u.1) (t • B u.1)
  simp only [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at htri
  nlinarith [hc u.1]

end LinearEstimate

namespace SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- The differential field itself is smooth throughout the physical tube. -/
theorem contDiffAt_fderiv_signedNormalHeight
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ContDiffAt ℝ ∞ (fderiv ℝ (F.signedNormalHeight normal hTube)) z :=
  (F.contDiffAt_signedNormalHeight normal hTube hc hz).fderiv_right (by simp)

/-- Differentiating the actual first-derivative formula in a normal chart. -/
theorem fderiv_fderiv_signedNormalHeight_comp_chart
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (n : Ambient d) (hn : ‖n‖ = 1) (p : normalHyperplane n × ℝ) (hp : |p.2| < R) :
    (fderiv ℝ (fderiv ℝ (F.signedNormalHeight normal hTube))
      (F.stereographicNormalMap normal n hn p)).comp
      (fderiv ℝ (F.stereographicNormalMap normal n hn) p) =
    (innerSL ℝ).comp ((fderiv ℝ (F.stereographicNormal normal n hn) p.1).comp
      (ContinuousLinearMap.fst ℝ (normalHyperplane n) ℝ)) := by
  let Φ := F.stereographicNormalMap normal n hn
  have hz : Φ p ∈ thickening R (range F.boundaryMap) :=
    mem_thickening_iff.mpr ⟨F.boundaryMap (inverseStereoSphere n hn p.1),
      ⟨inverseStereoSphere n hn p.1,rfl⟩,
      (F.toImmersedRegion.normalTube_dist normal _ p.2).trans_lt hp⟩
  have hH := (F.contDiffAt_fderiv_signedNormalHeight normal hTube hc hz).differentiableAt (by simp)
  have hΦ := (F.contDiff_stereographicNormalMap normal n hn).differentiable (by simp) p
  have hN := ((F.contDiff_stereographicNormal normal n hn).differentiable (by simp) p.1).hasFDerivAt
  have heq : ((fderiv ℝ (F.signedNormalHeight normal hTube)) ∘ Φ) =ᶠ[𝓝 p]
      (fun q : normalHyperplane n × ℝ => innerSL ℝ (F.stereographicNormal normal n hn q.1)) := by
    have hopen : IsOpen (univ ×ˢ Ioo (-R) R : Set (normalHyperplane n × ℝ)) :=
      isOpen_univ.prod isOpen_Ioo
    filter_upwards [hopen.mem_nhds (show p ∈ univ ×ˢ Ioo (-R) R from
      ⟨trivial,abs_lt.mp hp⟩)] with q hq
    exact (F.hasFDerivAt_signedNormalHeight_normalTube normal hTube hc
      (inverseStereoSphere n hn q.1) q.2 (abs_lt.mpr hq.2)).fderiv
  exact (hH.hasFDerivAt.comp p hΦ.hasFDerivAt).unique
    (((innerSL ℝ).hasFDerivAt.comp p (hN.comp p hasFDerivAt_fst)).congr_of_eventuallyEq heq)

/-- The sharp radius-loss estimate for the actual physical Hessian. -/
theorem norm_fderiv_fderiv_signedNormalHeight_chart_le
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (n : Ambient d) (hn : ‖n‖ = 1) (p : normalHyperplane n × ℝ) (hp : |p.2| < R) :
    ‖fderiv ℝ (fderiv ℝ (F.signedNormalHeight normal hTube))
      (F.stereographicNormalMap normal n hn p)‖ ≤ 1 / (R - |p.2|) := by
  have hpos : 0 < R - |p.2| := sub_pos.mpr hp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  obtain ⟨u,hu⟩ := (F.stereographicNormalDerivativeEquiv normal n hn hc p hp).surjective v
  change fderiv ℝ (F.stereographicNormalMap normal n hn) p u = v at hu
  rw [← hu]
  have hcomp := congrArg (fun D : (normalHyperplane n × ℝ) →L[ℝ] (Ambient d →L[ℝ] ℝ) => D u)
    (F.fderiv_fderiv_signedNormalHeight_comp_chart normal hTube hc n hn p hp)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst'] at hcomp
  rw [hcomp,innerSL_apply_norm]
  have hA := ((F.contDiff_stereographicBoundaryParam n hn).differentiable (by simp) p.1).hasFDerivAt
  have hB := ((F.contDiff_stereographicNormal normal n hn).differentiable (by simp) p.1).hasFDerivAt
  have hD : fderiv ℝ (F.stereographicNormalMap normal n hn) p =
      jointNormalDerivative (fderiv ℝ (F.stereographicBoundaryParam n hn) p.1)
        (fderiv ℝ (F.stereographicNormal normal n hn) p.1)
        (F.stereographicNormal normal n hn p.1) p.2 :=
    (hasFDerivAt_normalOffset hA hB (p := p)).fderiv
  have hb := normal_variation_le_joint_derivative _ _ _
    (F.stereographicNormal_derivative_control normal n hn hc p.1).1
    (unit_derivative_orthogonal hB (F.norm_stereographicNormal normal n hn))
    (F.stereographicNormal_derivative_control normal n hn hc p.1).2 p.2 u
  rw [← hD] at hb
  rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ hpos]
  nlinarith

/-- The Hessian bound at any actual tube point depends only on signed height. -/
theorem norm_fderiv_fderiv_signedNormalHeight_le
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ‖fderiv ℝ (fderiv ℝ (F.signedNormalHeight normal hTube)) z‖ ≤
      1 / (R - |F.signedNormalHeight normal hTube z|) := by
  obtain ⟨n,hn,hzt⟩ := F.exists_signedNormal_chart normal hTube hc hz
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hp := e.map_target hzt
  have hh := F.signedNormalHeight_eq_chart normal hTube hc n hn hzt
  have hb := F.norm_fderiv_fderiv_signedNormalHeight_chart_le normal hTube hc n hn
    (e.symm z) (abs_lt.mpr hp.2)
  have he : F.stereographicNormalMap normal n hn (e.symm z) = z := e.right_inv hzt
  rwa [he,← hh] at hb

/-- Dimension-independent physical curvature control throughout the closed
half-radius band of the actual signed distance. -/
theorem norm_fderiv_fderiv_signedNormalHeight_le_two_div
    (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap))
    (hh : |F.signedNormalHeight normal hTube z| ≤ R / 2) :
    ‖fderiv ℝ (fderiv ℝ (F.signedNormalHeight normal hTube)) z‖ ≤ 2 / R := by
  apply (F.norm_fderiv_fderiv_signedNormalHeight_le normal hTube hc hz).trans
  have hpos : 0 < R - |F.signedNormalHeight normal hTube z| := by linarith
  rw [div_le_div_iff₀ hpos hR]
  linarith

/-- The actual gradient is the chosen unit normal at the canonical nearest foot. -/
theorem scalarGradient_signedNormalHeight_eq
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    SmoothLevel.scalarGradient (F.signedNormalHeight normal hTube) z = normal.map
      (F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.1 := by
  rw [SmoothLevel.scalarGradient,(F.hasFDerivAt_signedNormalHeight normal hTube hc hz).fderiv]
  exact (InnerProductSpace.toDual ℝ (Ambient d)).symm_apply_apply _

/-- The Riesz identification preserves the norm of the actual gradient derivative. -/
theorem norm_fderiv_scalarGradient_signedNormalHeight
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ‖fderiv ℝ (SmoothLevel.scalarGradient (F.signedNormalHeight normal hTube)) z‖ =
      ‖fderiv ℝ (fderiv ℝ (F.signedNormalHeight normal hTube)) z‖ := by
  have hH := (F.contDiffAt_fderiv_signedNormalHeight normal hTube hc hz).differentiableAt (by simp)
  have hD := (InnerProductSpace.toDual ℝ (Ambient d)).symm.toContinuousLinearEquiv.hasFDerivAt.comp
    z hH.hasFDerivAt
  change HasFDerivAt (SmoothLevel.scalarGradient (F.signedNormalHeight normal hTube)) _ z at hD
  rw [hD.fderiv]
  exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.toLinearIsometry.norm_toContinuousLinearMap_comp

theorem norm_fderiv_scalarGradient_signedNormalHeight_le_two_div
    (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap))
    (hh : |F.signedNormalHeight normal hTube z| ≤ R / 2) :
    ‖fderiv ℝ (SmoothLevel.scalarGradient (F.signedNormalHeight normal hTube)) z‖ ≤ 2 / R := by
  rw [F.norm_fderiv_scalarGradient_signedNormalHeight normal hTube hc hz]
  exact F.norm_fderiv_fderiv_signedNormalHeight_le_two_div normal hTube hc hR hz hh

/-- Any convex region inside the closed half-radius band inherits the uniform
Lipschitz bound for the actual signed-height differential. -/
theorem lipschitzOnWith_fderiv_signedNormalHeight
    (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
    {U : Set (Ambient d)} (hU : Convex ℝ U)
    (hUtube : U ⊆ thickening R (range F.boundaryMap))
    (hUheight : ∀ z ∈ U, |F.signedNormalHeight normal hTube z| ≤ R / 2) :
    LipschitzOnWith ⟨2/R,by positivity⟩ (fderiv ℝ (F.signedNormalHeight normal hTube)) U := by
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) _ _ hU
  · intro z hz
    exact (F.contDiffAt_fderiv_signedNormalHeight normal hTube hc (hUtube hz)).differentiableAt (by simp)
  · intro z hz
    exact F.norm_fderiv_fderiv_signedNormalHeight_le_two_div normal hTube hc hR
      (hUtube hz) (hUheight z hz)

/-- The same dimension-independent local Lipschitz bound holds for the gradient. -/
theorem lipschitzOnWith_scalarGradient_signedNormalHeight
    (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
    {U : Set (Ambient d)} (hU : Convex ℝ U)
    (hUtube : U ⊆ thickening R (range F.boundaryMap))
    (hUheight : ∀ z ∈ U, |F.signedNormalHeight normal hTube z| ≤ R / 2) :
    LipschitzOnWith ⟨2/R,by positivity⟩
      (SmoothLevel.scalarGradient (F.signedNormalHeight normal hTube)) U :=
  SmoothLevel.lipschitzOnWith_scalarGradient
    (F.lipschitzOnWith_fderiv_signedNormalHeight normal hTube hc hR hU hUtube hUheight)

/-- An ordinary physical half-radius ball centered on the boundary lies in
the tube and in its controlled closed height band. -/
theorem boundary_closedBall_half_signedHeight_control (hR : 0 < R) (x : Boundary d) :
    closedBall (F.boundaryMap x) (R/2) ⊆ thickening R (range F.boundaryMap) ∧
      ∀ z ∈ closedBall (F.boundaryMap x) (R/2),
        |F.signedNormalHeight normal hTube z| ≤ R/2 := by
  have hsub : closedBall (F.boundaryMap x) (R/2) ⊆ thickening R (range F.boundaryMap) := by
    intro z hz
    exact mem_thickening_iff.mpr ⟨F.boundaryMap x,⟨x,rfl⟩,
      (mem_closedBall.mp hz).trans_lt (by linarith)⟩
  refine ⟨hsub,?_⟩
  intro z hz
  rw [F.abs_signedNormalHeight normal hTube (hsub hz)]
  exact (infDist_le_dist_of_mem (show F.boundaryMap x ∈ range F.boundaryMap from ⟨x,rfl⟩)).trans
    (mem_closedBall.mp hz)

/-- Concrete local uniform control requiring no chosen controlled region. -/
theorem lipschitzOnWith_fderiv_signedNormalHeight_boundary_ball
    (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R) (x : Boundary d) :
    LipschitzOnWith ⟨2/R,by positivity⟩ (fderiv ℝ (F.signedNormalHeight normal hTube))
      (closedBall (F.boundaryMap x) (R/2)) := by
  obtain ⟨hsub,hh⟩ := F.boundary_closedBall_half_signedHeight_control normal hTube hR x
  exact F.lipschitzOnWith_fderiv_signedNormalHeight normal hTube hc hR
    (convex_closedBall _ _) hsub hh

theorem lipschitzOnWith_scalarGradient_signedNormalHeight_boundary_ball
    (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R) (x : Boundary d) :
    LipschitzOnWith ⟨2/R,by positivity⟩
      (SmoothLevel.scalarGradient (F.signedNormalHeight normal hTube))
      (closedBall (F.boundaryMap x) (R/2)) :=
  SmoothLevel.lipschitzOnWith_scalarGradient
    (F.lipschitzOnWith_fderiv_signedNormalHeight_boundary_ball normal hTube hc hR x)

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.normal_variation_le_joint_derivative,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffAt_fderiv_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.fderiv_fderiv_signedNormalHeight_comp_chart,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_fderiv_signedNormalHeight_chart_le,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_fderiv_signedNormalHeight_le,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_fderiv_signedNormalHeight_le_two_div,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.scalarGradient_signedNormalHeight_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_scalarGradient_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_fderiv_scalarGradient_signedNormalHeight_le_two_div,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitzOnWith_fderiv_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitzOnWith_scalarGradient_signedNormalHeight,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.boundary_closedBall_half_signedHeight_control,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitzOnWith_fderiv_signedNormalHeight_boundary_ball,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lipschitzOnWith_scalarGradient_signedNormalHeight_boundary_ball] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
