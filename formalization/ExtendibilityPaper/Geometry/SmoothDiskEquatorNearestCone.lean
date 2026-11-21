import ExtendibilityPaper.Geometry.SphereNearestCone
import ExtendibilityPaper.Geometry.SmoothDiskEquatorNormalRays

/-!
# Every actual equator-nearest residual is in its full normal plane

Lagrange multipliers on the literal parameter sphere give the signed radial
adjoint condition. The actual chart derivative then converts this to the
normal/conormal decomposition. In particular the full normal-plane map
surjects onto the actual metric neighborhood; neither reach nor tube
injectivity is needed for this surjectivity direction.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)

include hc hR in
/-- An actual nearest equator point has two arbitrary signed normal coefficients. -/
theorem nearest_equator_residual_cone {v : normalHyperplane n} {z : Ambient d}
    (hv : ‖v‖ = 1)
    (hmin : ∀ y ∈ F.stereographicRim n hn,
      dist z (F.stereographicBoundaryParam n hn v) ≤ dist z y) :
    ∃ t s : ℝ,
      z-F.stereographicBoundaryParam n hn v =
        t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v ∧
      ‖z-F.stereographicBoundaryParam n hn v‖^2 = t^2+s^2 := by
  obtain ⟨c,hAdj⟩ := nearest_image_sphere_fderiv_adjoint_cone hv
    ((F.contDiff_stereographicBoundaryParam n hn).contDiffAt.of_le (by simp)) hmin
  obtain ⟨t,ht⟩ := F.eq_normal_add_rawConormal_of_adjoint normal n hn hc hR v hAdj
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  let s := c*‖F.patchConormalRaw normal n hn v‖
  have hq : ‖F.patchConormalRaw normal n hn v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (F.patchConormalRaw_ne_zero normal n hn hc hR hv0)
  have he : s • F.patchConormal normal n hn v = c • F.patchConormalRaw normal n hn v := by
    rw [patchConormal,smul_smul]
    dsimp only [s]
    rw [mul_assoc,mul_inv_cancel₀ hq,mul_one]
  refine ⟨t,s,ht.trans ?_,?_⟩
  · rw [he]
  · rw [ht,← he]
    exact F.norm_patchNormalCone_sq normal n hn hc hR hv0 t s

include hc hR in
/-- Every point in the metric equator tube has actual signed normal-plane
coordinates of the claimed Euclidean size. -/
theorem equatorNormalMap_surjOn :
    SurjOn (F.equatorNormalMap normal n hn)
      {p : normalHyperplane n × ℝ × ℝ | ‖p.1‖ = 1 ∧ p.2.1^2+p.2.2^2 < R^2}
      (thickening R (F.stereographicRim n hn)) := by
  intro z hz
  let q := NearestPoint.map (F.isCompact_stereographicRim n hn) R ⟨z,hz⟩
  obtain ⟨v,hv,he⟩ := q.property
  have hd := NearestPoint.map_dist (F.isCompact_stereographicRim n hn) R ⟨z,hz⟩
  change dist z q.val = infDist z (F.stereographicRim n hn) at hd
  rw [← he] at hd
  have hv1 := mem_sphere_zero_iff_norm.mp hv
  obtain ⟨t,s,hres,hnorm⟩ := F.nearest_equator_residual_cone normal n hn hc hR hv1
    (fun y hy => hd.trans_le (infDist_le_dist_of_mem hy))
  have hne : (F.stereographicRim n hn).Nonempty :=
    ⟨F.stereographicBoundaryParam n hn v,⟨v,hv,rfl⟩⟩
  have hdist : ‖z-F.stereographicBoundaryParam n hn v‖ < R := by
    rw [← dist_eq_norm,hd]
    exact (mem_thickening_iff_infDist_lt hne).mp hz
  refine ⟨(v,t,s),⟨hv1,?_⟩,?_⟩
  · dsimp
    rw [← hnorm]
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hdist
  · change F.stereographicBoundaryParam n hn v+
      (t • F.stereographicNormal normal n hn v+s • F.patchConormal normal n hn v) = z
    rw [← hres]
    abel

include hc hR in
/-- Together with the proved nearest-ray direction, the literal normal-plane
image is exactly the actual open metric neighborhood. -/
theorem image_equatorNormalMap_eq_thickening
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R))
    (hreach : HasReach (F.stereographicRim n hn) R) :
    F.equatorNormalMap normal n hn ''
      {p : normalHyperplane n × ℝ × ℝ | ‖p.1‖ = 1 ∧ p.2.1^2+p.2.2^2 < R^2} =
      thickening R (F.stereographicRim n hn) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨v,t,s⟩,⟨hv,hsize⟩,rfl⟩
    exact F.equatorNormalMap_mem_thickening normal n hn hc hR hTube hreach hv t s hsize
  · exact F.equatorNormalMap_surjOn normal n hn hc hR

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.nearest_equator_residual_cone,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorNormalMap_surjOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.image_equatorNormalMap_eq_thickening] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
