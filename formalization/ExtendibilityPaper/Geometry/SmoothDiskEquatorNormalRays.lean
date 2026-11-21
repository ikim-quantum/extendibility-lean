import ExtendibilityPaper.Geometry.SmoothDiskPatchNormalRays
import ExtendibilityPaper.Geometry.SmoothDiskPatchNearestCone

/-!
# The full signed normal plane of an actual stereographic equator

On the rim both the signed height and the radial constraint are equalities.
Every signed linear combination of their gradients is therefore a genuine
first-order regular normal. Reach upgrades this fact to exact nearest-point
data throughout the open normal disk, including zero displacement. The
resulting actual normal-plane map is injective. No annulus or equator atlas
is assumed, and an empty rim in dimension one causes no exception.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

/-- The literal physical rim of the stereographic closed disk. -/
def stereographicRim : Set (Ambient d) :=
  F.stereographicBoundaryParam n hn '' sphere (0 : normalHyperplane n) 1

theorem isCompact_stereographicRim : IsCompact (F.stereographicRim n hn) :=
  (isCompact_sphere _ _).image (F.contDiff_stereographicBoundaryParam n hn).continuous

/-- The literal signed two-dimensional normal-plane formula. -/
def equatorNormalMap (p : normalHyperplane n × ℝ × ℝ) : Ambient d :=
  F.stereographicBoundaryParam n hn p.1 +
    (p.2.1 • F.stereographicNormal normal n hn p.1 + p.2.2 • F.patchConormal normal n hn p.1)

variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
  (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))

include hc hR hTube in
/-- Both actual ambient constraints are constant on the entire physical rim. -/
theorem stereographicRim_constraints {y : Ambient d} (hy : y ∈ F.stereographicRim n hn) :
    F.patchRadiusConstraint normal n hn hc hTube y = 1/2 ∧
      F.signedNormalHeight normal hTube y = 0 := by
  obtain ⟨v,hv,rfl⟩ := hy
  have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  constructor
  · rw [F.patchRadiusConstraint_boundaryParam normal n hn hc hR hTube,hv']
    norm_num
  · exact (F.patch_constraints normal n hn hc hR hTube
      ⟨v,mem_closedBall_zero_iff.mpr hv'.le,rfl⟩).2

include hc hR hTube in
/-- All signed normal/conormal combinations are first-order regular normals
to the rim. There is no sign restriction on either coefficient. -/
theorem equator_normalPlane_regular {v : normalHyperplane n} (hv : ‖v‖ = 1) (t s : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ F.stereographicRim n hn, dist y (F.stereographicBoundaryParam n hn v) < δ →
        ⟪t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v,
          y - F.stereographicBoundaryParam n hn v⟫_ℝ ≤ ε * ‖y - F.stereographicBoundaryParam n hn v‖ := by
  let c := s * ‖F.patchConormalRaw normal n hn v‖⁻¹
  let G := fun z => t * F.signedNormalHeight normal hTube z +
    c * F.patchRadiusConstraint normal n hn hc hTube z
  have hτ : HasFDerivAt (F.signedNormalHeight normal hTube)
      (innerSL ℝ (F.stereographicNormal normal n hn v)) (F.stereographicBoundaryParam n hn v) := by
    simpa only [WorkingCollar.normalTube,zero_smul,add_zero,
      stereographicBoundaryParam,stereographicNormal,boundaryMap] using
      F.hasFDerivAt_signedNormalHeight_normalTube normal hTube hc (inverseStereoSphere n hn v) 0
        (by simpa using hR)
  have hQ := F.hasFDerivAt_patchRadiusConstraint normal n hn hc hR hTube v
  have hD : HasFDerivAt G
      (innerSL ℝ (t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v))
      (F.stereographicBoundaryParam n hn v) := by
    convert (hτ.const_smul t).add (hQ.const_smul c) using 1
    ext u
    simp only [innerSL_apply_apply,inner_add_left,real_inner_smul_left,patchConormal,
      add_apply,smul_apply,smul_eq_mul,F.inner_patchConormalRaw normal n hn]
    dsimp only [c]
    ring
  apply regular_normal_of_differentiable_constraint hD
  intro y hy
  obtain ⟨hyQ,hyτ⟩ := F.stereographicRim_constraints normal n hn hc hR hTube hy
  obtain ⟨hpQ,hpτ⟩ := F.stereographicRim_constraints normal n hn hc hR hTube
    ⟨v,mem_sphere_zero_iff_norm.mpr hv,rfl⟩
  dsimp only [G]
  rw [hyQ,hyτ,hpQ,hpτ]

variable (hreach : HasReach (F.stereographicRim n hn) R)

include hc hR hTube hreach in
/-- Every signed normal-plane displacement shorter than reach has the exact
Euclidean displacement length and its original rim point as unique nearest foot. -/
theorem equator_normalPlane_nearest {v : normalHyperplane n} (hv : ‖v‖ = 1)
    (t s : ℝ) (hsize : t^2 + s^2 < R^2) :
    let z := F.equatorNormalMap normal n hn (v,t,s)
    dist z (F.stereographicBoundaryParam n hn v) = Real.sqrt (t^2+s^2) ∧
      infDist z (F.stereographicRim n hn) = Real.sqrt (t^2+s^2) ∧
      NearestPoint.extension (F.isCompact_stereographicRim n hn) R z =
        F.stereographicBoundaryParam n hn v ∧
      ∀ q ∈ F.stereographicRim n hn,
        dist z q = infDist z (F.stereographicRim n hn) → q = F.stereographicBoundaryParam n hn v := by
  have hsqrt : Real.sqrt (t^2+s^2) < R := by
    nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg s)),Real.sqrt_nonneg (t^2+s^2)]
  have hnorm := F.norm_patch_normalCone normal n hn hc hR hv t s
  simpa only [equatorNormalMap,hnorm] using
    NearestPoint.nearest_of_regular_displacement (F.isCompact_stereographicRim n hn) R hR
      hreach ⟨v,mem_sphere_zero_iff_norm.mpr hv,rfl⟩
      (F.equator_normalPlane_regular normal n hn hc hR hTube hv t s)
      (hnorm.trans_lt hsqrt)

include hc hR hTube hreach in
/-- The actual signed normal-plane image lies in the literal open metric neighborhood. -/
theorem equatorNormalMap_mem_thickening {v : normalHyperplane n} (hv : ‖v‖ = 1)
    (t s : ℝ) (hsize : t^2+s^2 < R^2) :
    F.equatorNormalMap normal n hn (v,t,s) ∈ thickening R (F.stereographicRim n hn) := by
  have h := F.equator_normalPlane_nearest normal n hn hc hR hTube hreach hv t s hsize
  apply mem_thickening_iff.mpr
  refine ⟨F.stereographicBoundaryParam n hn v,⟨v,mem_sphere_zero_iff_norm.mpr hv,rfl⟩,?_⟩
  rw [h.1]
  nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg s)),Real.sqrt_nonneg (t^2+s^2)]

include hc hR hTube hreach in
/-- The full signed normal-plane coordinates are injective up to the actual
reach radius. The proof uses unique metric feet and orthonormal coefficients. -/
theorem equatorNormalMap_injOn :
    InjOn (F.equatorNormalMap normal n hn)
      {p : normalHyperplane n × ℝ × ℝ | ‖p.1‖ = 1 ∧ p.2.1^2+p.2.2^2 < R^2} := by
  rintro ⟨v,t,s⟩ ⟨hv,hsize⟩ ⟨u,t',s'⟩ ⟨hu,hsize'⟩ he
  have hvfoot := (F.equator_normalPlane_nearest normal n hn hc hR hTube hreach hv t s hsize).2.2.1
  have hufoot := (F.equator_normalPlane_nearest normal n hn hc hR hTube hreach hu t' s' hsize').2.2.1
  have hparam : v = u := F.stereographicBoundaryParam_injective n hn
    (hvfoot.symm.trans ((congrArg (NearestPoint.extension (F.isCompact_stereographicRim n hn) R) he).trans hufoot))
  subst u
  have hcoeff := F.patchNormalCone_coefficients_unique normal n hn hc hR v
    (s := s) (r := s') (by simp [hv]) (by simp [hv])
    (add_left_cancel (show F.stereographicBoundaryParam n hn v +
      (t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v) =
        F.stereographicBoundaryParam n hn v +
      (t' • F.stereographicNormal normal n hn v + s' • F.patchConormal normal n hn v) from he))
  exact Prod.ext rfl (Prod.ext hcoeff.1 hcoeff.2)

include hc hR in
/-- The actual formula is C∞ at every rim parameter, independently of the
nearest-point assertion. The conormal's excluded zero parameter is absent on the rim. -/
theorem contDiffAt_equatorNormalMap {p : normalHyperplane n × ℝ × ℝ} (hp : ‖p.1‖ = 1) :
    ContDiffAt ℝ ∞ (F.equatorNormalMap normal n hn) p := by
  have hpne : p.1 ≠ 0 := by intro he; simp [he] at hp
  have hψ := (F.contDiff_stereographicBoundaryParam n hn).contDiffAt.comp p contDiffAt_fst
  have hN := (F.contDiff_stereographicNormal normal n hn).contDiffAt.comp p contDiffAt_fst
  have hν := (F.contDiffAt_patchConormal normal n hn hc hR hpne).comp p contDiffAt_fst
  exact hψ.add (((contDiffAt_fst.comp p contDiffAt_snd).smul hN).add
    ((contDiffAt_snd.comp p contDiffAt_snd).smul hν))

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRim,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_stereographicRim,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorNormalMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRim_constraints,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equator_normalPlane_regular,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equator_normalPlane_nearest,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorNormalMap_mem_thickening,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorNormalMap_injOn,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffAt_equatorNormalMap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
