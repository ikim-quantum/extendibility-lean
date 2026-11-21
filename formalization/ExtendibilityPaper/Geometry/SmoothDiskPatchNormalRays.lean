import ExtendibilityPaper.Geometry.SmoothDiskPatchNormalCone
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-!
# Actual nearest rays of a capped smooth disk patch

The first-order normals supplied by the actual stereographic normal chart
are upgraded using reach. Both normal-line displacements over the whole
closed disk and outward conormal combinations at its rim have the expected
nearest foot and exact distance. Zero displacement is included.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry
namespace NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {S : Set E}

/-- A first-order normal displacement of length less than reach has its
base point as the actual unique nearest point. Zero displacement is allowed. -/
theorem nearest_of_regular_displacement (hS : IsCompact S) (R : ℝ) (hR : 0<R)
    (hreach : HasReach S R) {p w : E} (hp : p∈S)
    (hregular : ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧
      ∀ y∈S, dist y p<δ → ⟪w,y-p⟫_ℝ ≤ ε*‖y-p‖)
    (hwR : ‖w‖<R) :
    dist (p+w) p=‖w‖ ∧ infDist (p+w) S=‖w‖ ∧
      extension hS R (p+w)=p ∧
      ∀ q∈S, dist (p+w) q=infDist (p+w) S → q=p := by
  by_cases hw : w=0
  · have hpR : p∈thickening R S := mem_thickening_iff.mpr ⟨p,hp,by simpa using hR⟩
    have hext : extension hS R p=p := by
      rw [extension_of_mem hS hpR]
      exact map_eq_self hS hR p hp
    simp only [hw,add_zero,norm_zero,dist_self,infDist_zero_of_mem hp,hext,true_and]
    intro q _hq hq
    exact (dist_eq_zero.mp hq).symm
  have hnorm : 0<‖w‖ := norm_pos_iff.mpr hw
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
      inv_mul_cancel₀ hnorm.ne']
  have hureg : ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧
      ∀ y∈S, dist y p<δ → ⟪u,y-p⟫_ℝ ≤ ε*‖y-p‖ := by
    intro ε hε
    obtain ⟨δ,hδ,hloc⟩ := hregular (ε*‖w‖) (mul_pos hε hnorm)
    refine ⟨δ,hδ,?_⟩
    intro y hy hyd
    have hh := mul_le_mul_of_nonneg_left (hloc y hy hyd) (inv_nonneg.mpr hnorm.le)
    rw [show u=‖w‖⁻¹ • w from rfl,real_inner_smul_left]
    convert hh using 1
    field_simp
  have heq : p+‖w‖ • u=p+w := by
    rw [show u=‖w‖⁻¹ • w from rfl,smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
  simpa only [heq] using
    unit_ray_nearest_of_regular_normal hS R hR hreach hp hu hureg hnorm hwR

end NearestPoint

namespace SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)

/-- The actual stereographic closed patch is compact. -/
theorem isCompact_stereographicPatch :
    IsCompact (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) :=
  (isCompact_closedBall _ _).image (F.contDiff_stereographicBoundaryParam n hn).continuous

variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0<R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hreach : HasReach
  (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) R)

include hc hR in
/-- The actual normal and outward rim conormal are orthonormal, giving the
Euclidean length of every capped normal displacement. -/
theorem norm_patch_normalCone {v : normalHyperplane n} (hv : ‖v‖=1) (t s : ℝ) :
    ‖t • F.stereographicNormal normal n hn v+s • F.patchConormal normal n hn v‖ =
      Real.sqrt (t^2+s^2) := by
  have hvne : v≠0 := by intro hz; simp [hz] at hv
  have horth : ⟪F.stereographicNormal normal n hn v,F.patchConormal normal n hn v⟫_ℝ=0 := by
    rw [real_inner_comm]
    exact F.patchConormal_orthogonal normal n hn hc hR v
  have hsq : ‖t • F.stereographicNormal normal n hn v+s • F.patchConormal normal n hn v‖^2 =
      t^2+s^2 := by
    rw [norm_add_sq_real,norm_smul,norm_smul,
      F.norm_stereographicNormal normal n hn,F.norm_patchConormal normal n hn hc hR hvne,
      real_inner_smul_left,real_inner_smul_right,horth]
    simp [Real.norm_eq_abs,sq_abs]
  rw [← hsq,Real.sqrt_sq (norm_nonneg _)]

include hc hR hTube hreach in
/-- Every actual outward rim-normal combination shorter than reach has the
prescribed foot as its unique nearest point, including the zero combination. -/
theorem patch_normalCone_nearest {v : normalHyperplane n} (hv : ‖v‖=1)
    (t s : ℝ) (hs : 0≤s) (hsize : Real.sqrt (t^2+s^2)<R) :
    let z := F.stereographicBoundaryParam n hn v+
      (t • F.stereographicNormal normal n hn v+s • F.patchConormal normal n hn v)
    let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
    dist z (F.stereographicBoundaryParam n hn v)=Real.sqrt (t^2+s^2) ∧
      infDist z S=Real.sqrt (t^2+s^2) ∧
      NearestPoint.extension (F.isCompact_stereographicPatch n hn) R z=
        F.stereographicBoundaryParam n hn v ∧
      ∀ q∈S, dist z q=infDist z S → q=F.stereographicBoundaryParam n hn v := by
  have hp : F.stereographicBoundaryParam n hn v ∈
      F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1 :=
    ⟨v,mem_closedBall_zero_iff.mpr hv.le,rfl⟩
  have hnorm := F.norm_patch_normalCone normal n hn hc hR hv t s
  simpa only [hnorm] using
    NearestPoint.nearest_of_regular_displacement (F.isCompact_stereographicPatch n hn) R hR
      hreach hp (F.patch_normalCone_regular normal n hn hc hR hTube hv t s hs)
      (hnorm.trans_lt hsize)

include hc hR hTube hreach in
/-- The same exact nearest-foot statement holds uniformly on every closed
capped radius `a<R`; no positive displacement premise is imposed. -/
theorem patch_normalCone_nearest_of_le {v : normalHyperplane n} (hv : ‖v‖=1)
    (t s : ℝ) (hs : 0≤s) {a : ℝ} (haR : a<R) (hsize : Real.sqrt (t^2+s^2)≤a) :
    let z := F.stereographicBoundaryParam n hn v+
      (t • F.stereographicNormal normal n hn v+s • F.patchConormal normal n hn v)
    let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
    dist z (F.stereographicBoundaryParam n hn v)=Real.sqrt (t^2+s^2) ∧
      infDist z S=Real.sqrt (t^2+s^2) ∧
      NearestPoint.extension (F.isCompact_stereographicPatch n hn) R z=
        F.stereographicBoundaryParam n hn v ∧
      ∀ q∈S, dist z q=infDist z S → q=F.stereographicBoundaryParam n hn v :=
  F.patch_normalCone_nearest normal n hn hc hR hTube hreach hv t s hs (hsize.trans_lt haR)

include hc hR hTube hreach in
/-- Over every point of the closed disk, both directions of the actual
hypersurface normal have exact distance and nearest foot below reach. -/
theorem patch_normalLine_nearest {v : normalHyperplane n}
    (hv : v∈closedBall (0:normalHyperplane n) 1) (t : ℝ) (ht : |t|<R) :
    let z := F.stereographicBoundaryParam n hn v+t • F.stereographicNormal normal n hn v
    let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
    dist z (F.stereographicBoundaryParam n hn v)=|t| ∧ infDist z S=|t| ∧
      NearestPoint.extension (F.isCompact_stereographicPatch n hn) R z=
        F.stereographicBoundaryParam n hn v ∧
      ∀ q∈S, dist z q=infDist z S → q=F.stereographicBoundaryParam n hn v := by
  have hnorm : ‖t • F.stereographicNormal normal n hn v‖=|t| := by
    rw [norm_smul,F.norm_stereographicNormal normal n hn,mul_one,Real.norm_eq_abs]
  simpa only [hnorm] using
    NearestPoint.nearest_of_regular_displacement (F.isCompact_stereographicPatch n hn) R hR
      hreach ⟨v,hv,rfl⟩ (F.patch_normalLine_regular normal n hn hc hR hTube v t)
      (hnorm.trans_lt ht)

include hc hR hTube hreach in
/-- Closed-radius version of the exact normal-line nearest-point statement. -/
theorem patch_normalLine_nearest_of_le {v : normalHyperplane n}
    (hv : v∈closedBall (0:normalHyperplane n) 1) (t : ℝ) {a : ℝ}
    (haR : a<R) (ht : |t|≤a) :
    let z := F.stereographicBoundaryParam n hn v+t • F.stereographicNormal normal n hn v
    let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
    dist z (F.stereographicBoundaryParam n hn v)=|t| ∧ infDist z S=|t| ∧
      NearestPoint.extension (F.isCompact_stereographicPatch n hn) R z=
        F.stereographicBoundaryParam n hn v ∧
      ∀ q∈S, dist z q=infDist z S → q=F.stereographicBoundaryParam n hn v :=
  F.patch_normalLine_nearest normal n hn hc hR hTube hreach hv t (ht.trans_lt haR)

include hc hR hTube hreach in
/-- Exact nearest data for the complete closed capped-disk parameter model.
Complementary slackness forces the conormal coefficient to vanish in the
interior; all rim points, including zero displacement, use the actual cone. -/
theorem patch_cappedDisplacement_nearest {v : normalHyperplane n} (hv : ‖v‖≤1)
    (t s : ℝ) (hs : 0≤s) (hcomp : s*(1-‖v‖)=0) {a : ℝ}
    (ha : 0≤a) (haR : a<R) (hsize : t^2+s^2≤a^2) :
    let z := F.stereographicBoundaryParam n hn v+
      t • F.stereographicNormal normal n hn v+s • F.patchConormal normal n hn v
    let S := F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1
    dist z (F.stereographicBoundaryParam n hn v)=Real.sqrt (t^2+s^2) ∧
      infDist z S=Real.sqrt (t^2+s^2) ∧
      NearestPoint.extension (F.isCompact_stereographicPatch n hn) R z=
        F.stereographicBoundaryParam n hn v ∧
      ∀ q∈S, dist z q=infDist z S → q=F.stereographicBoundaryParam n hn v := by
  have hsqrt : Real.sqrt (t^2+s^2)≤a :=
    (Real.sqrt_le_sqrt hsize).trans_eq (Real.sqrt_sq ha)
  by_cases hvone : ‖v‖=1
  · simpa only [add_assoc] using
      F.patch_normalCone_nearest_of_le normal n hn hc hR hTube hreach hvone t s hs haR hsqrt
  · have hs0 : s=0 :=
      (mul_eq_zero.mp hcomp).resolve_right (sub_ne_zero.mpr (Ne.symm hvone))
    have ht : |t|≤a := by simpa only [hs0,zero_pow (by decide : 2≠0),add_zero,
      Real.sqrt_sq_eq_abs] using hsqrt
    simpa only [hs0,zero_smul,add_zero,zero_pow (by decide : 2≠0),Real.sqrt_sq_eq_abs] using
      F.patch_normalLine_nearest_of_le normal n hn hc hR hTube hreach
        (mem_closedBall_zero_iff.mpr hv) t haR ht

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.nearest_of_regular_displacement,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_stereographicPatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_patch_normalCone,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_normalCone_nearest,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_normalCone_nearest_of_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_normalLine_nearest,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_normalLine_nearest_of_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_cappedDisplacement_nearest] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
