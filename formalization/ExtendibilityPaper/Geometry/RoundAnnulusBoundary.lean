import ExtendibilityPaper.Geometry.RoundAnnulus
import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Radial normals and curvature of the actual round annulus

The outer boundary has normal n and radius L; the inner boundary has normal
−n and radius L−w. All derivatives are computed on the genuine sphere and
the actual disjoint-union boundary atlas. No normal or curvature certificate
is assumed in the final immersion adapter.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus
variable (d : ℕ) [NeZero d]

def radialBoundaryMap (center : Ambient d) (L w : ℝ) : Boundary d → Ambient d :=
  Sum.elim (fun n => center + L • (n : Ambient d))
    (fun n => center + (L-w) • (n : Ambient d))

omit [NeZero d] in
theorem physicalMap_boundaryInclusion (center : Ambient d) (L w : ℝ) :
    physicalMap d center L w ∘ boundaryInclusion d = radialBoundaryMap d center L w := by
  funext n
  cases n <;> simp [boundaryInclusion,radialBoundaryMap]

private theorem contMDiff_sphereAffine (center : Ambient d) (r : ℝ) :
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n : RoundBall.Boundary d => center+r•(n : Ambient d)) :=
  contMDiff_const.add
    ((contMDiff_const : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞
      (fun _ : RoundBall.Boundary d => r)).smul (RoundBall.contMDiff_boundary_coe d))

theorem contMDiff_radialBoundaryMap (center : Ambient d) (L w : ℝ) :
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (radialBoundaryMap d center L w) :=
  (contMDiff_sphereAffine d center L).sumElim (contMDiff_sphereAffine d center (L-w))

/-- The two actual outward normals, as one smooth boundary map. -/
def normalMap : C^∞⟮𝓡 (d-1), Boundary d; 𝓡 d, Ambient d⟯ :=
  ⟨Sum.elim (fun n => (n : Ambient d)) (fun n => -(n : Ambient d)),
    (RoundBall.contMDiff_boundary_coe d).sumElim (RoundBall.contMDiff_boundary_coe d).neg⟩

@[simp] theorem normalMap_outer (n : RoundBall.Boundary d) :
    normalMap d (Sum.inl n) = (n : Ambient d) := rfl

@[simp] theorem normalMap_inner (n : RoundBall.Boundary d) :
    normalMap d (Sum.inr n) = -(n : Ambient d) := rfl

theorem normalMap_norm (n : Boundary d) : ‖normalMap d n‖ = 1 := by
  cases n with
  | inl n => exact mem_sphere_zero_iff_norm.mp n.property
  | inr n => simpa only [normalMap_inner,norm_neg] using mem_sphere_zero_iff_norm.mp n.property

private theorem mfderiv_sumElim_left (f g : RoundBall.Boundary d → Ambient d)
    (hf : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ f)
    (hg : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ g) (n : RoundBall.Boundary d) :
    mvfderiv (𝓡 (d-1)) (Sum.elim f g) (Sum.inl n) =
      mvfderiv (𝓡 (d-1)) f n := by
  have h := mvfderiv_comp n ((hf.sumElim hg).mdifferentiableAt (by simp))
    ((ContMDiff.inl (I := 𝓡 (d-1)) (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_sumInl (p := (Sum.inl n : Boundary d))] at h
  change mvfderiv (𝓡 (d-1)) f n = mvfderiv (𝓡 (d-1)) (Sum.elim f g) (Sum.inl n) at h
  exact h.symm

private theorem mfderiv_sumElim_right (f g : RoundBall.Boundary d → Ambient d)
    (hf : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ f)
    (hg : ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ g) (n : RoundBall.Boundary d) :
    mvfderiv (𝓡 (d-1)) (Sum.elim f g) (Sum.inr n) =
      mvfderiv (𝓡 (d-1)) g n := by
  have h := mvfderiv_comp n ((hf.sumElim hg).mdifferentiableAt (by simp))
    ((ContMDiff.inr (I := 𝓡 (d-1)) (n := ∞)).mdifferentiableAt (by simp))
  simpa only [mfderiv_sumInr,ContinuousLinearMap.comp_id,Function.comp_def,Sum.elim_inr] using h.symm

theorem radialBoundaryMap_derivative_outer (center : Ambient d) (L w : ℝ)
    (n : RoundBall.Boundary d) :
    mvfderiv (𝓡 (d-1)) (radialBoundaryMap d center L w) (Sum.inl n) =
      L • mvfderiv (𝓡 (d-1)) (fun n : RoundBall.Boundary d => (n : Ambient d)) n := by
  rw [radialBoundaryMap,mfderiv_sumElim_left d _ _
    (contMDiff_sphereAffine d center L) (contMDiff_sphereAffine d center (L-w))]
  exact RoundBall.mfderiv_affine d
    ((RoundBall.contMDiff_boundary_coe d).mdifferentiableAt (by simp)) center L

theorem radialBoundaryMap_derivative_inner (center : Ambient d) (L w : ℝ)
    (n : RoundBall.Boundary d) :
    mvfderiv (𝓡 (d-1)) (radialBoundaryMap d center L w) (Sum.inr n) =
      (L-w) • mvfderiv (𝓡 (d-1)) (fun n : RoundBall.Boundary d => (n : Ambient d)) n := by
  rw [radialBoundaryMap,mfderiv_sumElim_right d _ _
    (contMDiff_sphereAffine d center L) (contMDiff_sphereAffine d center (L-w))]
  exact RoundBall.mfderiv_affine d
    ((RoundBall.contMDiff_boundary_coe d).mdifferentiableAt (by simp)) center (L-w)

theorem normalMap_derivative_outer (n : RoundBall.Boundary d) :
    mvfderiv (𝓡 (d-1)) (normalMap d) (Sum.inl n) =
      mvfderiv (𝓡 (d-1)) (fun n : RoundBall.Boundary d => (n : Ambient d)) n :=
  mfderiv_sumElim_left d _ _ (RoundBall.contMDiff_boundary_coe d)
    (RoundBall.contMDiff_boundary_coe d).neg n

theorem normalMap_derivative_inner (n : RoundBall.Boundary d) :
    mvfderiv (𝓡 (d-1)) (normalMap d) (Sum.inr n) =
      -mvfderiv (𝓡 (d-1)) (fun n : RoundBall.Boundary d => (n : Ambient d)) n := by
  change mvfderiv (𝓡 (d-1))
    (Sum.elim (fun n : RoundBall.Boundary d => (n : Ambient d)) (fun n : RoundBall.Boundary d => -(n : Ambient d))) (Sum.inr n) = _
  rw [mfderiv_sumElim_right d _ _ (RoundBall.contMDiff_boundary_coe d)
    (RoundBall.contMDiff_boundary_coe d).neg]
  exact mvfderiv_neg

theorem normalMap_orthogonal (center : Ambient d) (L w : ℝ)
    (n : Boundary d) (v : TangentSpace (𝓡 (d-1)) n) :
    inner ℝ (mvfderiv (𝓡 (d-1)) (radialBoundaryMap d center L w) n v)
      (normalMap d n) = 0 := by
  cases n with
  | inl n =>
    rw [radialBoundaryMap_derivative_outer,normalMap_outer]
    have ho : inner ℝ (mvfderiv (𝓡 (d-1))
        (fun n : RoundBall.Boundary d => (n : Ambient d)) n v) (n : Ambient d) = 0 :=
      RoundBall.boundary_coe_derivative_orthogonal d n v
    simp only [smul_apply,real_inner_smul_left]
    exact (congrArg (fun t : ℝ => L*t) ho).trans (mul_zero L)
  | inr n =>
    rw [radialBoundaryMap_derivative_inner,normalMap_inner]
    have ho : inner ℝ (mvfderiv (𝓡 (d-1))
        (fun n : RoundBall.Boundary d => (n : Ambient d)) n v) (n : Ambient d) = 0 :=
      RoundBall.boundary_coe_derivative_orthogonal d n v
    simp only [smul_apply,inner_neg_right,real_inner_smul_left]
    exact neg_eq_zero.mpr ((congrArg (fun t : ℝ => (L-w)*t) ho).trans (mul_zero (L-w)))

/-- At either component, radial curvature is controlled by the smaller radius. -/
theorem normalMap_curvature (center : Ambient d) (L w R : ℝ)
    (hR : 0 ≤ R) (houter : R ≤ L) (hinner : R ≤ L-w)
    (n : Boundary d) (v : TangentSpace (𝓡 (d-1)) n) :
    R * ‖mvfderiv (𝓡 (d-1)) (normalMap d) n v‖ ≤
      ‖mvfderiv (𝓡 (d-1)) (radialBoundaryMap d center L w) n v‖ := by
  cases n with
  | inl n =>
    rw [normalMap_derivative_outer,radialBoundaryMap_derivative_outer]
    simp only [smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (hR.trans houter)]
    exact mul_le_mul_of_nonneg_right houter (norm_nonneg _)
  | inr n =>
    rw [normalMap_derivative_inner,radialBoundaryMap_derivative_inner]
    simp only [neg_apply,smul_apply,norm_neg,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (hR.trans hinner)]
    exact mul_le_mul_of_nonneg_right hinner (norm_nonneg _)

theorem normalMap_derivative_norm_le (center : Ambient d) (L w : ℝ)
    (hw : 0 ≤ w) (hwL : w < L)
    (n : Boundary d) (v : TangentSpace (𝓡 (d-1)) n) :
    ‖mvfderiv (𝓡 (d-1)) (normalMap d) n v‖ ≤
      (L-w)⁻¹ * ‖mvfderiv (𝓡 (d-1)) (radialBoundaryMap d center L w) n v‖ := by
  have h := normalMap_curvature d center L w (L-w) (sub_pos.mpr hwL).le
    (by linarith) le_rfl n v
  exact (le_inv_mul_iff₀ (sub_pos.mpr hwL)).mpr h

section Immersion
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable (f : ImmersedRegion d M (Boundary d)) (center : Ambient d) (L w : ℝ)
variable (hmap : (f.boundaryMap : Boundary d → Ambient d) = radialBoundaryMap d center L w)

/-- The genuine smooth radial outward normals on any immersion with these
literal two spherical boundary maps. -/
def unitNormal : f.UnitNormal where
  map := normalMap d
  norm_one := normalMap_norm d
  orthogonal n v := by
    change inner ℝ (mvfderiv (𝓡 (d-1)) f.boundaryMap n v) (normalMap d n) = 0
    rw [hmap]
    exact normalMap_orthogonal d center L w n v

theorem curvature (R : ℝ) (hR : 0 ≤ R) (houter : R ≤ L) (hinner : R ≤ L-w) :
    f.CurvatureBound (unitNormal d f center L w hmap) R := by
  intro n v
  change R * ‖mvfderiv (𝓡 (d-1)) (normalMap d) n v‖ ≤
    ‖mvfderiv (𝓡 (d-1)) f.boundaryMap n v‖
  rw [hmap]
  exact normalMap_curvature d center L w R hR houter hinner n v

/-- The manuscript's uniform annulus range supplies the actual curvature
bound at scale R, with no additional shape hypothesis. -/
theorem curvature_of_width {R : ℝ} (hR : 0 < R) (_hRw : R ≤ w)
    (hw : w ≤ 2*R) (hL : 4*R ≤ L) :
    f.CurvatureBound (unitNormal d f center L w hmap) R :=
  curvature d f center L w hmap R hR.le (by linarith) (by linarith)

end Immersion
end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.normalMap,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_boundaryInclusion,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.radialBoundaryMap_derivative_outer,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.radialBoundaryMap_derivative_inner,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.normalMap_derivative_outer,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.normalMap_derivative_inner,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.normalMap_orthogonal,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.normalMap_derivative_norm_le,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.unitNormal,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.curvature_of_width] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
