import ExtendibilityPaper.Geometry.ImmersedSimilarity
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! Actual ambient postcomposition and boundary-local positive dilations.
All differential and curvature statements follow from a local affine formula;
no target collar or derivative certificate is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.ImmersedRegion
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable (f : ImmersedRegion d M N)
variable (H : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)

/-- The actual local affine formula gives the boundary differential. -/
theorem postcompose_boundaryDerivative_of_eventuallyEq (n : N) (c : Ambient d) (s : ℝ)
    (hlocal : (H : Ambient d → Ambient d) =ᶠ[𝓝 (f.boundaryMap n)] (fun z => c+s • z)) :
    (f.postcompose H).boundaryDerivative n=s • f.boundaryDerivative n := by
  have he : (fun x : N => H (f.boundaryMap x)) =ᶠ[𝓝 n]
      (fun x => c+s • f.boundaryMap x) :=
    hlocal.comp_tendsto f.boundaryMap.contMDiff.continuous.continuousAt
  exact he.mfderiv_eq.trans (RoundBall.mfderiv_affine d
    (f.boundaryMap.contMDiff.mdifferentiableAt (by simp)) c s)

/-- Even when the local dilation factors vary between boundary components,
the literal old normal is a smooth unit normal of the transformed immersion. -/
def postcomposeNormal (normal : f.UnitNormal) (c : N → Ambient d) (s : N → ℝ)
    (hlocal : ∀n, (H : Ambient d → Ambient d) =ᶠ[𝓝 (f.boundaryMap n)]
      (fun z => c n+s n • z)) : (f.postcompose H).UnitNormal where
  map := normal.map
  norm_one := normal.norm_one
  orthogonal n v := by
    rw [f.postcompose_boundaryDerivative_of_eventuallyEq H n (c n) (s n) (hlocal n)]
    change inner ℝ (s n • f.boundaryDerivative n v) (normal.map n)=0
    rw [real_inner_smul_left, normal.orthogonal, mul_zero]

@[simp] theorem postcomposeNormal_map (normal : f.UnitNormal) (c : N → Ambient d) (s : N → ℝ)
    (hlocal : ∀n, (H : Ambient d → Ambient d) =ᶠ[𝓝 (f.boundaryMap n)]
      (fun z => c n+s n • z)) (n : N) :
    (f.postcomposeNormal H normal c s hlocal).map n=normal.map n := rfl

@[simp] theorem postcomposeNormal_derivative (normal : f.UnitNormal) (c : N → Ambient d) (s : N → ℝ)
    (hlocal : ∀n, (H : Ambient d → Ambient d) =ᶠ[𝓝 (f.boundaryMap n)]
      (fun z => c n+s n • z)) (n : N) :
    (f.postcomposeNormal H normal c s hlocal).derivative n=normal.derivative n := rfl

/-- The same normal obeys every radius bounded by the pointwise dilated old
radius. This does not assert existence of a normal collar. -/
theorem postcompose_curvatureBound (normal : f.UnitNormal) (c : N → Ambient d) (s : N → ℝ)
    (hlocal : ∀n, (H : Ambient d → Ambient d) =ᶠ[𝓝 (f.boundaryMap n)]
      (fun z => c n+s n • z)) (hs : ∀n, 0≤s n) {R Q : ℝ}
    (hcurv : f.CurvatureBound normal R) (hQR : ∀n, Q≤s n*R) :
    (f.postcompose H).CurvatureBound (f.postcomposeNormal H normal c s hlocal) Q := by
  intro n v
  rw [f.postcomposeNormal_derivative,
    f.postcompose_boundaryDerivative_of_eventuallyEq H n (c n) (s n) (hlocal n)]
  change Q*‖normal.derivative n v‖≤‖s n • f.boundaryDerivative n v‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs n)]
  calc
    Q*‖normal.derivative n v‖ ≤ (s n*R)*‖normal.derivative n v‖ :=
      mul_le_mul_of_nonneg_right (hQR n) (norm_nonneg _)
    _ ≤ s n*‖f.boundaryDerivative n v‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcurv n v) (hs n)

/-- Boundary-local expansions preserve the original nonnegative curvature radius. -/
theorem postcompose_curvatureBound_of_one_le (normal : f.UnitNormal)
    (c : N → Ambient d) (s : N → ℝ)
    (hlocal : ∀n, (H : Ambient d → Ambient d) =ᶠ[𝓝 (f.boundaryMap n)]
      (fun z => c n+s n • z)) (hs : ∀n, 1≤s n) {R : ℝ} (hR : 0≤R)
    (hcurv : f.CurvatureBound normal R) :
    (f.postcompose H).CurvatureBound (f.postcomposeNormal H normal c s hlocal) R :=
  f.postcompose_curvatureBound H normal c s hlocal (fun n => (by norm_num : (0:ℝ)≤1).trans (hs n))
    hcurv (fun n => by nlinarith [hs n])

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundaryDerivative_of_eventuallyEq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcomposeNormal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcomposeNormal_derivative,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_curvatureBound_of_one_le] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
