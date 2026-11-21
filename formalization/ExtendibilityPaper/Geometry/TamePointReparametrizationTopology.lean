import ExtendibilityPaper.Geometry.TamePointReparametrization
import ExtendibilityPaper.Geometry.TameParameterCanonical

/-! # The genuine C¹ topology under smooth source reparameterization

Each of the four compact-open coordinates is precomposition with the fixed
source map or its actual tangent map. The inverse coordinate change gives
a homeomorphism of the tame-point spaces at the same radius.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}
variable (e : SmoothBoundaryReparametrization b' b) {R : ℝ}

theorem immersedRegion_symm_immersedRegion (f : ImmersedRegion d M N)
    (hf : f.boundary = b) : e.symm.immersedRegion (e.immersedRegion f) = f := by
  cases f with
  | mk boundary map hi =>
    cases hf
    change ImmersedRegion.mk boundary
      ((map.comp e.source.toContMDiffMap).comp e.source.symm.toContMDiffMap) _ =
        ImmersedRegion.mk boundary map hi
    congr 1
    apply ContMDiffMap.ext
    intro x
    change map (e.source (e.source.symm x)) = map x
    rw [e.source.apply_symm_apply]

@[simp] theorem point_symm_point (p : Point b R) : e.symm.point (e.point p) = p :=
  Point.eq_of_immersion_eq _ _ (e.immersedRegion_symm_immersedRegion p.f p.boundary_eq)

@[simp] theorem point_point_symm (p : Point b' R) : e.point (e.symm.point p) = p := by
  exact e.symm.point_symm_point p

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
variable [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N']

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N'] in
theorem point_mapContinuous (p : Point b R) :
    (e.point p).mapContinuous = p.mapContinuous.comp ⟨e.source,e.source.continuous⟩ := rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N'] in
theorem point_normalContinuous (p : Point b R) :
    (e.point p).normalContinuous = p.normalContinuous.comp ⟨e.boundary,e.boundary.continuous⟩ := rfl

omit [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N'] in
/-- The tangent coordinate uses the genuine chain rule, including the base point. -/
theorem point_tangentContinuous (p : Point b R) :
    (e.point p).tangentContinuous = p.tangentContinuous.comp
      ⟨tangentMap (𝓡∂ d) (𝓡∂ d) e.source,
        e.source.contMDiff.continuous_tangentMap (by simp)⟩ := by
  apply ContinuousMap.ext
  intro z
  exact tangentMap_comp_at z (p.f.map.contMDiff.mdifferentiable (by simp) _)
    (e.source.mdifferentiable (by simp) _)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] in
theorem point_normalTangentContinuous (p : Point b R) :
    (e.point p).normalTangentContinuous = p.normalTangentContinuous.comp
      ⟨tangentMap (𝓡 (d-1)) (𝓡 (d-1)) e.boundary,
        e.boundary.contMDiff.continuous_tangentMap (by simp)⟩ := by
  apply ContinuousMap.ext
  intro z
  exact tangentMap_comp_at z (p.normal.map.contMDiff.mdifferentiable (by simp) _)
    (e.boundary.mdifferentiable (by simp) _)

/-- Continuity is proved in the actual compact-open C¹ topology; no continuity
of a reparameterization action is assumed. -/
theorem continuous_point : Continuous (e.point : Point b R → Point b' R) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : Point b R =>
    ((e.point p).mapContinuous,(e.point p).tangentContinuous,
      (e.point p).normalContinuous,(e.point p).normalTangentContinuous))
  simp_rw [e.point_mapContinuous,e.point_tangentContinuous,
    e.point_normalContinuous,e.point_normalTangentContinuous]
  exact ((ContinuousMap.continuous_precomp _).comp Point.continuous_mapContinuous).prodMk
    (((ContinuousMap.continuous_precomp _).comp Point.continuous_tangentContinuous).prodMk
      (((ContinuousMap.continuous_precomp _).comp Point.continuous_normalContinuous).prodMk
        ((ContinuousMap.continuous_precomp _).comp Point.continuous_normalTangentContinuous)))

/-- Smooth changes of source coordinates identify the tame-point spaces
homeomorphically while preserving the exact tame radius. -/
def pointHomeomorph : Point b R ≃ₜ Point b' R where
  toFun := e.point
  invFun := e.symm.point
  left_inv := e.point_symm_point
  right_inv := e.point_point_symm
  continuous_toFun := e.continuous_point
  continuous_invFun := e.symm.continuous_point

@[simp] theorem pointHomeomorph_apply (p : Point b R) : e.pointHomeomorph p = e.point p := rfl

@[simp] theorem pointHomeomorph_symm_apply (p : Point b' R) :
    e.pointHomeomorph.symm p = e.symm.point p := rfl

end ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.immersedRegion_symm_immersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_symm_point,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_point_symm,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_mapContinuous,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_normalContinuous,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_tangentContinuous,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_normalTangentContinuous,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.continuous_point,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.pointHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.pointHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.pointHomeomorph_symm_apply] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
