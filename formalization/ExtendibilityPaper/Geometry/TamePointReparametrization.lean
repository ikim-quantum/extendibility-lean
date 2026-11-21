import ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
import ExtendibilityPaper.Geometry.TameParameterSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Tameness under an actual smooth change of source parameters

The immersion, normal and inward collar are pulled back along the supplied
source and boundary diffeomorphisms. Curvature retains exactly the same
radius; preservation of tameness is proved rather than assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization
open ImmersedRegion TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable {b' : SmoothBoundary d M' N'} {b : SmoothBoundary d M N}
variable (e : SmoothBoundaryReparametrization b' b)

/-- Pull back the actual immersion, retaining the newly parametrized boundary. -/
def immersedRegion (f : ImmersedRegion d M N) : ImmersedRegion d M' N' where
  boundary := b'
  map := f.map.comp e.source.toContMDiffMap
  differential_injective x := by
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (f.map ∘ e.source) x)
    rw [mfderiv_comp x (f.map.contMDiff.mdifferentiable (by simp) _)
      (e.source.mdifferentiable (by simp) _)]
    exact (f.differential_injective _).comp
      (e.source.mfderivToContinuousLinearEquiv (by simp) x).injective

@[simp] theorem immersedRegion_map (f : ImmersedRegion d M N) (x : M') :
    (e.immersedRegion f).map x = f.map (e.source x) := rfl

theorem boundaryMap_eq (f : ImmersedRegion d M N) (hf : f.boundary = b) :
    (e.immersedRegion f).boundaryMap = f.boundaryMap.comp e.boundary.toContMDiffMap := by
  apply ContMDiffMap.ext
  intro n
  change f.map (e.source (b'.inclusion n)) = f.map (f.boundary.inclusion (e.boundary n))
  rw [e.commute,hf]

/-- The boundary differential is pulled back by the genuine boundary derivative. -/
theorem boundaryDerivative_eq (f : ImmersedRegion d M N) (hf : f.boundary = b) (n : N') :
    (e.immersedRegion f).boundaryDerivative n =
      (f.boundaryDerivative (e.boundary n)).comp
        (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) e.boundary n) := by
  change mfderiv (𝓡 (d-1)) (𝓡 d) (e.immersedRegion f).boundaryMap n = _
  rw [e.boundaryMap_eq f hf]
  exact mfderiv_comp n (f.boundaryMap.contMDiff.mdifferentiable (by simp) _)
    (e.boundary.mdifferentiable (by simp) _)

/-- The same physical normal field in the new boundary coordinates. -/
def unitNormal (f : ImmersedRegion d M N) (hf : f.boundary = b) (normal : f.UnitNormal) :
    (e.immersedRegion f).UnitNormal where
  map := normal.map.comp e.boundary.toContMDiffMap
  norm_one n := normal.norm_one _
  orthogonal n v := by
    rw [e.boundaryDerivative_eq f hf]
    exact normal.orthogonal _ _

@[simp] theorem unitNormal_map (f : ImmersedRegion d M N) (hf : f.boundary = b)
    (normal : f.UnitNormal) (n : N') :
    (e.unitNormal f hf normal).map n = normal.map (e.boundary n) := rfl

theorem normalDerivative_eq (f : ImmersedRegion d M N) (hf : f.boundary = b)
    (normal : f.UnitNormal) (n : N') :
    (e.unitNormal f hf normal).derivative n =
      (normal.derivative (e.boundary n)).comp
        (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) e.boundary n) :=
  mfderiv_comp n (normal.map.contMDiff.mdifferentiable (by simp) _)
    (e.boundary.mdifferentiable (by simp) _)

/-- The coordinate-invariant curvature inequality keeps its exact radius. -/
theorem curvatureBound (f : ImmersedRegion d M N) (hf : f.boundary = b)
    (normal : f.UnitNormal) {R : ℝ} (h : f.CurvatureBound normal R) :
    (e.immersedRegion f).CurvatureBound (e.unitNormal f hf normal) R := by
  intro n v
  rw [e.normalDerivative_eq f hf normal,e.boundaryDerivative_eq f hf]
  exact h _ _

/-- Change only the boundary parameter of the collar product. -/
def collarParameters : Diffeomorph ((𝓡 (d-1)).prod (𝓡∂ 1))
    ((𝓡 (d-1)).prod (𝓡∂ 1)) (N' × EuclideanHalfSpace 1) (N × EuclideanHalfSpace 1) ∞ :=
  e.boundary.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)

def collarChart {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (u : f.InnerNormalCollar normal R) : OpenPartialHomeomorph (N' × EuclideanHalfSpace 1) M' :=
  (e.source.toHomeomorph.transOpenPartialHomeomorph
    ((e.collarParameters.toHomeomorph.transOpenPartialHomeomorph u.chart).symm)).symm

@[simp] theorem collarChart_apply {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (u : f.InnerNormalCollar normal R) (z : N' × EuclideanHalfSpace 1) :
    e.collarChart u z = e.source.symm (u.chart (e.boundary z.1,z.2)) := rfl

@[simp] theorem collarChart_symm_apply {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (u : f.InnerNormalCollar normal R) (x : M') :
    (e.collarChart u).symm x = e.collarParameters.symm (u.chart.symm (e.source x)) := rfl

theorem collarChart_source {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (u : f.InnerNormalCollar normal R) :
    (e.collarChart u).source = {z | collarParameter z < R} := by
  change e.collarParameters ⁻¹' u.chart.source = _
  rw [u.source_eq]
  rfl

theorem collarChart_target {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (u : f.InnerNormalCollar normal R) :
    (e.collarChart u).target = e.source ⁻¹' u.chart.target := rfl

/-- Conjugate the actual smooth collar and its inverse; its inward depth is unchanged. -/
def innerNormalCollar (f : ImmersedRegion d M N) (hf : f.boundary = b)
    (normal : f.UnitNormal) (R : ℝ) (u : f.InnerNormalCollar normal R) :
    (e.immersedRegion f).InnerNormalCollar (e.unitNormal f hf normal) R where
  chart := e.collarChart u
  source_eq := e.collarChart_source u
  smooth := by
    apply e.source.symm.contMDiff.comp_contMDiffOn
    exact u.smooth.comp e.collarParameters.contMDiff.contMDiffOn (fun _ h => h)
  smooth_symm := by
    apply e.collarParameters.symm.contMDiff.comp_contMDiffOn
    exact u.smooth_symm.comp e.source.contMDiff.contMDiffOn (fun _ h => h)
  boundary_eq n := by
    apply e.source.injective
    change e.source (e.source.symm (u.chart (e.boundary n,0))) = e.source (b'.inclusion n)
    rw [e.source.apply_symm_apply,u.boundary_eq,hf,e.commute]
  normal_formula z hz := by
    change f.map (e.source (e.source.symm (u.chart (e.boundary z.1,z.2)))) =
      f.map (e.source (b'.inclusion z.1)) - collarParameter z • normal.map (e.boundary z.1)
    have hzu : (e.boundary z.1,z.2) ∈ u.chart.source := hz
    rw [e.source.apply_symm_apply,u.normal_formula (e.boundary z.1,z.2) hzu]
    change f.map (f.boundary.inclusion (e.boundary z.1)) - _ = _
    rw [hf,e.commute]
    rfl

/-- A genuine tame point in the new source coordinates, with the same tame radius. -/
def point {R : ℝ} (p : Point b R) : Point b' R where
  f := e.immersedRegion p.f
  boundary_eq := rfl
  normal := e.unitNormal p.f p.boundary_eq p.normal
  positive := p.positive
  curvature := e.curvatureBound p.f p.boundary_eq p.normal p.curvature
  collar_exists := ⟨e.innerNormalCollar p.f p.boundary_eq p.normal R p.collar⟩

@[simp] theorem point_map {R : ℝ} (p : Point b R) (x : M') :
    (e.point p).f.map x = p.f.map (e.source x) := rfl

@[simp] theorem point_normal {R : ℝ} (p : Point b R) (n : N') :
    (e.point p).normal.map n = p.normal.map (e.boundary n) := rfl

end ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.immersedRegion,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.boundaryMap_eq,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.boundaryDerivative_eq,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.unitNormal,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.normalDerivative_eq,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.curvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.collarChart_source,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.collarChart_target,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.innerNormalCollar,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_map,
      ``ExtendibilityPaper.Geometry.SmoothBoundaryReparametrization.point_normal] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
