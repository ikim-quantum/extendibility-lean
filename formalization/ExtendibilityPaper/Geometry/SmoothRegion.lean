import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Immersed regions, normal curvature, and genuine collars

These are differential-geometric data, not a package of assumed recovery or
transport conclusions. Source occurrences remain distinct under the immersion.
For the main compact-region theorem, compactness is imposed on the source M.
-/

noncomputable section
open scoped Manifold ContDiff
open Set

namespace ExtendibilityPaper.Geometry

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable (d : ℕ) [NeZero d]
variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable (N : Type*) [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- A smooth boundary parametrization, with the actual manifold boundary as image. -/
structure SmoothBoundary where
  inclusion : C^∞⟮𝓡 (d - 1), N; 𝓡∂ d, M⟯
  embedding : Topology.IsEmbedding inclusion
  range_eq : Set.range inclusion = (𝓡∂ d).boundary M
  differential_injective : ∀ x,
    Function.Injective (mfderiv (𝓡 (d - 1)) (𝓡∂ d) inclusion x)

/-- A smooth immersion of a source manifold with its specified smooth boundary. -/
structure ImmersedRegion where
  boundary : SmoothBoundary d M N
  map : C^∞⟮𝓡∂ d, M; 𝓡 d, Ambient d⟯
  differential_injective : ∀ x, Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) map x)

variable {d M N}
namespace ImmersedRegion

def boundaryMap (f : ImmersedRegion d M N) : C^∞⟮𝓡 (d - 1), N; 𝓡 d, Ambient d⟯ :=
  f.map.comp f.boundary.inclusion

/-- An ambient-valued derivative, using the canonical tangent coordinates of Euclidean space. -/
abbrev boundaryDerivative (f : ImmersedRegion d M N) (x : N) :
    TangentSpace (𝓡 (d - 1)) x →L[ℝ] Ambient d :=
  mfderiv (𝓡 (d - 1)) (𝓡 d) f.boundaryMap x

structure UnitNormal (f : ImmersedRegion d M N) where
  map : C^∞⟮𝓡 (d - 1), N; 𝓡 d, Ambient d⟯
  norm_one : ∀ x, ‖map x‖ = 1
  orthogonal : ∀ x (v : TangentSpace (𝓡 (d - 1)) x),
    inner ℝ (f.boundaryDerivative x v) (map x) = 0

abbrev UnitNormal.derivative {f : ImmersedRegion d M N} (normal : f.UnitNormal) (x : N) :
    TangentSpace (𝓡 (d - 1)) x →L[ℝ] Ambient d :=
  mfderiv (𝓡 (d - 1)) (𝓡 d) normal.map x

/-- The shape-operator bound expressed without a chosen coordinate frame. -/
def CurvatureBound (f : ImmersedRegion d M N) (normal : f.UnitNormal) (R : ℝ) : Prop :=
  ∀ x (v : TangentSpace (𝓡 (d - 1)) x),
    R * ‖normal.derivative x v‖ ≤ ‖f.boundaryDerivative x v‖

/-- Nonnegative inward normal distance in a one-dimensional half-space. -/
def collarParameter (p : N × EuclideanHalfSpace 1) : ℝ := p.2.val 0

omit [TopologicalSpace N] in
@[simp] theorem collarParameter_nonneg (p : N × EuclideanHalfSpace 1) :
    0 ≤ collarParameter p := p.2.property

omit [TopologicalSpace N] in
@[simp] theorem collarParameter_zero (x : N) :
    collarParameter (x, (0 : EuclideanHalfSpace 1)) = 0 := rfl

/-- A genuine smooth inward collar, not just a chosen set with a depth function. -/
structure InnerNormalCollar (f : ImmersedRegion d M N) (normal : f.UnitNormal) (R : ℝ) where
  chart : OpenPartialHomeomorph (N × EuclideanHalfSpace 1) M
  source_eq : chart.source = {p | collarParameter p < R}
  smooth : ContMDiffOn ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ chart chart.source
  smooth_symm : ContMDiffOn (𝓡∂ d) ((𝓡 (d - 1)).prod (𝓡∂ 1)) ∞ chart.symm chart.target
  boundary_eq : ∀ x, chart (x, 0) = f.boundary.inclusion x
  normal_formula : ∀ p ∈ chart.source,
    f.map (chart p) = f.boundaryMap p.1 - collarParameter p • normal.map p.1

/-- Tameness records exactly normal curvature and an inward collar at scale R. -/
def IsTame (f : ImmersedRegion d M N) (R : ℝ) : Prop :=
  0 < R ∧ ∃ normal : f.UnitNormal,
    f.CurvatureBound normal R ∧ Nonempty (f.InnerNormalCollar normal R)

theorem CurvatureBound.mono {f : ImmersedRegion d M N} {normal : f.UnitNormal}
    {r R : ℝ} (h : f.CurvatureBound normal R) (hr : r ≤ R) :
    f.CurvatureBound normal r := by
  intro x v
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (h x v)

/-- Inward distance has its actual Euclidean length along each normal segment. -/
theorem InnerNormalCollar.dist_boundary {f : ImmersedRegion d M N}
    {normal : f.UnitNormal} {R : ℝ} (u : f.InnerNormalCollar normal R)
    (p : N × EuclideanHalfSpace 1) (hp : p ∈ u.chart.source) :
    dist (f.map (u.chart p)) (f.boundaryMap p.1) = collarParameter p := by
  rw [u.normal_formula p hp, dist_eq_norm, sub_sub_cancel_left, norm_neg,
    norm_smul, normal.norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (collarParameter_nonneg p)]

end ImmersedRegion
end ExtendibilityPaper.Geometry
