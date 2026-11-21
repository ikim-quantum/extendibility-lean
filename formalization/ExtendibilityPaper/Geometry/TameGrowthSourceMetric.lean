import ExtendibilityPaper.Geometry.NormalOffset
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The immersion's pullback inner product on the source boundary

The tangent inner product is the ambient Euclidean inner product applied to
the immersion derivative. Injectivity of that derivative makes this a
positive-definite inner product on each source tangent space, even when
distinct source points have the same ambient image.
-/

noncomputable section

open Set Filter Bornology ContinuousLinearMap
open scoped Manifold ContDiff Topology ENNReal

namespace ExtendibilityPaper.Geometry

section Linear

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pull back the ambient scalar product along a linear injection. -/
def pullbackInner (A : V →L[ℝ] E) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ (E := E)).bilinearComp A A

@[simp]
theorem pullbackInner_apply (A : V →L[ℝ] E) (v w : V) :
    pullbackInner A v w = inner ℝ (A v) (A w) := rfl

theorem pullbackInner_pos (A : V →L[ℝ] E) (hA : Function.Injective A)
    (v : V) (hv : v ≠ 0) : 0 < pullbackInner A v v := by
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  apply hA
  simpa using h

/-- The pulled-back unit ball is bounded in the original tangent topology.
This supplies the compatibility field required by Mathlib's metric bundle. -/
theorem pullbackInner_unitBall_isVonNBounded (A : V →L[ℝ] E)
    [FiniteDimensional ℝ V] (hA : Function.Injective A) :
    IsVonNBounded ℝ {v : V | pullbackInner A v v < 1} := by
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  rw [NormedSpace.isVonNBounded_iff]
  apply (hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : E)) (r := 1))).subset
  intro v hv
  change A v ∈ Metric.ball (0 : E) 1
  rw [Metric.mem_ball, dist_zero_right]
  change inner ℝ (A v) (A v) < 1 at hv
  rw [real_inner_self_eq_norm_sq] at hv
  nlinarith [norm_nonneg (A v)]

end Linear

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]

namespace ImmersedRegion

-- Temporary model norms are used only to construct bounded bilinear forms.
-- The resulting metric records the original tangent topology explicitly.
local instance tangentModelNorm (x : N) : NormedAddCommGroup (TangentSpace (𝓡 (d - 1)) x) :=
  inferInstanceAs (NormedAddCommGroup (Ambient (d - 1)))

local instance tangentModelNormedSpace (x : N) :
    NormedSpace ℝ (TangentSpace (𝓡 (d - 1)) x) :=
  inferInstanceAs (NormedSpace ℝ (Ambient (d - 1)))

/-- The actual pullback Euclidean scalar product on each source tangent
space. This preserves the existing fiber topology. -/
def boundaryRiemannianMetric (f : ImmersedRegion d M N) :
    Bundle.RiemannianMetric (TangentSpace (𝓡 (d - 1)) : N → Type) where
  inner x := pullbackInner (f.boundaryDerivative x)
  symm x v w := by
    simp only [pullbackInner_apply]
    exact real_inner_comm _ _
  pos x v hv := pullbackInner_pos _ (f.boundaryDerivative_injective x) v hv
  continuousAt x :=
    ((f.boundaryDerivative x).continuous.inner (f.boundaryDerivative x).continuous).continuousAt
  isVonNBounded x :=
    pullbackInner_unitBall_isVonNBounded _ (f.boundaryDerivative_injective x)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
@[simp]
theorem boundaryRiemannianMetric_inner (f : ImmersedRegion d M N) (x : N)
    (v w : TangentSpace (𝓡 (d - 1)) x) :
    f.boundaryRiemannianMetric.inner x v w =
      inner ℝ (f.boundaryDerivative x v) (f.boundaryDerivative x w) := rfl

/-- Continuity of the pullback form as a section of the bilinear-form bundle. -/
theorem boundaryRiemannianMetric_continuous (f : ImmersedRegion d M N) :
    Continuous (fun x ↦ Bundle.TotalSpace.mk'
      (Ambient (d - 1) →L[ℝ] Ambient (d - 1) →L[ℝ] ℝ) x
      (f.boundaryRiemannianMetric.inner x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  let D := inTangentCoordinates (𝓡 (d - 1)) (𝓡 d) id
    (f.boundaryMap : N → Ambient d) (fun z ↦ f.boundaryDerivative z) x
  have hD : ContinuousAt D x :=
    ((f.boundaryMap.contMDiff x).mfderiv_const (m := 0) (by simp)).continuousAt
  have hform : ContinuousAt (fun z ↦ pullbackInner (D z)) x := by
    unfold pullbackInner ContinuousLinearMap.bilinearComp
    exact (ContinuousLinearMap.flipₗᵢ ℝ (Ambient (d - 1)) (Ambient (d - 1)) ℝ).continuous.continuousAt.comp
      (((ContinuousLinearMap.flipₗᵢ ℝ (Ambient (d - 1)) (Ambient d) ℝ).continuous.continuousAt.comp
        (continuousAt_const.clm_comp hD)).clm_comp hD)
  apply hform.congr_of_eventuallyEq
  filter_upwards [(chartAt (Ambient (d - 1)) x).open_source.mem_nhds
    (mem_chart_source (Ambient (d - 1)) x)] with z hz
  ext v w
  rw [inCoordinates_apply_eq₂ (by exact hz) (by exact hz) (by exact Set.mem_univ z)]
  simp only [boundaryRiemannianMetric_inner, pullbackInner_apply]
  simp [D, inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  change inner ℝ (f.boundaryDerivative z
    ((trivializationAt (Ambient (d - 1)) (TangentSpace (𝓡 (d - 1))) x).symm z v))
    (f.boundaryDerivative z
    ((trivializationAt (Ambient (d - 1)) (TangentSpace (𝓡 (d - 1))) x).symm z w)) =
    inner ℝ (f.boundaryDerivative z
    (((trivializationAt (Ambient (d - 1)) (TangentSpace (𝓡 (d - 1))) x).symmL ℝ z) v))
    (f.boundaryDerivative z
    (((trivializationAt (Ambient (d - 1)) (TangentSpace (𝓡 (d - 1))) x).symmL ℝ z) w))
  rw [Bundle.Trivialization.symmL_apply _ (by exact hz),
    Bundle.Trivialization.symmL_apply _ (by exact hz)]

/-- The pullback Euclidean metric varies continuously along the boundary. -/
def boundaryContinuousRiemannianMetric (f : ImmersedRegion d M N) :
    Bundle.ContinuousRiemannianMetric (Ambient (d - 1))
      (TangentSpace (𝓡 (d - 1)) : N → Type) where
  inner := f.boundaryRiemannianMetric.inner
  symm := f.boundaryRiemannianMetric.symm
  pos := f.boundaryRiemannianMetric.pos
  isVonNBounded := f.boundaryRiemannianMetric.isVonNBounded
  continuous := f.boundaryRiemannianMetric_continuous

end ImmersedRegion

namespace ImmersedRegion

open scoped Bundle

/-- The Riemannian bundle obtained from the actual immersion derivative. -/
@[reducible]
def boundaryRiemannianBundle (f : ImmersedRegion d M N) :
    Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
  ⟨f.boundaryContinuousRiemannianMetric.toRiemannianMetric⟩

/-- Riemannian length on the source boundary, with its original topology.
Unlike ambient image distance, this separates different source points.
Its value can be infinite between disconnected components. -/
@[reducible]
def boundaryEMetricSpace [T3Space N] (f : ImmersedRegion d M N) : EMetricSpace N :=
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  EMetricSpace.ofRiemannianMetric (𝓡 (d - 1)) N

/-- The distance construction preserves the given source topology exactly. -/
theorem boundaryEMetricSpace_topology [T3Space N] (f : ImmersedRegion d M N) :
    f.boundaryEMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace N) := rfl

/-- The intrinsic extended distance induced by the immersion. -/
def boundaryEDist [T3Space N] (f : ImmersedRegion d M N) (x y : N) : ℝ≥0∞ :=
  letI := f.boundaryEMetricSpace
  edist x y

@[simp]
theorem boundaryEDist_eq_zero [T3Space N] (f : ImmersedRegion d M N) (x y : N) :
    f.boundaryEDist x y = 0 ↔ x = y := by
  let : EMetricSpace N := f.boundaryEMetricSpace
  exact edist_eq_zero

/-- Under the induced bundle metric, tangent norm is exactly ambient speed. -/
theorem boundary_tangent_norm (f : ImmersedRegion d M N) (x : N)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
      f.boundaryRiemannianBundle
    ‖v‖ = ‖f.boundaryDerivative x v‖ := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  rw [norm_eq_sqrt_real_inner]
  change Real.sqrt (inner ℝ (f.boundaryDerivative x v) (f.boundaryDerivative x v)) = _
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Source distance is bounded by the integral of the actual ambient speed
along any continuously differentiable source path. -/
theorem boundaryEDist_le_lintegral_ambientSpeed [T3Space N]
    (f : ImmersedRegion d M N) {curve : ℝ → N} {a b : ℝ}
    (hcurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) 1 curve (Icc a b))
    (hab : a ≤ b) :
    f.boundaryEDist (curve a) (curve b) ≤
      ∫⁻ t in Icc a b, ENNReal.ofReal ‖f.boundaryDerivative (curve t)
        ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc a b) t) 1)‖ := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  change Manifold.riemannianEDist (𝓡 (d - 1)) (curve a) (curve b) ≤ _
  apply (Manifold.riemannianEDist_le_pathELength hcurve rfl rfl hab).trans_eq
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [← ofReal_norm]
  congr 1
  exact f.boundary_tangent_norm _ _

/-- A uniform ambient speed bound controls source distance as well. -/
theorem boundaryEDist_le_of_ambientSpeed [T3Space N]
    (f : ImmersedRegion d M N) {curve : ℝ → N} {a b speed : ℝ}
    (hcurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) 1 curve (Icc a b))
    (hab : a ≤ b) (hspeed_nonneg : 0 ≤ speed)
    (hspeed : ∀ t ∈ Icc a b, ‖f.boundaryDerivative (curve t)
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (d - 1)) curve (Icc a b) t) 1)‖ ≤ speed) :
    f.boundaryEDist (curve a) (curve b) ≤ ENNReal.ofReal (speed * (b - a)) := by
  apply (f.boundaryEDist_le_lintegral_ambientSpeed hcurve hab).trans
  calc
    _ ≤ ∫⁻ _t in Icc a b, ENNReal.ofReal speed :=
      MeasureTheory.setLIntegral_mono' measurableSet_Icc
        (fun t ht ↦ ENNReal.ofReal_le_ofReal (hspeed t ht))
    _ = _ := by simp [Real.volume_Icc, ENNReal.ofReal_mul hspeed_nonneg]

end ImmersedRegion

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryEMetricSpace,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryEDist_eq_zero,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundary_tangent_norm,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryEDist_le_of_ambientSpeed] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
