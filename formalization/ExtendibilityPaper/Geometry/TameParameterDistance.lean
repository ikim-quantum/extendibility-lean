import ExtendibilityPaper.Geometry.TameParameterMetric
import ExtendibilityPaper.Geometry.TameGrowthBoundaryMetric

/-!
# Stability of the actual intrinsic boundary distance

The distance is the infimum of induced lengths of source paths. Pointwise
comparison of differential norms therefore compares the full extended
distance, including infinite distances between disconnected components.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N]

namespace ImmersedRegion

/-- The intrinsic extended distance is literally the infimum of the ambient
speeds of all C¹ source paths. The source path and its derivative remain on N. -/
theorem boundaryEDist_eq_iInf_ambientSpeed [T3Space N]
    (f : ImmersedRegion d M N) (x y : N) :
    f.boundaryEDist x y =
      ⨅ (γ : Path x y) (_ : ContMDiff (𝓡∂ 1) (𝓡 (d - 1)) 1 γ),
        ∫⁻ t : unitInterval, ENNReal.ofReal ‖f.boundaryDerivative (γ t)
          (mfderiv (𝓡∂ 1) (𝓡 (d - 1)) γ t 1)‖ := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  change Manifold.riemannianEDist (𝓡 (d - 1)) x y = _
  rw [Manifold.riemannianEDist]
  apply iInf_congr
  intro γ
  apply iInf_congr
  intro _
  apply lintegral_congr
  intro t
  rw [← ofReal_norm, f.boundary_tangent_norm]

/-- Positive finite scaling preserves infima, so a global tangent-speed
inequality compares intrinsic extended distances without any finite-distance
or connectedness assumption. -/
theorem mul_boundaryEDist_le_mul_of_boundaryDerivative [T3Space N]
    (f g : ImmersedRegion d M N) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ x (v : TangentSpace (𝓡 (d - 1)) x),
      a * ‖f.boundaryDerivative x v‖ ≤ c * ‖g.boundaryDerivative x v‖)
    (x y : N) :
    ENNReal.ofReal a * f.boundaryEDist x y ≤ ENNReal.ofReal c * g.boundaryEDist x y := by
  rw [f.boundaryEDist_eq_iInf_ambientSpeed, g.boundaryEDist_eq_iInf_ambientSpeed]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  apply iInf_mono
  intro γ
  apply iInf_mono
  intro _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  simpa only [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hc.le] using
    ENNReal.ofReal_le_ofReal (h (γ t) (mfderiv (𝓡∂ 1) (𝓡 (d - 1)) γ t 1))

end ImmersedRegion

namespace TameParameterSpace.Point
variable [IsManifold (𝓡∂ d) ∞ M]
  {b : SmoothBoundary d M N} {R : ℝ}

omit [IsManifold (𝓡 (d - 1)) ∞ N] [IsManifold (𝓡∂ d) ∞ M] in
/-- The boundary differential factors through the fixed source inclusion. -/
theorem boundaryDerivative_eq (p : Point b R) (x : N)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    p.f.boundaryDerivative x v =
      p.differential (b.inclusion x) (mfderiv (𝓡 (d - 1)) (𝓡∂ d) b.inclusion x v) := by
  have hc := mfderiv_comp x (p.f.map.contMDiff.mdifferentiableAt (by simp))
    (p.f.boundary.inclusion.contMDiff.mdifferentiableAt (by simp))
  change mfderiv (𝓡 (d - 1)) (𝓡 d)
    ((p.f.map : M → Ambient d) ∘ p.f.boundary.inclusion) x v = _
  rw [hc]
  change p.differential (p.f.boundary.inclusion x)
    (mfderiv (𝓡 (d - 1)) (𝓡∂ d) p.f.boundary.inclusion x v) = _
  rw [p.boundary_eq]

omit [IsManifold (𝓡 (d - 1)) ∞ N] [IsManifold (𝓡∂ d) ∞ M] in
/-- Ambient differential comparison also compares all boundary tangent
directions, because every parameter has the same boundary inclusion. -/
theorem boundaryDerivative_norm_compare (p q : Point b R) {ε : ℝ}
    (h : ∀ x (v : TangentSpace (𝓡∂ d) x),
      (1 - ε) * ‖p.differential x v‖ ≤ ‖q.differential x v‖ ∧
      ‖q.differential x v‖ ≤ (1 + ε) * ‖p.differential x v‖)
    (x : N) (v : TangentSpace (𝓡 (d - 1)) x) :
    (1 - ε) * ‖p.f.boundaryDerivative x v‖ ≤ ‖q.f.boundaryDerivative x v‖ ∧
      ‖q.f.boundaryDerivative x v‖ ≤ (1 + ε) * ‖p.f.boundaryDerivative x v‖ := by
  rw [p.boundaryDerivative_eq, q.boundaryDerivative_eq]
  exact h _ _

omit [IsManifold (𝓡∂ d) ∞ M] in
/-- The same differential comparison controls the actual intrinsic source
distance, with infinite values allowed. -/
theorem boundaryEDist_compare_of_differential [T3Space N]
    (p q : Point b R) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h : ∀ x (v : TangentSpace (𝓡∂ d) x),
      (1 - ε) * ‖p.differential x v‖ ≤ ‖q.differential x v‖ ∧
      ‖q.differential x v‖ ≤ (1 + ε) * ‖p.differential x v‖)
    (x y : N) :
    ENNReal.ofReal (1 - ε) * p.f.boundaryEDist x y ≤ q.f.boundaryEDist x y ∧
      q.f.boundaryEDist x y ≤ ENNReal.ofReal (1 + ε) * p.f.boundaryEDist x y := by
  constructor
  · simpa only [ENNReal.ofReal_one, one_mul] using
      p.f.mul_boundaryEDist_le_mul_of_boundaryDerivative q.f (sub_pos.mpr hε1) zero_lt_one
        (fun x v ↦ by simpa only [one_mul] using (p.boundaryDerivative_norm_compare q h x v).1) x y
  · simpa only [ENNReal.ofReal_one, one_mul] using
      q.f.mul_boundaryEDist_le_mul_of_boundaryDerivative p.f zero_lt_one (by linarith : 0 < 1 + ε)
        (fun x v ↦ by simpa only [one_mul] using (p.boundaryDerivative_norm_compare q h x v).2) x y

/-- A single open C¹ neighborhood uniformly compares every pair of boundary
points in the genuine induced extended metric. -/
theorem exists_open_boundaryEDist_compare [CompactSpace M] [T3Space N]
    (p : Point b R) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ U : Set (Point b R), IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, ∀ x y : N,
      ENNReal.ofReal (1 - ε) * p.f.boundaryEDist x y ≤ q.f.boundaryEDist x y ∧
        q.f.boundaryEDist x y ≤ ENNReal.ofReal (1 + ε) * p.f.boundaryEDist x y := by
  obtain ⟨U, hUopen, hpU, hU⟩ := p.exists_open_differential_norm_compare hε
  exact ⟨U, hUopen, hpU, fun q hq x y ↦
    p.boundaryEDist_compare_of_differential q hε hε1 (hU q hq) x y⟩

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryEDist_eq_iInf_ambientSpeed,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.mul_boundaryEDist_le_mul_of_boundaryDerivative,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.boundaryDerivative_eq,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.boundaryDerivative_norm_compare,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.boundaryEDist_compare_of_differential,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_boundaryEDist_compare] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
