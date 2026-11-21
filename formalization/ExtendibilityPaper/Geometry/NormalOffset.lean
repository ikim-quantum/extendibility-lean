import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Tactic.Linarith

/-! Curvature bounds prevent tangential degeneracy of normal offsets. -/
noncomputable section
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

section LinearEstimate
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The elementary estimate underlying the regularity of parallel hypersurfaces. -/
theorem normalOffset_injective (A B : V →L[ℝ] E) (hA : Function.Injective A)
    {R t : ℝ} (hRt : |t| < R) (hB : ∀ v, R * ‖B v‖ ≤ ‖A v‖) :
    Function.Injective (A + t • B) := by
  intro v w hvw
  have hz : (A + t • B) (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have he : A (v - w) = -(t • B (v - w)) := by
    exact eq_neg_of_add_eq_zero_left hz
  have hn : ‖A (v - w)‖ = |t| * ‖B (v - w)‖ := by
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
  have hb := hB (v - w)
  have hb0 := norm_nonneg (B (v - w))
  have hbn : ‖B (v - w)‖ = 0 := by nlinarith
  have ha0 : A (v - w) = 0 := norm_eq_zero.mp (by rw [hn, hbn, mul_zero])
  apply hA
  exact sub_eq_zero.mp (by simpa only [map_sub] using ha0)

end LinearEstimate

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

theorem boundaryDerivative_injective (f : ImmersedRegion d M N) (x : N) :
    Function.Injective (f.boundaryDerivative x) := by
  have h := mfderiv_comp x (f.map.contMDiff.mdifferentiableAt (by simp))
    (f.boundary.inclusion.contMDiff.mdifferentiableAt (by simp))
  change Function.Injective (mfderiv (𝓡 (d - 1)) (𝓡 d)
    ((f.map : M → Ambient d) ∘ f.boundary.inclusion) x)
  rw [h]
  exact (f.differential_injective _).comp (f.boundary.differential_injective x)

def normalOffset (f : ImmersedRegion d M N) (normal : f.UnitNormal) (t : ℝ) :
    N → Ambient d := fun x => f.boundaryMap x + t • normal.map x

/-- The derivative of an actual normal offset, computed by the manifold chain rule. -/
theorem normalOffset_mfderiv (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (t : ℝ) (x : N) :
    mfderiv (𝓡 (d - 1)) (𝓡 d) (f.normalOffset normal t) x =
      f.boundaryDerivative x + t • normal.derivative x := by
  have hf := f.boundaryMap.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hn := normal.map.contMDiff.mdifferentiableAt (x := x) (by simp)
  change mfderiv (𝓡 (d - 1)) (𝓡 d)
    ((f.boundaryMap : N → Ambient d) + t • (normal.map : N → Ambient d)) x = _
  rw [mfderiv_add hf (hn.const_smul t), const_smul_mfderiv hn t]
  rfl

/-- Every offset strictly inside the curvature radius remains an immersion. -/
theorem CurvatureBound.normalOffset_differential_injective
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R t : ℝ}
    (h : f.CurvatureBound normal R) (ht : |t| < R) (x : N) :
    Function.Injective (mfderiv (𝓡 (d - 1)) (𝓡 d) (f.normalOffset normal t) x) := by
  rw [normalOffset_mfderiv]
  change Function.Injective (f.boundaryDerivative x + t • normal.derivative x)
  intro v w hvw
  have hz : (f.boundaryDerivative x + t • normal.derivative x) (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have he : f.boundaryDerivative x (v - w) = -(t • normal.derivative x (v - w)) :=
    eq_neg_of_add_eq_zero_left hz
  have hn : ‖f.boundaryDerivative x (v - w)‖ =
      |t| * ‖normal.derivative x (v - w)‖ := by
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs]
  have hb := h x (v - w)
  have hb0 := norm_nonneg (normal.derivative x (v - w))
  have hbn : ‖normal.derivative x (v - w)‖ = 0 := by nlinarith
  have ha0 : f.boundaryDerivative x (v - w) = 0 :=
    norm_eq_zero.mp (by rw [hn, hbn, mul_zero])
  apply f.boundaryDerivative_injective x
  exact sub_eq_zero.mp (by simpa only [map_sub] using ha0)

end ImmersedRegion
end ExtendibilityPaper.Geometry
