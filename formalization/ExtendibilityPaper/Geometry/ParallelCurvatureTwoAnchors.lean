import ExtendibilityPaper.Geometry.NormalOffsetCurvature
import Mathlib.Tactic

/-!
# Uniform parallel-curvature bounds from two actual anchor slices

If the parallel slices at inward depths `R` and `2R` both have curvature
radius `R`, every intermediate slice has curvature radius at least `R / 2`.
The proof uses the nearer anchor and the triangle inequality. It requires
neither a global two-sided tube nor a constructed truncated source region.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ParallelCurvature

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Moving a derivative slice by `s-c` loses at most that amount of its
curvature-radius estimate. -/
theorem lower_bound_from_anchor {a b : E} {R c s : ℝ}
    (hanchor : R * ‖b‖ ≤ ‖a - c • b‖) :
    (R - |s - c|) * ‖b‖ ≤ ‖a - s • b‖ := by
  have he : a - c • b = (a - s • b) + (s - c) • b := by module
  have ht : ‖a - c • b‖ ≤ ‖a - s • b‖ + |s - c| * ‖b‖ := by
    rw [he]
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_add_le (a - s • b) ((s - c) • b)
  nlinarith

/-- The two endpoint estimates give a uniform half-radius estimate
throughout the full interval between them. -/
theorem two_anchor_lower_bound {a b : E} {R s : ℝ}
    (hfirst : R * ‖b‖ ≤ ‖a - R • b‖)
    (hlast : R * ‖b‖ ≤ ‖a - (2 * R) • b‖)
    (hs : R ≤ s) (hs' : s ≤ 2 * R) :
    (R / 2) * ‖b‖ ≤ ‖a - s • b‖ := by
  by_cases hmid : s ≤ 3 * R / 2
  · have hdist : |s - R| ≤ R / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs)]
      linarith
    exact (mul_le_mul_of_nonneg_right (by linarith : R / 2 ≤ R - |s - R|)
      (norm_nonneg b)).trans (lower_bound_from_anchor hfirst)
  · have hdist : |s - 2 * R| ≤ R / 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hs')]
      linarith
    exact (mul_le_mul_of_nonneg_right (by linarith : R / 2 ≤ R - |s - 2 * R|)
      (norm_nonneg b)).trans (lower_bound_from_anchor hlast)

/-- The same estimate for actual continuous linear derivative operators. -/
theorem two_anchor_operator_bound {A B : V →L[ℝ] E} {R s : ℝ}
    (hfirst : ∀ v, R * ‖B v‖ ≤ ‖(A - R • B) v‖)
    (hlast : ∀ v, R * ‖B v‖ ≤ ‖(A - (2 * R) • B) v‖)
    (hs : R ≤ s) (hs' : s ≤ 2 * R) (v : V) :
    (R / 2) * ‖B v‖ ≤ ‖(A - s • B) v‖ :=
  two_anchor_lower_bound (hfirst v) (hlast v) hs hs'

/-- No intermediate derivative can gain a kernel: its curvature estimate
first forces the normal derivative to vanish, then anchor injectivity applies. -/
theorem two_anchor_operator_injective {A B : V →L[ℝ] E} {R s : ℝ}
    (hR : 0 < R) (hfirst : ∀ v, R * ‖B v‖ ≤ ‖(A - R • B) v‖)
    (hlast : ∀ v, R * ‖B v‖ ≤ ‖(A - (2 * R) • B) v‖)
    (hinj : Function.Injective (A - R • B))
    (hs : R ≤ s) (hs' : s ≤ 2 * R) : Function.Injective (A - s • B) := by
  intro v w hvw
  have hz : (A - s • B) (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have hb := two_anchor_operator_bound hfirst hlast hs hs' (v - w)
  rw [hz, norm_zero] at hb
  have hBzero : B (v - w) = 0 := by
    apply norm_eq_zero.mp
    have hp : 0 < R / 2 := half_pos hR
    exact le_antisymm (by nlinarith) (norm_nonneg _)
  have hB : B v = B w := by
    rwa [map_sub, sub_eq_zero] at hBzero
  have hA : A v = A w := by
    simp only [sub_apply, smul_apply] at hvw
    rw [hB] at hvw
    exact (sub_left_inj).mp hvw
  apply hinj
  simp only [sub_apply, smul_apply, hA, hB]

end ExtendibilityPaper.Geometry.ParallelCurvature

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- The uniform estimate on the literal parallel hypersurfaces at inward
depths between the two controlled slices. -/
theorem normalOffset_two_anchor_curvature (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R s : ℝ}
    (hfirst : ∀ x v, R * ‖normal.derivative x v‖ ≤
      ‖f.normalOffsetDerivative normal (-R) x v‖)
    (hlast : ∀ x v, R * ‖normal.derivative x v‖ ≤
      ‖f.normalOffsetDerivative normal (-(2 * R)) x v‖)
    (hs : R ≤ s) (hs' : s ≤ 2 * R) (x : N)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    (R / 2) * ‖normal.derivative x v‖ ≤
      ‖f.normalOffsetDerivative normal (-s) x v‖ := by
  let B : TangentSpace (𝓡 (d - 1)) x →L[ℝ] Ambient d := normal.derivative x
  have he (t : ℝ) : f.normalOffsetDerivative normal (-t) x =
      f.boundaryDerivative x - t • B := by
    rw [normalOffsetDerivative_eq]
    change f.boundaryDerivative x + (-t) • B = f.boundaryDerivative x - t • B
    module
  rw [he]
  change (R / 2) * ‖B v‖ ≤ ‖f.boundaryDerivative x v - s • B v‖
  apply ParallelCurvature.two_anchor_lower_bound (hs := hs) (hs' := hs')
  · simpa only [he, sub_apply, smul_apply] using hfirst x v
  · simpa only [he, sub_apply, smul_apply] using hlast x v

/-- The actual intermediate parallel derivatives are injective as soon
as the first anchor derivative is injective and the radius is positive. -/
theorem normalOffset_two_anchor_injective (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R s : ℝ} (hR : 0 < R)
    (hfirst : ∀ x v, R * ‖normal.derivative x v‖ ≤
      ‖f.normalOffsetDerivative normal (-R) x v‖)
    (hlast : ∀ x v, R * ‖normal.derivative x v‖ ≤
      ‖f.normalOffsetDerivative normal (-(2 * R)) x v‖)
    (hinj : ∀ x, Function.Injective (f.normalOffsetDerivative normal (-R) x))
    (hs : R ≤ s) (hs' : s ≤ 2 * R) (x : N) :
    Function.Injective (f.normalOffsetDerivative normal (-s) x) := by
  let B : TangentSpace (𝓡 (d - 1)) x →L[ℝ] Ambient d := normal.derivative x
  have he (t : ℝ) : f.normalOffsetDerivative normal (-t) x =
      f.boundaryDerivative x - t • B := by
    rw [normalOffsetDerivative_eq]
    change f.boundaryDerivative x + (-t) • B = f.boundaryDerivative x - t • B
    module
  intro v w hvw
  have hz : f.normalOffsetDerivative normal (-s) x (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hb := f.normalOffset_two_anchor_curvature normal hfirst hlast hs hs' x (v - w)
  rw [hz, norm_zero] at hb
  have hBzero : B (v - w) = 0 := by
    apply norm_eq_zero.mp
    have hp : 0 < R / 2 := half_pos hR
    exact le_antisymm (by nlinarith) (norm_nonneg _)
  have hz' : f.normalOffsetDerivative normal (-R) x (v - w) = 0 := by
    rw [he] at hz ⊢
    simpa only [sub_apply, smul_apply, hBzero, smul_zero, sub_zero] using hz
  apply sub_eq_zero.mp
  apply hinj x
  simpa only [map_zero] using hz'

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ParallelCurvature.lower_bound_from_anchor,
      ``ExtendibilityPaper.Geometry.ParallelCurvature.two_anchor_lower_bound,
      ``ExtendibilityPaper.Geometry.ParallelCurvature.two_anchor_operator_bound,
      ``ExtendibilityPaper.Geometry.ParallelCurvature.two_anchor_operator_injective,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffset_two_anchor_curvature,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.normalOffset_two_anchor_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
