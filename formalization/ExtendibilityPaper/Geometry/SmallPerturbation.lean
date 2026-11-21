import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Manuscript Lemma `lem:Lipschitz`: a small Lipschitz perturbation of the
identity is invertible, with a quantitative inverse bound. -/
noncomputable section
open scoped NNReal
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E]

theorem perturbation_lower_bound (f : E → E) {c : ℝ≥0}
    (h : LipschitzWith c (fun x => f x - x)) (x y : E) :
    (1 - (c : ℝ)) * dist x y ≤ dist (f x) (f y) := by
  have hh := h.dist_le_mul x y
  have he : x - y = (f x - f y) - ((f x - x) - (f y - y)) := by abel
  have ht : dist x y ≤ dist (f x) (f y) + dist (f x - x) (f y - y) := by
    simp only [dist_eq_norm]
    calc
      ‖x - y‖ = ‖(f x - f y) - ((f x - x) - (f y - y))‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  nlinarith

theorem perturbation_injective (f : E → E) {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => f x - x)) : Function.Injective f := by
  intro x y hxy
  have hh := perturbation_lower_bound f h x y
  rw [hxy, dist_self] at hh
  have hc' : (c : ℝ) < 1 := hc
  have hd := dist_nonneg (x := x) (y := y)
  exact dist_eq_zero.mp (by nlinarith)

theorem perturbation_surjective [CompleteSpace E] (f : E → E) {c : ℝ≥0}
    (hc : c < 1) (h : LipschitzWith c (fun x => f x - x)) : Function.Surjective f := by
  intro y
  let T : E → E := fun x => y - (f x - x)
  have hT : ContractingWith c T := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    calc
      dist (T x) (T z) = dist (f x - x) (f z - z) := by
        simp only [T, dist_eq_norm]
        rw [show (y - (f x - x)) - (y - (f z - z)) =
          -((f x - x) - (f z - z)) by abel, norm_neg]
      _ ≤ _ := h.dist_le_mul x z
  let x := hT.fixedPoint T
  have hx : y - (f x - x) = x := hT.fixedPoint_isFixedPt
  refine ⟨x, ?_⟩
  calc
    f x = (f x - x) + x := (sub_add_cancel _ _).symm
    _ = (f x - x) + (y - (f x - x)) := by rw [hx]
    _ = y := by abel

theorem perturbation_bijective [CompleteSpace E] (f : E → E) {c : ℝ≥0}
    (hc : c < 1) (h : LipschitzWith c (fun x => f x - x)) : Function.Bijective f :=
  ⟨perturbation_injective f hc h, perturbation_surjective f hc h⟩

/-- Quantitative bound, equally usable for the chosen inverse or any two preimages. -/
theorem perturbation_inverse_bound (f : E → E) {c : ℝ≥0} (hc : c < 1)
    (h : LipschitzWith c (fun x => f x - x)) (x y : E) :
    dist x y ≤ (1 - (c : ℝ))⁻¹ * dist (f x) (f y) := by
  have hc' : (c : ℝ) < 1 := hc
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
  simpa only [mul_comm] using perturbation_lower_bound f h x y

end ExtendibilityPaper.Geometry
