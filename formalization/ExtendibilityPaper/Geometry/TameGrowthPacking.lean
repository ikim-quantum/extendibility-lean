import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean packing bound for tame growth

Disjoint radius-half balls around separated centers give a cardinality bound
by comparison of Haar volumes. This generalizes the argument of mathlib's
`Besicovitch.card_le_of_separated` from radius two to an arbitrary radius.
Translation and rescaling then make the bound independent of the length scale.
-/

noncomputable section

open Metric Set Module MeasureTheory
open scoped ENNReal

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]

open scoped Function in
/-- A unit-separated family in the radius-`K` ball has at most `(2*K+1)^dim`
centers. The proof applies to every finite-dimensional real normed space. -/
theorem card_le_pow_of_unit_separated (s : Finset E) (K : ℝ) (hK : 0 ≤ K)
    (hs : ∀ x ∈ s, ‖x‖ ≤ K)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖) :
    (s.card : ℝ) ≤ (2 * K + 1) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1 / 2
  let r : ℝ := K + 1 / 2
  have hδ : 0 < δ := by norm_num [δ]
  have hr : 0 < r := by dsimp [r]; linarith
  set U := ⋃ x ∈ s, ball (x : E) δ with hU
  have hdisj : Set.Pairwise (s : Set E) (Disjoint on fun x => ball (x : E) δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    convert hsep x hx y hy hxy using 1
    norm_num [δ]
  have hsub : U ⊆ ball (0 : E) r := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    rw [dist_zero_right]
    dsimp [δ, r]
    linarith [hs x hx]
  have hvol :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      _ = μ U := by
        rw [hU, measure_biUnion_finset hdisj fun x _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hδ]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) r) := measure_mono hsub
      _ = _ := by simp only [μ.addHaar_ball_of_pos _ hr]
  have hvol' :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) ≤
        ENNReal.ofReal (r ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 hvol
  have hreal : (s.card : ℝ) * δ ^ finrank ℝ E ≤ r ^ finrank ℝ E := by
    have h := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hr.le _) hvol'
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] using h
  have hfactor : r ^ finrank ℝ E = (2 * K + 1) ^ finrank ℝ E * δ ^ finrank ℝ E := by
    rw [← mul_pow]
    congr 1
    dsimp [r, δ]
    ring
  rw [hfactor] at hreal
  exact (mul_le_mul_iff_left₀ (pow_pos hδ _)).1 hreal

/-- Scale-invariant packing in a ball: only dimension and the ratio of outer
radius to separation appear in the cardinality bound. -/
theorem card_le_pow_of_separated (s : Finset E) (p : E) {a b K : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hb : b ≤ K * a)
    (hs : ∀ x ∈ s, dist x p ≤ b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) :
    (s.card : ℝ) ≤ (2 * K + 1) ^ finrank ℝ E := by
  classical
  let f : E → E := fun x => a⁻¹ • (x - p)
  have hf : Function.Injective f := by
    intro x y h
    have h' : x - p = y - p := smul_right_injective E (inv_ne_zero ha.ne') h
    exact sub_left_injective h'
  have hnorm : ∀ x ∈ s.image f, ‖x‖ ≤ K := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    dsimp [f]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← dist_eq_norm]
    have h := (hs y hy).trans hb
    calc
      a⁻¹ * dist y p ≤ a⁻¹ * (K * a) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)
      _ = K := by field_simp
  have hsep' : ∀ x ∈ s.image f, ∀ y ∈ s.image f, x ≠ y → 1 ≤ ‖x - y‖ := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have huv : u ≠ v := fun h => hxy (congrArg f h)
    change 1 ≤ ‖a⁻¹ • (u - p) - a⁻¹ • (v - p)‖
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← dist_eq_norm]
    calc
      1 = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
      _ ≤ a⁻¹ * dist u v := mul_le_mul_of_nonneg_left (hsep u hu v hv huv)
        (inv_nonneg.mpr ha.le)
  have h := card_le_pow_of_unit_separated (s.image f) K hK hnorm hsep'
  simpa only [Finset.card_image_of_injective s hf] using h

/-- An explicit dimension-only bound for a fixed radius-to-separation ratio. -/
def packingBound (d : ℕ) (K : ℝ) : ℕ := ⌈(2 * K + 1) ^ d⌉₊

/-- Euclidean packing lemma used for the bounded number of intersecting growth
balls. Neither the center nor the length scale occurs in `packingBound`. -/
theorem euclidean_card_le_packingBound (d : ℕ)
    (s : Finset (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d))
    {a b K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : b ≤ K * a)
    (hs : ∀ x ∈ s, dist x p ≤ b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ dist x y) :
    s.card ≤ packingBound d K := by
  have h := card_le_pow_of_separated s p ha hK hb hs hsep
  simp only [finrank_euclideanSpace_fin] at h
  exact_mod_cast h.trans (Nat.le_ceil _)

/-- Packing also bounds a finite indexed family; positive separation proves
that distinct indices cannot encode the same center. -/
theorem euclidean_index_card_le_packingBound {V : Type*} (d : ℕ)
    (s : Finset V) (p : V → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d)) {a b K : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hb : b ≤ K * a)
    (hs : ∀ v ∈ s, dist (p v) center ≤ b)
    (hsep : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → a ≤ dist (p v) (p w)) :
    s.card ≤ packingBound d K := by
  classical
  have hinj : Set.InjOn p s := by
    intro v hv w hw hp
    by_contra hne
    have h := hsep v hv w hw hne
    rw [hp, dist_self] at h
    exact (not_le_of_gt ha) h
  have himage : ∀ x ∈ s.image p, dist x center ≤ b := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact hs v hv
  have hsepimage : ∀ x ∈ s.image p, ∀ y ∈ s.image p, x ≠ y → a ≤ dist x y := by
    intro x hx y hy hne
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    exact hsep v hv w hw (fun h => hne (congrArg p h))
  have h := euclidean_card_le_packingBound d (s.image p) center ha hK hb himage hsepimage
  rwa [Finset.card_image_of_injOn hinj] at h

/-- Every center has only dimension-boundedly many neighbors within a fixed
multiple of the separation distance. This is the degree bound for coloring
independent growth layers, including the center itself. -/
theorem euclidean_close_filter_card_le_packingBound {V : Type*}
    [Fintype V] [DecidableEq V] (d : ℕ) (p : V → EuclideanSpace ℝ (Fin d))
    {a b K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hb : b ≤ K * a)
    (hsep : ∀ v w, v ≠ w → a ≤ dist (p v) (p w)) (v : V) :
    (Finset.univ.filter (fun w => dist (p v) (p w) < b)).card ≤ packingBound d K := by
  apply euclidean_index_card_le_packingBound d _ p (p v) ha hK hb
  · intro w hw
    exact (dist_comm (p w) (p v)).trans_le (Finset.mem_filter.mp hw).2.le
  · intro x hx y hy hxy
    exact hsep x y hxy

end ExtendibilityPaper.Geometry
