import Mathlib
import ExtendibilityPaper.Degree.AnalyticSetup
import ExtendibilityPaper.Degree.CountFormula
import ExtendibilityPaper.Degree.MovingBump
import ExtendibilityPaper.Degree.Exactness

/-!
# Integrality and homotopy invariance of the analytic degree

For a `C²` coercive map `g : F → F` we set `adeg μ g = Φ(g, bump_{0,1})`.

* `adeg_mem_int`: `adeg μ g` is an integer (Sard: regular values are nonempty; at a regular
  value the count formula gives an integer, and `Φ` of a bump does not depend on its centre);
* `adeg_homotopy`: `adeg` is constant along a `C²`, uniformly coercive homotopy;
* `adeg_close`: sublinearly close maps have the same degree;
* `adeg_id`, `adeg_of_not_surjective`: normalisations.
-/

open MeasureTheory Set Metric

namespace ExtendibilityPaper.Degree

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The analytic degree of `g`: `Φ(g, bump_{0,1})`. -/
noncomputable def adeg (μ : Measure F) (g : F → F) : ℝ := Phi μ g (bump μ 0 1)

/-- **Sard.**  A `C¹` self-map of a finite-dimensional space has a regular value. -/
lemma exists_regular_value (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F}
    (hg : ContDiff ℝ 1 g) : ∃ y : F, ∀ x, g x = y → detD g x ≠ 0 := by
  have hz : μ (g '' {x | detD g x = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun x => fderiv ℝ g x) (fun x _ => ?_) (fun x hx => hx)
    exact ((hg.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt
  have hne : (g '' {x | detD g x = 0})ᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have : μ univ = 0 := by rw [← h]; exact hz
    exact (NeZero.ne (μ univ)) this
  obtain ⟨y, hy⟩ := hne
  exact ⟨y, fun x hx hd => hy ⟨x, hd, hx⟩⟩

/-- For a regular value `y`, `adeg` is the signed count of the fibre. -/
lemma adeg_eq_sum_of_regular (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F}
    (hg : ContDiff ℝ 2 g) (hco : Coercive g) {y : F} (hy : ∀ x, g x = y → detD g x ≠ 0) :
    adeg μ g = ∑ x ∈ (finite_preimage_regular (hg.of_le (by norm_num)) hco hy).toFinset,
      ((SignType.sign (detD g x) : SignType) : ℝ) := by
  obtain ⟨ρ₀, hρ₀, h⟩ := Phi_bump_eq_sum_sign μ (hg.of_le (by norm_num)) hco hy
  have hρ : 0 < min (ρ₀ / 2) 1 := lt_min (half_pos hρ₀) one_pos
  have hρ' : min (ρ₀ / 2) 1 < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)
  unfold adeg
  rw [Phi_bump_indep μ hg hco 0 y one_pos hρ]
  exact h _ hρ hρ'

/-- **Integrality.**  The analytic degree of a `C²` coercive map is an integer. -/
theorem adeg_mem_int (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F}
    (hg : ContDiff ℝ 2 g) (hco : Coercive g) : ∃ n : ℤ, adeg μ g = n := by
  obtain ⟨y, hy⟩ := exists_regular_value μ (hg.of_le (by norm_num))
  rw [adeg_eq_sum_of_regular μ hg hco hy]
  refine ⟨∑ x ∈ (finite_preimage_regular (hg.of_le (by norm_num)) hco hy).toFinset,
    ((SignType.sign (detD g x) : SignType) : ℤ), ?_⟩
  push_cast
  rfl

/-- **Homotopy invariance.** -/
theorem adeg_homotopy (μ : Measure F) [μ.IsAddHaarMeasure] {H : ℝ × F → F}
    (hH : ContDiff ℝ 2 H) {a c : ℝ} (ha : 0 < a)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, a * ‖x‖ - c ≤ ‖H (t, x)‖) :
    adeg μ (fun x => H (0, x)) = adeg μ (fun x => H (1, x)) := by
  have hslice : ∀ t : ℝ, ContDiff ℝ 2 (fun x : F => H (t, x)) := fun t =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hcont : ContinuousOn (fun t : ℝ => adeg μ (fun x => H (t, x))) (Icc 0 1) :=
    continuousOn_Phi μ (hH.of_le (by norm_num)) ha hcoer
      (contDiff_bump μ 0 one_pos).continuous (hasCompactSupport_bump μ 0 one_pos)
  have hint : MapsTo (fun t : ℝ => adeg μ (fun x => H (t, x))) (Icc 0 1)
      (range ((↑) : ℤ → ℝ)) := by
    intro t ht
    obtain ⟨n, hn⟩ := adeg_mem_int μ (hslice t) ⟨a, ha, c, hcoer t ht⟩
    exact ⟨n, hn.symm⟩
  exact isPreconnected_Icc.constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range hcont hint
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- **Stability under sublinear perturbation.** -/
theorem adeg_close (μ : Measure F) [μ.IsAddHaarMeasure] {g₀ g₁ : F → F}
    (h₀ : ContDiff ℝ 2 g₀) (h₁ : ContDiff ℝ 2 g₁) {a c δ c' : ℝ} (ha : 0 < a)
    (hco : ∀ x, a * ‖x‖ - c ≤ ‖g₀ x‖) (hδ : δ < a)
    (hclose : ∀ x, ‖g₀ x - g₁ x‖ ≤ δ * ‖x‖ + c') :
    adeg μ g₀ = adeg μ g₁ := by
  set H : ℝ × F → F := fun p => (1 - p.1) • g₀ p.2 + p.1 • g₁ p.2 with hHdef
  have hH : ContDiff ℝ 2 H := by
    refine ContDiff.add (ContDiff.smul (contDiff_const.sub contDiff_fst) ?_)
      (ContDiff.smul contDiff_fst ?_)
    · exact h₀.comp contDiff_snd
    · exact h₁.comp contDiff_snd
  have key := adeg_homotopy μ hH (a := a - δ) (c := c + c') (by linarith) (by
    intro t ht x
    have e : g₀ x - H (t, x) = t • (g₀ x - g₁ x) := by
      simp only [hHdef, smul_sub, sub_smul, one_smul]; abel
    have h2 : ‖g₀ x - H (t, x)‖ ≤ δ * ‖x‖ + c' := by
      rw [e, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖g₀ x - g₁ x‖ ≤ 1 * ‖g₀ x - g₁ x‖ :=
            mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hclose x
    have h3 : ‖g₀ x‖ ≤ ‖H (t, x)‖ + ‖g₀ x - H (t, x)‖ := by
      calc ‖g₀ x‖ = ‖H (t, x) + (g₀ x - H (t, x))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have := hco x
    nlinarith)
  have e0 : (fun x => H (0, x)) = g₀ := by funext x; simp [hHdef]
  have e1 : (fun x => H (1, x)) = g₁ := by funext x; simp [hHdef]
  rwa [e0, e1] at key

/-- **Normalisation.** -/
theorem adeg_id (μ : Measure F) [μ.IsAddHaarMeasure] : adeg μ (id : F → F) = 1 := by
  have hco : Coercive (id : F → F) := ⟨1, one_pos, 0, fun x => by simp⟩
  have h1 : ContDiff ℝ 1 (id : F → F) := contDiff_id
  have hd : ∀ x, detD (id : F → F) x = 1 := fun x => by simp [detD]
  have hy : ∀ x, (id : F → F) x = 0 → detD (id : F → F) x ≠ 0 := fun x _ => by
    rw [hd]; exact one_ne_zero
  rw [adeg_eq_sum_of_regular μ contDiff_id hco hy]
  have : (finite_preimage_regular h1 hco hy).toFinset = {0} := by
    ext x; simp
  rw [this]
  simp [hd]

/-- If `g` misses some value then its degree vanishes. -/
theorem adeg_of_not_surjective (μ : Measure F) [μ.IsAddHaarMeasure] {g : F → F}
    (hg : ContDiff ℝ 2 g) (hco : Coercive g) (hy : ∃ y, y ∉ range g) : adeg μ g = 0 := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨ρ₀, hρ₀, h⟩ := Phi_bump_eq_zero_of_not_mem_range μ (hg.of_le (by norm_num)) hco hy
  have hρ : 0 < min (ρ₀ / 2) 1 := lt_min (half_pos hρ₀) one_pos
  have hρ' : min (ρ₀ / 2) 1 < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)
  unfold adeg
  rw [Phi_bump_indep μ hg hco 0 y one_pos hρ]
  exact h _ hρ hρ'

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.adeg_mem_int,
      ``ExtendibilityPaper.Degree.adeg_homotopy,
      ``ExtendibilityPaper.Degree.adeg_close,
      ``ExtendibilityPaper.Degree.adeg_id,
      ``ExtendibilityPaper.Degree.adeg_of_not_surjective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
