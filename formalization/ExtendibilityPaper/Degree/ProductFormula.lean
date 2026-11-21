import Mathlib
import ExtendibilityPaper.Degree.SphereDegree

/-!
# The product formula for the sphere degree

We prove `sdeg (f.comp g) = sdeg f * sdeg g` for self-maps of the unit sphere of a
finite-dimensional real normed space.

The proof has two parts.

* `adeg_comp`: for `C²` coercive maps `f, g` with coercive composite, `adeg (f ∘ g) =
  adeg f * adeg g`.  Take a common regular value `q` of `f` and `f ∘ g` (Sard, applied twice);
  every `y ∈ f⁻¹ q` is then a regular value of `g`, the chain rule makes the signs multiply, and
  the fibre `(f ∘ g)⁻¹ q` is the disjoint union of the fibres `g⁻¹ y`, `y ∈ f⁻¹ q`.
* `sdeg_comp`: smooth approximants `f_s`, `g_s` of `homExt f`, `homExt g` (the second one much
  closer, using the uniform modulus `homExt_close` of the homogeneous extension) give a smooth
  approximant `f_s ∘ g_s` of `homExt (f.comp g) = homExt f ∘ homExt g`.
-/

open MeasureTheory Set Metric
open scoped ContDiff

namespace ExtendibilityPaper.Degree

set_option linter.unusedSectionVars false

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma cd2' {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ 2 g :=
  h.of_le (by exact ENat.LEInfty.out)

/-- **Uniform modulus of the homogeneous extension.**  If `u` is close to `w` relative to
`‖w‖ + 1`, then `homExt f u` is close to `homExt f w` relative to `‖w‖ + 1`. -/
lemma homExt_close (f : C(Sph F, Sph F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ u w : F, ‖u - w‖ ≤ η * (‖w‖ + 1) →
      ‖homExt f u - homExt f w‖ ≤ ε * (‖w‖ + 1) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  have hK : IsCompact (closedBall (0 : F) 2) := isCompact_closedBall _ _
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (homExt f).continuous.continuousOn) ε hε
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, fun u w huw => ?_⟩
  have hη1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
  have hηδ : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
  have hη0 : 0 ≤ min (δ / 2) 1 := (lt_min (half_pos hδ) one_pos).le
  set η := min (δ / 2) 1
  set s := ‖w‖ + 1 with hs
  have hw0 := norm_nonneg w
  have hs0 : 0 < s := by linarith
  have hu : ‖u‖ ≤ s * 2 := by
    have h1 : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := by
      calc ‖u‖ = ‖w + (u - w)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    nlinarith
  have ha : s⁻¹ • u ∈ closedBall (0 : F) 2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
    exact (inv_mul_le_iff₀ hs0).2 hu
  have hb : s⁻¹ • w ∈ closedBall (0 : F) 2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
    exact (inv_mul_le_iff₀ hs0).2 (by linarith)
  have hd : dist (s⁻¹ • u) (s⁻¹ • w) < δ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
    have : s⁻¹ * ‖u - w‖ ≤ η := by
      rw [inv_mul_le_iff₀ hs0]; linarith
    linarith
  have key := h _ ha _ hb hd
  rw [dist_eq_norm] at key
  have e : homExt f u - homExt f w = s • (homExt f (s⁻¹ • u) - homExt f (s⁻¹ • w)) := by
    rw [smul_sub, ← homExt_smul f hs0.le, ← homExt_smul f hs0.le, smul_inv_smul₀ hs0.ne',
      smul_inv_smul₀ hs0.ne']
  rw [e, norm_smul, Real.norm_of_nonneg hs0.le]
  nlinarith

omit [MeasurableSpace F] [BorelSpace F] in
/-- Chain rule for the Jacobian determinant. -/
lemma detD_comp {f g : F → F} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : F) :
    detD (f ∘ g) x = detD f (g x) * detD g x := by
  have h1 := (hf.differentiable one_ne_zero (g x))
  have h2 := (hg.differentiable one_ne_zero x)
  unfold detD
  rw [fderiv_comp x h1 h2]
  exact LinearMap.det_comp (fderiv ℝ f (g x) : F →ₗ[ℝ] F) (fderiv ℝ g x : F →ₗ[ℝ] F)

/-- **Sard, twice.**  Two `C¹` self-maps have a common regular value. -/
lemma exists_regular_value_two (μ : Measure F) [μ.IsAddHaarMeasure] {g h : F → F}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
    ∃ y : F, (∀ x, g x = y → detD g x ≠ 0) ∧ (∀ x, h x = y → detD h x ≠ 0) := by
  have hz : ∀ k : F → F, ContDiff ℝ 1 k → μ (k '' {x | detD k x = 0}) = 0 := fun k hk =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun x => fderiv ℝ k x) (fun x _ => ((hk.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => hx)
  have hne : (g '' {x | detD g x = 0} ∪ h '' {x | detD h x = 0})ᶜ.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
    have : μ univ = 0 := by
      rw [← hc]
      exact measure_union_null (hz g hg) (hz h hh)
    exact (NeZero.ne (μ univ)) this
  obtain ⟨y, hy⟩ := hne
  exact ⟨y, fun x hx hd => hy (Or.inl ⟨x, hd, hx⟩), fun x hx hd => hy (Or.inr ⟨x, hd, hx⟩)⟩

/-- **Product formula for the analytic degree.** -/
theorem adeg_comp (μ : Measure F) [μ.IsAddHaarMeasure] {f g : F → F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hcf : Coercive f) (hcg : Coercive g)
    (hcfg : Coercive (f ∘ g)) : adeg μ (f ∘ g) = adeg μ f * adeg μ g := by
  classical
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hfg : ContDiff ℝ 2 (f ∘ g) := hf.comp hg
  have hfg1 : ContDiff ℝ 1 (f ∘ g) := hfg.of_le (by norm_num)
  obtain ⟨q, hq1, hq2⟩ := exists_regular_value_two μ hfg1 hf1
  have hreg : ∀ y, f y = q → ∀ x, g x = y → detD g x ≠ 0 := by
    intro y hy x hx
    have := hq1 x (by simp [hx, hy])
    rw [detD_comp hf1 hg1] at this
    exact right_ne_zero_of_mul this
  have hFf := finite_preimage_regular hf1 hcf hq2
  have hFfg := finite_preimage_regular hfg1 hcfg hq1
  rw [adeg_eq_sum_of_regular μ hfg hcfg hq1, adeg_eq_sum_of_regular μ hf hcf hq2,
    Finset.sum_mul]
  have hmaps : ∀ x ∈ hFfg.toFinset, g x ∈ hFf.toFinset := by
    intro x hx
    simp only [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Function.comp_apply] at hx ⊢
    exact hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  have hyq : f y = q := by simpa using hy
  have hFg := finite_preimage_regular hg1 hcg (hreg y hyq)
  have hset : hFfg.toFinset.filter (fun x => g x = y) = hFg.toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff,
      Function.comp_apply]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by rw [h]; exact hyq, h⟩
  rw [adeg_eq_sum_of_regular μ hg hcg (hreg y hyq), ← hset, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hgx := (Finset.mem_filter.1 hx).2
  rw [detD_comp hf1 hg1, hgx, sign_mul]
  push_cast
  rfl

/-- **Product formula for the sphere degree.** -/
theorem sdeg_comp (f g : C(Sph F, Sph F)) : sdeg (f.comp g) = sdeg f * sdeg g := by
  have := FiniteDimensional.complete ℝ F
  obtain ⟨fs, hfs, hfsc⟩ := exists_contDiff_norm_sub_le (homExt f).continuous
    (ε := 1 / 16) (by norm_num)
  obtain ⟨η, hη, hη1, hηc⟩ := homExt_close f (ε := 1 / 16) (by norm_num)
  obtain ⟨gs, hgs, hgsc⟩ := exists_contDiff_norm_sub_le (homExt g).continuous
    (ε := min η (1 / 16)) (lt_min hη (by norm_num))
  have hm1 : min η (1 / 16) ≤ η := min_le_left _ _
  have hm2 : min η (1 / 16) ≤ 1 / 16 := min_le_right _ _
  have hcomp : ∀ x, ‖fs (gs x) - homExt (f.comp g) x‖ ≤ 3 / 16 * ‖x‖ + 3 / 16 := by
    intro x
    have hx := norm_nonneg x
    have e1 : ‖gs x - homExt g x‖ ≤ η * (‖homExt g x‖ + 1) := by
      rw [norm_homExt]
      have := hgsc x
      nlinarith
    have e2 := hηc _ _ e1
    rw [norm_homExt] at e2
    have e3 : ‖gs x - homExt g x‖ ≤ 1 / 16 * ‖x‖ + 1 / 16 := by
      have := hgsc x
      nlinarith
    have e4 : ‖gs x‖ ≤ ‖x‖ + ‖gs x - homExt g x‖ := by
      have := norm_sub_norm_le (gs x) (homExt g x)
      rw [norm_homExt] at this
      have h5 := norm_le_insert' (gs x) (homExt g x)
      rw [norm_homExt] at h5
      linarith
    have e5 := hfsc (gs x)
    have e6 : homExt (f.comp g) x = homExt f (homExt g x) := by
      rw [homExt_comp]; rfl
    rw [e6]
    calc ‖fs (gs x) - homExt f (homExt g x)‖
        = ‖(fs (gs x) - homExt f (gs x)) + (homExt f (gs x) - homExt f (homExt g x))‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hfs2 := cd2' hfs
  have hgs2 := cd2' hgs
  have hfgs2 : ContDiff ℝ 2 (fs ∘ gs) := hfs2.comp hgs2
  have hcf : Coercive fs := coercive_of_approx_quarter f (ε := 1 / 16) (by norm_num) hfsc
  have hcg : Coercive gs :=
    coercive_of_approx_quarter g (ε := min η (1 / 16)) (hm2.trans (by norm_num)) hgsc
  have hcfg : Coercive (fs ∘ gs) :=
    coercive_of_approx_quarter (f.comp g) (ε := 3 / 16) (by norm_num) hcomp
  have a1 := sdeg_eq_adeg_of_approx (f.comp g) (g := fs ∘ gs) (ε := 3 / 16) (by norm_num)
    hfgs2 hcomp
  have a2 := sdeg_eq_adeg_of_approx f (g := fs) (ε := 1 / 16) (by norm_num) hfs2 hfsc
  have a3 := sdeg_eq_adeg_of_approx g (g := gs) (ε := min η (1 / 16))
    (hm2.trans (by norm_num)) hgs2 hgsc
  have key := adeg_comp (sphMeasure F) hfs2 hgs2 hcf hcg hcfg
  rw [← a1, ← a2, ← a3] at key
  exact_mod_cast key

end ExtendibilityPaper.Degree

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Degree.homExt_close,
      ``ExtendibilityPaper.Degree.exists_regular_value_two,
      ``ExtendibilityPaper.Degree.adeg_comp,
      ``ExtendibilityPaper.Degree.sdeg_comp] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
