import ExtendibilityPaper.Geometry.SmoothLevelNormal
import ExtendibilityPaper.Geometry.NormalTubeMetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# The actual two sides of an injective regular-level normal tube

The derivative along a normalized gradient is positive at the base point.
Injectivity of the actual normal strip excludes any other level crossing.
The intermediate value theorem therefore propagates the initial sign to
the entire open strip, without a monotonicity assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothLevel

/-- A positive initial derivative and the absence of a second zero determine
the sign on a positive interval. No monotonicity on the interval is required. -/
theorem value_gt_of_hasDerivAt_pos_of_no_return {h : ℝ → ℝ} {d t : ℝ}
    (hc : Continuous h) (hd : HasDerivAt h d 0) (hdpos : 0 < d) (ht : 0 < t)
    (hne : ∀ u ∈ Ioc (0 : ℝ) t, h u ≠ h 0) : h 0 < h t := by
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u⁻¹*(h u-h 0) := by
    simpa only [zero_add,smul_eq_mul] using
      hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hdpos)
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < t :=
    nhdsWithin_le_nhds (gt_mem_nhds ht)
  have hpositive : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu0,hut,hu⟩ := (hpositive.and (hsmall.and hpos)).exists
  have hhu : h 0 < h u := by
    have hh : 0 < h u-h 0 := (mul_pos_iff_of_pos_left (inv_pos.mpr hu0)).mp hu
    linarith
  by_contra hnot
  have htle : h t ≤ h 0 := le_of_not_gt hnot
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hut.le hc.continuousOn ⟨htle,hhu.le⟩
  exact hne s ⟨hu0.trans_le hs.1,hs.2⟩ he

/-- The corresponding negative-interval sign follows by reflecting both axes. -/
theorem value_lt_of_hasDerivAt_pos_of_no_return {h : ℝ → ℝ} {d t : ℝ}
    (hc : Continuous h) (hd : HasDerivAt h d 0) (hdpos : 0 < d) (ht : t < 0)
    (hne : ∀ u ∈ Ico t (0 : ℝ), h u ≠ h 0) : h t < h 0 := by
  have hd0 : HasDerivAt h d (-(0 : ℝ)) := by simpa only [neg_zero] using hd
  have hd' : HasDerivAt (fun u : ℝ => -h (-u)) d 0 := by
    simpa only [neg_zero,Function.comp_def,Pi.neg_apply,Pi.neg_def,mul_neg_one,neg_neg] using
      (hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).neg
  have hp := value_gt_of_hasDerivAt_pos_of_no_return
    (hc.comp continuous_neg).neg hd' hdpos (neg_pos.mpr ht) (by
      intro u hu he
      apply hne (-u) ⟨by linarith [hu.2],neg_neg_of_pos hu.1⟩
      simpa only [Function.comp_def,Pi.neg_apply,neg_zero,neg_inj] using he)
  simpa only [Function.comp_def,Pi.neg_apply,neg_zero,neg_neg,neg_lt_neg_iff] using hp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The directional derivative on the actual normalized-gradient ray is the
derivative norm, hence strictly positive at a regular point. -/
theorem fderiv_normal {f : E → ℝ} {x : E} (hx : 0 < ‖fderiv ℝ f x‖) :
    fderiv ℝ f x (normal f x) = ‖fderiv ℝ f x‖ := by
  rw [← inner_scalarGradient,normal,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_scalarGradient]
  field_simp

/-- The actual scalar function restricted to a normal ray has positive derivative at zero. -/
theorem hasDerivAt_normal_offset {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {x : E}
    (hx : 0 < ‖fderiv ℝ f x‖) :
    HasDerivAt (fun t : ℝ => f (x+t • normal f x)) ‖fderiv ℝ f x‖ 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • normal f x) (normal f x) 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (normal f x)).const_add x
  have hh := ((hf.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq
    0 hl (by simp)
  simpa only [Function.comp_def,fderiv_normal hx] using hh

/-- A second level crossing would collide with its own zero-height tube point. -/
theorem normal_offset_eq_iff {f : E → ℝ} {a r : ℝ} (hr : 0 < r)
    (hTube : InjOn (NormalTube.normalMap (fun x : {z : E | f z = a} => x.val)
      (fun x => normal f x.val)) (univ ×ˢ Ioo (-r) r))
    (x : {z : E | f z = a}) (t : ℝ) (ht : |t| < r) :
    f (x.val+t • normal f x.val) = a ↔ t = 0 := by
  constructor
  · intro he
    let y : {z : E | f z = a} := ⟨x.val+t • normal f x.val,he⟩
    have hh := hTube (x₁ := (x,t)) (x₂ := (y,0))
      ⟨mem_univ _,abs_lt.mp ht⟩ ⟨mem_univ _,by constructor <;> linarith⟩
      (by simp only [NormalTube.normalMap,zero_smul,add_zero,y])
    exact congrArg Prod.snd hh
  · rintro rfl
    simpa only [zero_smul,add_zero] using (show f x.val = a from x.property)

variable {f : E → ℝ} {a r : ℝ}
  (hf : ContDiff ℝ ∞ f)
  (hreg : ∀ x : {z : E | f z = a}, 0 < ‖fderiv ℝ f x.val‖)
  (hr : 0 < r)
  (hTube : InjOn (NormalTube.normalMap (fun x : {z : E | f z = a} => x.val)
    (fun x => normal f x.val)) (univ ×ˢ Ioo (-r) r))

include hf hreg hr hTube

/-- Every positive normal height in the injective strip lies above the level. -/
theorem normal_offset_gt_of_pos (x : {z : E | f z = a}) (t : ℝ)
    (ht : 0 < t) (htr : t < r) : a < f (x.val+t • normal f x.val) := by
  have hc : Continuous (fun u : ℝ => f (x.val+u • normal f x.val)) :=
    hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hh := value_gt_of_hasDerivAt_pos_of_no_return hc
    (hasDerivAt_normal_offset hf (hreg x)) (hreg x) ht (by
      intro u hu he
      have heu : f (x.val+u • normal f x.val) = a := by simpa only [zero_smul,add_zero,(show f x.val = a from x.property)] using he
      have he0 := (normal_offset_eq_iff hr hTube x u (abs_lt.mpr ⟨by linarith [hu.1],hu.2.trans_lt htr⟩)).mp heu
      exact hu.1.ne' he0)
  simpa only [zero_smul,add_zero,(show f x.val = a from x.property)] using hh

/-- Every negative normal height in the injective strip lies below the level. -/
theorem normal_offset_lt_of_neg (x : {z : E | f z = a}) (t : ℝ)
    (ht : t < 0) (htr : -r < t) : f (x.val+t • normal f x.val) < a := by
  have hc : Continuous (fun u : ℝ => f (x.val+u • normal f x.val)) :=
    hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hh := value_lt_of_hasDerivAt_pos_of_no_return hc
    (hasDerivAt_normal_offset hf (hreg x)) (hreg x) ht (by
      intro u hu he
      have heu : f (x.val+u • normal f x.val) = a := by simpa only [zero_smul,add_zero,(show f x.val = a from x.property)] using he
      have he0 := (normal_offset_eq_iff hr hTube x u (abs_lt.mpr ⟨htr.trans_le hu.1,by linarith [hu.2]⟩)).mp heu
      exact hu.2.ne he0)
  simpa only [zero_smul,add_zero,(show f x.val = a from x.property)] using hh

/-- Exact identification of the positive side of the normal strip. -/
theorem normal_offset_gt_iff (x : {z : E | f z = a}) (t : ℝ) (ht : |t| < r) :
    a < f (x.val+t • normal f x.val) ↔ 0 < t := by
  constructor
  · intro hh
    rcases lt_trichotomy t 0 with hn | hz | hp
    · exact (not_lt_of_ge (normal_offset_lt_of_neg hf hreg hr hTube x t hn (abs_lt.mp ht).1).le hh).elim
    · subst t
      simp only [zero_smul,add_zero,(show f x.val = a from x.property),lt_self_iff_false] at hh
    · exact hp
  · intro hp
    exact normal_offset_gt_of_pos hf hreg hr hTube x t hp (abs_lt.mp ht).2

/-- Exact identification of the negative side of the normal strip. -/
theorem normal_offset_lt_iff (x : {z : E | f z = a}) (t : ℝ) (ht : |t| < r) :
    f (x.val+t • normal f x.val) < a ↔ t < 0 := by
  constructor
  · intro hh
    rcases lt_trichotomy t 0 with hn | hz | hp
    · exact hn
    · subst t
      simp only [zero_smul,add_zero,(show f x.val = a from x.property),lt_self_iff_false] at hh
    · exact (not_lt_of_ge (normal_offset_gt_of_pos hf hreg hr hTube x t hp (abs_lt.mp ht).2).le hh).elim
  · intro hn
    exact normal_offset_lt_of_neg hf hreg hr hTube x t hn (abs_lt.mp ht).1

/-- Exact closed-sublevel identification, including the zero-height boundary. -/
theorem normal_offset_le_iff (x : {z : E | f z = a}) (t : ℝ) (ht : |t| < r) :
    f (x.val+t • normal f x.val) ≤ a ↔ t ≤ 0 := by
  rw [← not_lt,normal_offset_gt_iff hf hreg hr hTube x t ht,not_lt]

/-- Exact closed-superlevel identification, including the zero-height boundary. -/
theorem normal_offset_ge_iff (x : {z : E | f z = a}) (t : ℝ) (ht : |t| < r) :
    a ≤ f (x.val+t • normal f x.val) ↔ 0 ≤ t := by
  rw [← not_lt,normal_offset_lt_iff hf hreg hr hTube x t ht,not_lt]

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.value_gt_of_hasDerivAt_pos_of_no_return,
      ``ExtendibilityPaper.Geometry.SmoothLevel.value_lt_of_hasDerivAt_pos_of_no_return,
      ``ExtendibilityPaper.Geometry.SmoothLevel.fderiv_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevel.hasDerivAt_normal_offset,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_offset_eq_iff,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_offset_gt_iff,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_offset_lt_iff,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_offset_le_iff,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_offset_ge_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
