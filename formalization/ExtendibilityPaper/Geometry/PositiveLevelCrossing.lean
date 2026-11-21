import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Uniqueness when every crossing has positive derivative

A differentiable scalar function need not be monotone away from a specified
level. Positive derivatives at all crossings nevertheless imply that this
level is attained at most once on an interval.
-/
noncomputable section
open Set Filter
open scoped Topology

namespace ExtendibilityPaper.Geometry.PositiveLevelCrossing

/-- All derivatives may vary in sign away from the specified level. -/
theorem eq_of_deriv_pos_at_level {f f' : ℝ → ℝ} {a b w : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t∈Icc a b, HasDerivAt f (f' t) t)
    (hp : ∀ t∈Icc a b, f t=w → 0<f' t)
    {x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b)
    (hfx : f x=w) (hfy : f y=w) : x=y := by
  have hnot : ∀ {u v : ℝ}, u∈Icc a b → v∈Icc a b →
      f u=w → f v=w → u<v → False := by
    intro u v hu hv hfu hfv huv
    have hsub : Icc u v⊆Icc a b := Icc_subset_Icc hu.1 hv.2
    have hfence : ∀ {t}, t∈Icc u v → w≤f t := by
      have h := image_le_of_deriv_right_lt_deriv_boundary
        ((hc.mono hsub).neg)
        (f':=fun t => -f' t) (B:=fun _ => -w) (B':=fun _ => 0)
        (fun t ht => ((hd t (hsub (Ico_subset_Icc_self ht))).neg).hasDerivWithinAt)
        (show -f u≤-w by rw [hfu]) (fun t => hasDerivAt_const t (-w))
        (fun t ht he => by
          have he' : f t=w := neg_injective he
          exact neg_neg_of_pos (hp t (hsub (Ico_subset_Icc_self ht)) he'))
      intro t ht
      exact neg_le_neg_iff.mp (h ht)
    have hlim := ((hasDerivAt_iff_tendsto_slope_left_right).mp (hd v hv)).1
    have hev : ∀ᶠ z in 𝓝[<] v, 0<slope f v z := hlim.eventually (Ioi_mem_nhds (hp v hv hfv))
    obtain ⟨z,hz,hzuv⟩ := (hev.and (Ioo_mem_nhdsLT huv)).exists
    have hval := hfence ⟨hzuv.1.le,hzuv.2.le⟩
    have hnonpos : slope f v z≤0 := by
      rw [slope_def_field,hfv]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hval) (sub_nonpos.mpr hzuv.2.le)
    exact (not_lt_of_ge hnonpos) hz
  exact le_antisymm (le_of_not_gt (hnot hy hx hfy hfx)) (le_of_not_gt (hnot hx hy hfx hfy))

/-- Strict endpoint bracketing and positive crossing derivatives give an
actual unique level point, without global monotonicity. -/
theorem existsUnique_of_deriv_pos_at_level {f f' : ℝ → ℝ} {a b w : ℝ}
    (hab : a≤b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t∈Icc a b, HasDerivAt f (f' t) t)
    (hp : ∀ t∈Icc a b, f t=w → 0<f' t)
    (ha : f a<w) (hb : w<f b) : ∃! t, t∈Icc a b ∧ f t=w := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc ⟨ha.le,hb.le⟩
  exact ⟨t,⟨ht,he⟩,fun s hs => eq_of_deriv_pos_at_level hc hd hp hs.1 ht hs.2 he⟩

end ExtendibilityPaper.Geometry.PositiveLevelCrossing

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.PositiveLevelCrossing.eq_of_deriv_pos_at_level,
      ``ExtendibilityPaper.Geometry.PositiveLevelCrossing.existsUnique_of_deriv_pos_at_level] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
