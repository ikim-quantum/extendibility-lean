import ExtendibilityPaper.SectionNine.MergingSmoothMin
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Exact contact with the planar face of the rounded trench. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.StandardMerging

private theorem softPlus_eq_self_iff (t : ℝ) : softPlus t=t ↔ 1≤t := by
  refine ⟨fun h => ?_,softPlus_of_ge⟩
  have hm : IsLocalMin (fun x : ℝ => softPlus x-x) t :=
    Filter.Eventually.of_forall fun x => by
      change softPlus t-t ≤ softPlus x-x
      linarith [le_softPlus x]
  have zero := hm.deriv_eq_zero
  change deriv (softPlus - id) t = 0 at zero
  rw [((hasDerivAt_softPlus t).sub (hasDerivAt_id t)).deriv] at zero
  have full : Real.smoothTransition ((t+1)/2)=1 := by
    change softStep t=1
    linarith
  linarith [Real.smoothTransition.eq_one_iff_one_le.mp full]

/-- The smoothed maximum agrees with the top plane exactly beyond the
full transition width. This identifies the edge of the attaching face. -/
theorem smoothMax_zero_left_nonpos_iff {ε v : ℝ} (hε : 0<ε) :
    smoothMax ε 0 v≤0 ↔ v≤-ε := by
  refine ⟨fun h => ?_,fun hv => (smoothMax_of_le hε (by linarith : v+ε≤0)).le⟩
  have eq := le_antisymm h (le_smoothMax_left hε 0 v)
  rw [smoothMax,zero_sub] at eq
  have contact : softPlus (-v/ε)= -v/ε := by
    apply (eq_div_iff hε.ne').mpr
    linarith
  have := (one_le_div hε).mp ((softPlus_eq_self_iff _).mp contact)
  linarith

end ExtendibilityPaper.SectionNine.StandardMerging
