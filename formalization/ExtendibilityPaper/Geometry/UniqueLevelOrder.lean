import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The order determined by one strictly bracketed level crossing -/
open Set
namespace ExtendibilityPaper.Geometry

/-- A continuous function with a unique, strictly bracketed level crossing
has the corresponding sublevel order, without being monotone elsewhere. -/
theorem compare_of_unique_level {f : ℝ → ℝ} {a b w u : ℝ}
    (hc : ContinuousOn f (Icc a b)) (ha : f a<w) (hb : w<f b)
    (_hu : u∈Icc a b) (hfu : f u=w)
    (hunique : ∀s∈Icc a b, f s=w → s=u) {t : ℝ} (ht : t∈Icc a b) :
    (f t≤w ↔ t≤u) ∧ (f t<w ↔ t<u) := by
  rcases lt_trichotomy t u with hlt | he | hgt
  · have hf : f t<w := by
      by_contra hn
      obtain ⟨s,hs,hfs⟩ := intermediate_value_Icc ht.1
        (hc.mono (Icc_subset_Icc le_rfl ht.2)) ⟨ha.le,le_of_not_gt hn⟩
      have heq := hunique s ⟨hs.1,hs.2.trans ht.2⟩ hfs
      have := hs.2
      rw [heq] at this
      exact (not_le_of_gt hlt) this
    exact ⟨iff_of_true hf.le hlt.le,iff_of_true hf hlt⟩
  · subst t
    simp only [hfu,le_refl,lt_self_iff_false,and_self]
  · have hf : w<f t := by
      by_contra hn
      obtain ⟨s,hs,hfs⟩ := intermediate_value_Icc ht.2
        (hc.mono (Icc_subset_Icc ht.1 le_rfl)) ⟨le_of_not_gt hn,hb.le⟩
      have heq := hunique s ⟨ht.1.trans hs.1,hs.2⟩ hfs
      have := hs.1
      rw [heq] at this
      exact (not_le_of_gt hgt) this
    exact ⟨iff_of_false (not_le_of_gt hf) (not_le_of_gt hgt),
      iff_of_false (not_lt_of_ge hf.le) (not_lt_of_ge hgt.le)⟩

end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.compare_of_unique_level
  unless (← getEnv).contains decl do
    throwError "Missing declaration: {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on forbidden axiom {ax}"
