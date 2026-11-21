import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-! Continuation of a closed equality along a positive interval. Equality
persists backward and locally forward; connectedness extends it to the
whole interval. This will turn proved local nearest-ray prolongation into
the full reach-radius assertion. -/

open Set Filter Topology

namespace ExtendibilityPaper.Geometry

theorem eq_on_positive_interval_of_backward_and_local_forward
    (f : ℝ → ℝ) {R : ℝ} (hf : ContinuousOn f (Ioo 0 R))
    (hstart : ∃ t ∈ Ioo 0 R,f t=t)
    (hback : ∀ t ∈ Ioo 0 R,f t=t → ∀ s ∈ Ioo 0 R,s ≤ t → f s=s)
    (hforward : ∀ t ∈ Ioo 0 R,f t=t → ∃ ε>0,
      ∀ s ∈ Ioo 0 R,t ≤ s → s<t+ε → f s=s) :
    ∀ t ∈ Ioo 0 R,f t=t := by
  let : PreconnectedSpace (Ioo 0 R) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let good : Set (Ioo 0 R) := {t | f t.val=t.val}
  have hclosed : IsClosed good := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hf) continuous_subtype_val
  have hopen : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨ε,hε,hεgood⟩ := hforward t.val t.property ht
    have hnhds : {s : Ioo 0 R | s.val<t.val+ε} ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds
        (by change t.val<t.val+ε; linarith)
    apply Filter.mem_of_superset hnhds
    intro s hs
    by_cases hst : s.val ≤ t.val
    · exact hback t.val t.property ht s.val s.property hst
    · exact hεgood s.val s.property (le_of_not_ge hst) hs
  have hne : good.Nonempty := by
    obtain ⟨t,ht,heq⟩ := hstart
    exact ⟨⟨t,ht⟩,heq⟩
  have hall : good = univ := (show IsClopen good from ⟨hclosed,hopen⟩).eq_univ hne
  intro t ht
  have hm : (⟨t,ht⟩ : Ioo 0 R) ∈ good := by rw [hall]; trivial
  exact hm

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.eq_on_positive_interval_of_backward_and_local_forward do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in ray continuation"
