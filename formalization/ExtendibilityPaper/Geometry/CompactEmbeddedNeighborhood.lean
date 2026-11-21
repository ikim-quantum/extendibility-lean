import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! A locally injective continuous map that is injective on a compact set
is injective on a whole neighborhood of that set. This supplies genuine
clearance for an embedded source before adjoining a sufficiently short collar. -/

noncomputable section
open Set Filter Topology

namespace ExtendibilityPaper.Geometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

theorem exists_open_injective_neighborhood {f : X → Y} (hf : Continuous f)
    (hloc : IsLocallyInjective f) {K : Set X} (hK : IsCompact K)
    (hinj : InjOn f K) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let O : Set (X × X) := {z | f z.1 = f z.2 → z.1 = z.2}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    by_cases he : z.1 = z.2
    · obtain ⟨U, hU, hx, hi⟩ := hloc z.1
      have hy : z.2 ∈ U := he ▸ hx
      exact Filter.mem_of_superset ((hU.prod hU).mem_nhds ⟨hx, hy⟩)
        (fun w hw => hi hw.1 hw.2)
    · have hne : f z.1 ≠ f z.2 := fun h => he (hz h)
      have ho : IsOpen {w : X × X | f w.1 ≠ f w.2} :=
        (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).isOpen_compl
      exact Filter.mem_of_superset (ho.mem_nhds hne) (fun w hw h => (hw h).elim)
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
    generalized_tube_lemma hK hK hO (fun z hz => hinj hz.1 hz.2)
  exact ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hKU hx, hKV hx⟩,
    fun x hx y hy => hUV (show (x,y) ∈ U ×ˢ V from ⟨hx.1, hy.2⟩)⟩

/-- A continuous nonnegative height measures the added material. If its
zero fiber is embedded, some closed positive-height neighborhood is embedded. -/
theorem exists_injective_small_sublevel [CompactSpace X]
    {f : X → Y} (hf : Continuous f) (hloc : IsLocallyInjective f)
    (height : X → ℝ) (hh : Continuous height) (hnonneg : ∀ x, 0 ≤ height x)
    (hinj : InjOn f {x | height x = 0}) :
    ∃ ε : ℝ, 0 < ε ∧ InjOn f {x | height x ≤ ε} := by
  have hzero : IsCompact {x | height x = 0} :=
    (isClosed_eq hh continuous_const).isCompact
  obtain ⟨U, hU, hsub, hi⟩ := exists_open_injective_neighborhood hf hloc hzero hinj
  by_cases hne : Uᶜ.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hh.continuousOn
    have hpos : 0 < height x := lt_of_le_of_ne (hnonneg x) (by
      intro h
      exact hx (hsub h.symm))
    refine ⟨height x / 2, half_pos hpos, hi.mono ?_⟩
    intro y hy
    by_contra hyU
    have hxy := hmin hyU
    change height x ≤ height y at hxy
    change height y ≤ height x / 2 at hy
    linarith
  · refine ⟨1, by norm_num, hi.mono ?_⟩
    intro y _
    by_contra hy
    exact hne ⟨y, hy⟩

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.exists_open_injective_neighborhood,
      ``ExtendibilityPaper.Geometry.exists_injective_small_sublevel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
