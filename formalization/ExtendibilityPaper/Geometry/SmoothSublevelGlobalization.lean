import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Globalizing a compact sublevel selected by an open chart

A globally smooth scalar may have unwanted sublevel components outside a
chosen chart. A smooth cutoff preserves the selected compact sublevel and
the scalar on a neighborhood of it, while making the new scalar positive
everywhere else. Thus its boundary derivatives are preserved exactly.
-/
noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
namespace ExtendibilityPaper.Geometry.SmoothSublevelGlobalization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {f : E → ℝ} {U : Set E}

/-- The selected component, rather than all global preimages, is preserved. -/
theorem exists_globalization (hf : ContDiff ℝ ∞ f) (hU : IsOpen U)
    (hK : IsCompact (U ∩ {x | f x≤0})) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      {x | g x≤0}=U ∩ {x | f x≤0} ∧
      {x | g x<0}=U ∩ {x | f x<0} ∧
      (∀ x∈U ∩ {x | f x≤0}, g=ᶠ[𝓝 x] f) ∧
      (∀ x, x∉U → g x=1) := by
  let K := U ∩ {x | f x≤0}
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU inter_subset_left
  obtain ⟨χ,hχ,hχrange,hχsupport,hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=⊤) hU isClosed_cthickening hδU
  let g : E → ℝ := fun x => χ x*f x+(1-χ x)
  have hχbounds (x : E) : 0≤χ x ∧ χ x≤1 := hχrange (mem_range_self x)
  have hχK (x : E) (hx : x∈K) : χ x=1 :=
    (hχone x).mp (self_subset_cthickening K hx)
  have hgK (x : E) (hx : x∈K) : g x=f x := by simp [g,hχK x hx]
  have hgout (x : E) (hx : x∉K) : 0<g x := by
    by_cases hχzero : χ x=0
    · simp [g,hχzero]
    · have hxU : x∈U := hχsupport ▸ (mem_support.mpr hχzero)
      have hfx : 0<f x := lt_of_not_ge (fun hh => hx ⟨hxU,hh⟩)
      have hχpos : 0<χ x := lt_of_le_of_ne (hχbounds x).1 (Ne.symm hχzero)
      have hprod := mul_pos hχpos hfx
      dsimp [g]
      linarith [(hχbounds x).2]
  refine ⟨g,(hχ.mul hf).add (contDiff_const.sub hχ),?_,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      by_contra hn
      exact (not_lt_of_ge hx) (hgout x hn)
    · intro hx
      change g x≤0
      rw [hgK x hx]
      exact hx.2
  · ext x
    constructor
    · intro hx
      have hxK : x∈K := by
        by_contra hn
        exact (not_lt_of_ge hx.le) (hgout x hn)
      exact ⟨hxK.1,by simpa only [mem_ofPred_eq,hgK x hxK] using hx⟩
    · intro hx
      change g x<0
      rw [hgK x ⟨hx.1,(show f x<0 from hx.2).le⟩]
      exact hx.2
  · intro x hx
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)] with y hy
    have hχy : χ y=1 := (hχone y).mp (thickening_subset_cthickening δ K hy)
    simp [g,hχy]
  · intro x hx
    have hχx : χ x=0 := by
      by_contra hn
      exact hx (hχsupport ▸ mem_support.mpr hn)
    simp [g,hχx]

end ExtendibilityPaper.Geometry.SmoothSublevelGlobalization

open Lean Elab Command in
run_cmd do
  let decl := ``ExtendibilityPaper.Geometry.SmoothSublevelGlobalization.exists_globalization
  unless (← getEnv).contains decl do
    throwError "Missing required declaration {decl}"
  for ax in ← Lean.collectAxioms decl do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"
