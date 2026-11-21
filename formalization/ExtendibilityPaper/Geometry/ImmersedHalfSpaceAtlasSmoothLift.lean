import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas

/-! Smooth maps into a physical halfspace atlas are obtained from continuity
on the actual source and smoothness of their ambient physical formula. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData

variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  {F : M → Ambient d} (A : AtlasData F)

include A in
/-- The actual inverse chart formulas imply continuity of the physical map. -/
theorem continuous_physical : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let B := A.localChart x
  have hx : x ∈ B.chart.source := A.mem_source x
  have hcoord : ContinuousAt (fun y : M => (B.chart y).val) x :=
    continuous_subtype_val.continuousAt.comp (f := (B.chart : M → EuclideanHalfSpace d))
      (B.chart.continuousAt hx)
  have hcomp : ContinuousAt (fun y : M => B.inverse (B.chart y).val) x :=
    (B.inverse_smooth (B.chart x) (B.chart.map_source hx)).continuousAt.comp
      (f := fun y : M => (B.chart y).val) hcoord
  apply hcomp.congr
  filter_upwards [B.chart.open_source.mem_nhds hx] with y hy
  change B.inverse (B.chart y).val = F y
  rw [← B.symm_eq (B.chart y) (B.chart.map_source hy),B.chart.left_inv hy]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Continuous source-valued maps lift ambient smoothness to the actual
atlas. Continuity retains the source occurrence even when F is not injective. -/
theorem contMDiffWithinAt_of_physical {g : X → M} {s : Set X} {x : X}
    (hcont : ContinuousWithinAt g s x)
    (hg : ContMDiffWithinAt J (𝓡 d) ∞ (F ∘ g) s x) :
    letI := A.chartedSpace; ContMDiffWithinAt J (𝓡∂ d) ∞ g s x := by
  let := A.chartedSpace
  let := A.isManifold
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hcont,?_⟩
  have hlocal := ((A.localChart (g x)).forward_smooth (g x) (A.mem_source (g x))).comp_contMDiffWithinAt
    (f := F ∘ g) (x := x) hg
  apply hlocal.congr_of_eventuallyEq
  · have hmem : ∀ᶠ z in 𝓝[s] x, g z ∈ (A.localChart (g x)).chart.source :=
      hcont ((A.localChart (g x)).chart.open_source.mem_nhds (A.mem_source (g x)))
    filter_upwards [hmem] with z hz
    change ((A.localChart (g x)).chart (g z)).val = (A.localChart (g x)).forward (F (g z))
    exact (A.localChart (g x)).chart_eq (g z) hz
  · change ((A.localChart (g x)).chart (g x)).val = (A.localChart (g x)).forward (F (g x))
    exact (A.localChart (g x)).chart_eq (g x) (A.mem_source (g x))

theorem contMDiff_of_physical {g : X → M} (hcont : Continuous g)
    (hg : ContMDiff J (𝓡 d) ∞ (F ∘ g)) :
    letI := A.chartedSpace; ContMDiff J (𝓡∂ d) ∞ g := by
  let := A.chartedSpace
  intro x
  exact A.contMDiffWithinAt_of_physical hcont.continuousWithinAt (hg x)

end ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.continuous_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.contMDiffWithinAt_of_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.contMDiff_of_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
