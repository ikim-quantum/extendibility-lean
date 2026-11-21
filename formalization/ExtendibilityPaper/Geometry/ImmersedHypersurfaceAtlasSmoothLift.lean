import ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas

/-!
# Smooth lifts into the actual physical hypersurface atlas

Continuity into the existing source and smoothness of its physical formula
imply smoothness in the constructed atlas. This retains the actual source
occurrence when the physical map has distinct sheets with the same image.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  {F : M → Ambient d} (A : AtlasData F)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Continuous source-valued maps lift ambient smoothness to the actual
atlas. Continuity retains the source occurrence even when F is not injective. -/
theorem contMDiffWithinAt_of_physical {g : X → M} {s : Set X} {x : X}
    (hcont : ContinuousWithinAt g s x)
    (hg : ContMDiffWithinAt J (𝓡 d) ∞ (F ∘ g) s x) :
    letI := A.chartedSpace; ContMDiffWithinAt J (𝓡 (d-1)) ∞ g s x := by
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
    change (A.localChart (g x)).chart (g z) = (A.localChart (g x)).forward (F (g z))
    exact (A.localChart (g x)).chart_eq (g z) hz
  · change (A.localChart (g x)).chart (g x) = (A.localChart (g x)).forward (F (g x))
    exact (A.localChart (g x)).chart_eq (g x) (A.mem_source (g x))

theorem contMDiff_of_physical {g : X → M} (hcont : Continuous g)
    (hg : ContMDiff J (𝓡 d) ∞ (F ∘ g)) :
    letI := A.chartedSpace; ContMDiff J (𝓡 (d-1)) ∞ g := by
  let := A.chartedSpace
  intro x
  exact A.contMDiffWithinAt_of_physical hcont.continuousWithinAt (hg x)

/-- The pointwise version uses the same literal target atlas. -/
theorem contMDiffAt_of_physical {g : X → M} {x : X}
    (hcont : ContinuousAt g x)
    (hg : ContMDiffAt J (𝓡 d) ∞ (F ∘ g) x) :
    letI := A.chartedSpace; ContMDiffAt J (𝓡 (d-1)) ∞ g x := by
  let := A.chartedSpace
  exact A.contMDiffWithinAt_of_physical hcont.continuousWithinAt hg

/-- The construction also works on an arbitrary source subset. -/
theorem contMDiffOn_of_physical {g : X → M} {s : Set X}
    (hcont : ContinuousOn g s)
    (hg : ContMDiffOn J (𝓡 d) ∞ (F ∘ g) s) :
    letI := A.chartedSpace; ContMDiffOn J (𝓡 (d-1)) ∞ g s := by
  let := A.chartedSpace
  intro x hx
  exact A.contMDiffWithinAt_of_physical (hcont x hx) (hg x hx)

end ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.contMDiffWithinAt_of_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.contMDiffAt_of_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.contMDiffOn_of_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.contMDiff_of_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
