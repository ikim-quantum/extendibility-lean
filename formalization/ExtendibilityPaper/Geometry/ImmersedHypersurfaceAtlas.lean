import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Hypersurface atlases with actual local physical formulas

Local charts on an existing topological source have smooth ambient forward
and inverse representations. These imply smooth chart compatibility,
smoothness of the physical map and injectivity of its differential. Distinct
source points may still have the same physical image.
-/

noncomputable section
set_option linter.style.haveILetI false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

/-- One genuine source chart and its local ambient smooth formulas. -/
structure ChartData (F : X → Ambient d) where
  chart : OpenPartialHomeomorph X (Ambient (d-1))
  forward : Ambient d → Ambient (d-1)
  inverse : Ambient (d-1) → Ambient d
  forward_smooth : ∀ x ∈ chart.source, ContDiffAt ℝ ∞ forward (F x)
  inverse_smooth : ∀ y ∈ chart.target, ContDiffAt ℝ ∞ inverse y
  chart_eq : ∀ x ∈ chart.source, chart x = forward (F x)
  symm_eq : ∀ y ∈ chart.target, F (chart.symm y) = inverse y

/-- A family of the actual local charts covering the original topology. -/
structure AtlasData (F : X → Ambient d) where
  localChart : X → ChartData F
  mem_source : ∀ x, x ∈ (localChart x).chart.source

namespace ChartData

variable {F : X → Ambient d} (C : ChartData F)

/-- Pull back a physical chart along an actual source partial homeomorphism.
The physical identity is required only on that map's genuine source. -/
def pullback {Y : Type*} [TopologicalSpace Y] {G : Y → Ambient d}
    (e : OpenPartialHomeomorph Y X) (hphysical : ∀ y ∈ e.source, G y = F (e y)) :
    ChartData G where
  chart := e.trans C.chart
  forward := C.forward
  inverse := C.inverse
  forward_smooth y hy := by
    have hh := C.forward_smooth (e y) hy.2
    rwa [← hphysical y hy.1] at hh
  inverse_smooth y hy := C.inverse_smooth y hy.1
  chart_eq y hy := by
    change C.chart (e y) = C.forward (G y)
    rw [C.chart_eq (e y) hy.2,hphysical y hy.1]
  symm_eq y hy := by
    change G (e.symm (C.chart.symm y)) = C.inverse y
    rw [hphysical _ (e.map_target hy.2),e.right_inv hy.2,C.symm_eq y hy.1]

@[simp] theorem pullback_source {Y : Type*} [TopologicalSpace Y] {G : Y → Ambient d}
    (e : OpenPartialHomeomorph Y X) (hphysical : ∀ y ∈ e.source, G y = F (e y)) :
    (C.pullback e hphysical).chart.source = e.source ∩ e ⁻¹' C.chart.source := rfl

end ChartData

namespace AtlasData

variable {F : X → Ambient d} (A : AtlasData F)

@[instance_reducible] def chartedSpace : ChartedSpace (Ambient (d-1)) X where
  atlas := range (fun x => (A.localChart x).chart)
  chartAt x := (A.localChart x).chart
  mem_chart_source := A.mem_source
  chart_mem_atlas x := ⟨x,rfl⟩

include A in
/-- Continuity of the physical map follows from the supplied local inverse
formulas, so it need not be an additional premise of the assembled atlas. -/
theorem continuous_physical : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let B := A.localChart x
  have hx : x ∈ B.chart.source := A.mem_source x
  have hcomp := (B.inverse_smooth (B.chart x) (B.chart.map_source hx)).continuousAt.comp
    (B.chart.continuousAt hx)
  apply hcomp.congr
  filter_upwards [B.chart.open_source.mem_nhds hx] with y hy
  change B.inverse (B.chart y) = F y
  rw [← B.symm_eq (B.chart y) (B.chart.map_source hy),B.chart.left_inv hy]

/-- The actual transition is the ambient composition of one forward
formula with the other inverse formula on the genuine overlap. -/
theorem isManifold : letI := A.chartedSpace; IsManifold (𝓡 (d-1)) ∞ X := by
  letI := A.chartedSpace
  apply isManifold_of_contDiffOn
  intro c c' hc hc'
  obtain ⟨x,rfl⟩ := hc
  obtain ⟨y,rfl⟩ := hc'
  let B := A.localChart x
  let C := A.localChart y
  have heq : EqOn ((𝓡 (d-1)) ∘ (B.chart.symm ≫ₕ C.chart) ∘ (𝓡 (d-1)).symm)
      (C.forward ∘ B.inverse)
      ((𝓡 (d-1)).symm ⁻¹' (B.chart.symm ≫ₕ C.chart).source ∩ range (𝓡 (d-1))) := by
    intro z hz
    simp only [mfld_simps] at hz ⊢
    change C.chart (B.chart.symm z) = C.forward (B.inverse z)
    rw [C.chart_eq _ hz.2,B.symm_eq _ hz.1]
  apply ContDiffOn.congr _ heq
  intro z hz
  simp only [mfld_simps] at hz
  have hC := C.forward_smooth (B.chart.symm z) hz.2
  rw [B.symm_eq _ hz.1] at hC
  exact (hC.comp z (B.inverse_smooth z hz.1)).contDiffWithinAt

/-- The physical map is smooth for the constructed hypersurface atlas. -/
theorem contMDiff_physical :
    letI := A.chartedSpace; ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ F := by
  letI := A.chartedSpace
  letI := A.isManifold
  rw [contMDiff_iff]
  refine ⟨A.continuous_physical,?_⟩
  intro x y
  simp only [extChartAt,mfld_simps]
  apply ContDiffOn.congr (f := (A.localChart x).inverse)
  · intro z hz
    exact ((A.localChart x).inverse_smooth z hz).contDiffWithinAt
  · intro z hz
    exact (A.localChart x).symm_eq z hz

/-- The smooth ambient forward formula is a differential left inverse.
Global physical injectivity is neither needed nor asserted. -/
theorem mfderiv_physical_injective (x : X) :
    letI := A.chartedSpace;
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d) F x) := by
  letI := A.chartedSpace
  letI := A.isManifold
  let B := (A.localChart x).forward
  have hi := A.contMDiff_physical.mdifferentiableAt (x := x) (by simp)
  have hB : MDifferentiableAt (𝓡 d) (𝓡 (d-1)) B (F x) :=
    ((A.localChart x).forward_smooth x (A.mem_source x)).contMDiffAt.mdifferentiableAt (by simp)
  have heq : B ∘ F =ᶠ[𝓝 x] extChartAt (𝓡 (d-1)) x := by
    filter_upwards [(A.localChart x).chart.open_source.mem_nhds (A.mem_source x)] with z hz
    change B (F z) = (A.localChart x).chart z
    exact ((A.localChart x).chart_eq z hz).symm
  have hcomp := mfderiv_comp x hB hi
  rw [heq.mfderiv_eq,mfderiv_extChartAt_self] at hcomp
  intro v v' hv
  have h := congrArg (fun D => D v) hcomp
  have h' := congrArg (fun D => D v') hcomp
  apply (tangentSpaceCast (𝓡 (d-1)) (extChartAt (𝓡 (d-1)) x x) ((B ∘ F) x)).injective
  exact h.trans ((congrArg (mfderiv (𝓡 d) (𝓡 (d-1)) B (F x)) hv).trans h'.symm)

end AtlasData
end ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.ChartData.pullback,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.ChartData.pullback_source,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.chartedSpace,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.continuous_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.isManifold,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.contMDiff_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHypersurfaceAtlas.AtlasData.mfderiv_physical_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
