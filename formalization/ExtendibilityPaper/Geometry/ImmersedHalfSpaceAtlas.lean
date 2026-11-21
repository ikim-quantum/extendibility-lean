import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Halfspace atlases on an existing topological source, assembled from actual
local charts with ambient smooth representations. Compatibility and immersion
are conclusions; the physical map need not be globally injective. -/
noncomputable section
set_option linter.style.haveILetI false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas
variable {d : ℕ} [NeZero d]
variable {X : Type*} [TopologicalSpace X]

/-- A genuine topological chart together with local smooth ambient formulas.
These hypotheses concern the individual chart, not transitions between charts. -/
structure ChartData (F : X → Ambient d) where
  chart : OpenPartialHomeomorph X (EuclideanHalfSpace d)
  forward : Ambient d → Ambient d
  inverse : Ambient d → Ambient d
  forward_smooth : ∀x∈chart.source, ContDiffAt ℝ ∞ forward (F x)
  inverse_smooth : ∀y∈chart.target, ContDiffAt ℝ ∞ inverse y.val
  chart_eq : ∀x∈chart.source, (chart x).val=forward (F x)
  symm_eq : ∀y∈chart.target, F (chart.symm y)=inverse y.val

/-- Covering the existing source by the supplied physical charts. -/
structure AtlasData (F : X → Ambient d) where
  localChart : X → ChartData F
  mem_source : ∀x, x∈(localChart x).chart.source

namespace AtlasData
variable {F : X → Ambient d} (A : AtlasData F)

@[instance_reducible] def chartedSpace : ChartedSpace (EuclideanHalfSpace d) X where
  atlas := range (fun x => (A.localChart x).chart)
  chartAt x := (A.localChart x).chart
  mem_chart_source := A.mem_source
  chart_mem_atlas x := ⟨x,rfl⟩

/-- Every transition is the ambient composition of one forward formula and
another inverse formula, restricted to the genuine overlap. -/
theorem isManifold : letI := A.chartedSpace; IsManifold (𝓡∂ d) ∞ X := by
  letI := A.chartedSpace
  apply isManifold_of_contDiffOn
  intro c c' hc hc'
  obtain ⟨x,rfl⟩ := hc
  obtain ⟨y,rfl⟩ := hc'
  let B := A.localChart x
  let C := A.localChart y
  have heq : EqOn ((𝓡∂ d) ∘ (B.chart.symm ≫ₕ C.chart) ∘ (𝓡∂ d).symm)
      (C.forward ∘ B.inverse)
      ((𝓡∂ d).symm ⁻¹' (B.chart.symm ≫ₕ C.chart).source ∩ range (𝓡∂ d)) := by
    rintro z ⟨hz,⟨u,rfl⟩⟩
    simp only [mfld_simps] at hz ⊢
    change (C.chart (B.chart.symm u)).val=C.forward (B.inverse u.val)
    rw [C.chart_eq _ hz.2,B.symm_eq _ hz.1]
  apply ContDiffOn.congr _ heq
  rintro z ⟨hz,⟨u,rfl⟩⟩
  simp only [mfld_simps] at hz
  have hC := C.forward_smooth (B.chart.symm u) hz.2
  rw [B.symm_eq _ hz.1] at hC
  exact (hC.comp u.val (B.inverse_smooth u hz.1)).contDiffWithinAt

/-- The physical map is smooth for the constructed atlas. -/
theorem contMDiff_physical (hF : Continuous F) :
    letI := A.chartedSpace; ContMDiff (𝓡∂ d) (𝓡 d) ∞ F := by
  letI := A.chartedSpace
  letI := A.isManifold
  rw [contMDiff_iff]
  refine ⟨hF,?_⟩
  intro x y
  simp only [extChartAt,mfld_simps]
  apply ContDiffOn.congr (f := (A.localChart x).inverse)
  · rintro z ⟨⟨u,rfl⟩,hu⟩
    simp only [mfld_simps] at hu
    exact ((A.localChart x).inverse_smooth u hu).contDiffWithinAt
  · rintro z ⟨⟨u,rfl⟩,hu⟩
    simp only [mfld_simps] at hu ⊢
    exact (A.localChart x).symm_eq u hu

/-- The chart's smooth ambient forward map is a local differential left
inverse, proving immersion without global physical injectivity. -/
theorem mfderiv_physical_injective (hF : Continuous F) (x : X) :
    letI := A.chartedSpace;
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) F x) := by
  letI := A.chartedSpace
  letI := A.isManifold
  let B := (A.localChart x).forward
  have hi := (A.contMDiff_physical hF).mdifferentiableAt (x := x) (by simp)
  have hB : MDifferentiableAt (𝓡 d) (𝓡 d) B (F x) :=
    ((A.localChart x).forward_smooth x (A.mem_source x)).contMDiffAt.mdifferentiableAt (by simp)
  have heq : B ∘ F =ᶠ[𝓝 x] extChartAt (𝓡∂ d) x := by
    have hmem : ∀ᶠ z in 𝓝 x, z∈(A.localChart x).chart.source :=
      (A.localChart x).chart.open_source.mem_nhds (A.mem_source x)
    filter_upwards [hmem] with z hz
    change B (F z)=((A.localChart x).chart z).val
    exact ((A.localChart x).chart_eq z hz).symm
  have hcomp := mfderiv_comp x hB hi
  rw [heq.mfderiv_eq,mfderiv_extChartAt_self] at hcomp
  intro v v' hv
  have h := congrArg (fun D => D v) hcomp
  have h' := congrArg (fun D => D v') hcomp
  apply (tangentSpaceCast (𝓡 d) (extChartAt (𝓡∂ d) x x) ((B ∘ F) x)).injective
  exact h.trans ((congrArg (mfderiv (𝓡 d) (𝓡 d) B (F x)) hv).trans h'.symm)

/-- The boundary of the assembled atlas is read directly from the actual
chosen halfspace chart's zero depth. -/
theorem isBoundaryPoint_iff (x : X) :
    letI := A.chartedSpace;
    (𝓡∂ d).IsBoundaryPoint x ↔ ((A.localChart x).chart x).val 0=0 := by
  letI := A.chartedSpace
  letI := A.isManifold
  rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0=((A.localChart x).chart x).val 0) ↔ _
  exact eq_comm

end AtlasData
end ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.chartedSpace,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.isManifold,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.contMDiff_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.mfderiv_physical_injective,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.isBoundaryPoint_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
