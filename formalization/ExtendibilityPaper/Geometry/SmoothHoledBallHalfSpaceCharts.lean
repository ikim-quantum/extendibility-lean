import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasPullback
import ExtendibilityPaper.Geometry.SmoothHoledBall

/-!
# Physical halfspace charts on a literal smooth holed ball

The genuine smooth product defining function already identifies the outer
closed ball minus the open hole as a regular sublevel. This module transports
its actual IFT charts to the literal intersection set, retaining the physical
subtype projection and the two actual boundary components. This avoids new
chart choices or separate unproved gluing assumptions at either boundary.
No topological annulus classification is asserted.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothHoledBall

variable {d : ℕ} [NeZero d]
variable {g : Ambient d → ℝ} {w L : ℝ} {c : Ambient d}

/-- The literal ambient region, with both boundary components retained. -/
def literalRegion (g : Ambient d → ℝ) (w : ℝ) (c : Ambient d) (L : ℝ) : Set (Ambient d) :=
  closedBall c L ∩ {z | w ≤ g z}

omit [NeZero d] in
theorem mem_literalRegion_iff (z : Ambient d) :
    z ∈ literalRegion g w c L ↔ ‖z-c‖ ≤ L ∧ w ≤ g z := by
  simp only [literalRegion, mem_inter_iff, mem_closedBall, dist_eq_norm, mem_ofPred_eq]

omit [NeZero d] in
theorem literalRegion_eq_closedBall_sdiff :
    literalRegion g w c L = closedBall c L \ {z | g z < w} := by
  ext z
  simp only [literalRegion, mem_inter_iff, mem_sdiff, mem_ofPred_eq, not_lt]

omit [NeZero d] in
theorem literalRegion_eq_sublevel (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L) :
    literalRegion g w c L = {z | definingFunction g w c L z ≤ 0} := by
  rw [literalRegion_eq_closedBall_sdiff, sublevel_eq hL hhole]

/-- This homeomorphism is just the literal equality of the two ambient sets. -/
def literalRegionHomeomorph (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L) :
    literalRegion g w c L ≃ₜ Source g w c L :=
  Homeomorph.setCongr (literalRegion_eq_sublevel hL hhole)

omit [NeZero d] in
theorem literalRegionHomeomorph_val (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L)
    (x : literalRegion g w c L) : (literalRegionHomeomorph hL hhole x).val = x.val := rfl

variable (hg : ContDiff ℝ ∞ g) (hL : 0 < L)
variable (hhole : {z | g z ≤ w} ⊆ ball c L)
variable (hreg : ∀ z : {z : Ambient d | g z = w}, 0 < ‖fderiv ℝ g z.val‖)

/-- A constructed physical halfspace chart at every actual region point. -/
def literalChartData (x : literalRegion g w c L) :
    ImmersedHalfSpaceAtlas.ChartData (Subtype.val : literalRegion g w c L → Ambient d) :=
  ImmersedHalfSpaceAtlas.sublevelPullbackChart (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)
    (literalRegionHomeomorph hL hhole).toOpenPartialHomeomorph (fun _ _ => rfl) x

theorem mem_literalChartData_source (x : literalRegion g w c L) :
    x ∈ (literalChartData hg hL hhole hreg x).chart.source :=
  ImmersedHalfSpaceAtlas.mem_sublevelPullbackChart_source (contDiff_definingFunction hg w c L)
    (norm_fderiv_pos_zero hg hL hhole hreg)
    (literalRegionHomeomorph hL hhole).toOpenPartialHomeomorph (fun _ _ => rfl) x (mem_univ _)

theorem literalChartData_boundary_iff (x : literalRegion g w c L) :
    ((literalChartData hg hL hhole hreg x).chart x).val 0 = 0 ↔
      g x.val = w ∨ ‖x.val-c‖ = L := by
  have hb := ImmersedHalfSpaceAtlas.sublevelPullbackChart_boundary_iff
    (contDiff_definingFunction hg w c L) (norm_fderiv_pos_zero hg hL hhole hreg)
    (literalRegionHomeomorph hL hhole).toOpenPartialHomeomorph
    (F := Subtype.val) (fun _ _ => rfl) x (mem_univ _)
  change ((literalChartData hg hL hhole hreg x).chart x).val 0 = 0 ↔
    definingFunction g w c L x.val = 0 at hb
  rw [hb]
  have he := Set.ext_iff.mp (zero_level_eq (g := g) (w := w) (c := c) hL) x.val
  simpa only [mem_ofPred_eq, mem_union, mem_sphere, dist_eq_norm] using he

include hg hL hhole hreg in
theorem exists_literal_chartData (x : literalRegion g w c L) :
    ∃ C : ImmersedHalfSpaceAtlas.ChartData (Subtype.val : literalRegion g w c L → Ambient d),
      x ∈ C.chart.source ∧ ((C.chart x).val 0 = 0 ↔ g x.val = w ∨ ‖x.val-c‖ = L) :=
  ⟨literalChartData hg hL hhole hreg x, mem_literalChartData_source hg hL hhole hreg x,
    literalChartData_boundary_iff hg hL hhole hreg x⟩

/-- The concrete charts cover the inherited topology of the literal region. -/
def literalAtlasData :
    ImmersedHalfSpaceAtlas.AtlasData (Subtype.val : literalRegion g w c L → Ambient d) where
  localChart := literalChartData hg hL hhole hreg
  mem_source := mem_literalChartData_source hg hL hhole hreg

theorem literal_isManifold :
    letI := (literalAtlasData hg hL hhole hreg).chartedSpace
    IsManifold (𝓡∂ d) ∞ (literalRegion g w c L) :=
  (literalAtlasData hg hL hhole hreg).isManifold

theorem contMDiff_literal_coe :
    letI := (literalAtlasData hg hL hhole hreg).chartedSpace
    ContMDiff (𝓡∂ d) (𝓡 d) ∞ (Subtype.val : literalRegion g w c L → Ambient d) :=
  (literalAtlasData hg hL hhole hreg).contMDiff_physical continuous_subtype_val

theorem mfderiv_literal_coe_injective (x : literalRegion g w c L) :
    letI := (literalAtlasData hg hL hhole hreg).chartedSpace
    Function.Injective (mfderiv (𝓡∂ d) (𝓡 d)
      (Subtype.val : literalRegion g w c L → Ambient d) x) :=
  (literalAtlasData hg hL hhole hreg).mfderiv_physical_injective continuous_subtype_val x

theorem literal_isBoundaryPoint_iff (x : literalRegion g w c L) :
    letI := (literalAtlasData hg hL hhole hreg).chartedSpace
    (𝓡∂ d).IsBoundaryPoint x ↔ g x.val = w ∨ ‖x.val-c‖ = L := by
  let := (literalAtlasData hg hL hhole hreg).chartedSpace
  exact ((literalAtlasData hg hL hhole hreg).isBoundaryPoint_iff x).trans
    (literalChartData_boundary_iff hg hL hhole hreg x)

include hg hL hhole hreg in
/-- Native or common-exterior copies may use any actual open local part of
the literal region. The physical map need not be globally injective. -/
theorem exists_pullback_chartData {X : Type*} [TopologicalSpace X] {F : X → Ambient d}
    (e : OpenPartialHomeomorph X (literalRegion g w c L))
    (hphysical : ∀ z ∈ e.source, F z = (e z).val) (x : X) (hx : x ∈ e.source) :
    ∃ C : ImmersedHalfSpaceAtlas.ChartData F,
      x ∈ C.chart.source ∧ ((C.chart x).val 0 = 0 ↔ g (F x) = w ∨ ‖F x-c‖ = L) := by
  let C := literalChartData hg hL hhole hreg (e x)
  refine ⟨C.pullback e hphysical, ⟨hx, mem_literalChartData_source hg hL hhole hreg (e x)⟩, ?_⟩
  rw [hphysical x hx]
  exact literalChartData_boundary_iff hg hL hhole hreg (e x)

end ExtendibilityPaper.Geometry.SmoothHoledBall

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalRegion,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.mem_literalRegion_iff,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalRegion_eq_closedBall_sdiff,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalRegion_eq_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalRegionHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalRegionHomeomorph_val,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalChartData,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.mem_literalChartData_source,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalChartData_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.exists_literal_chartData,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literalAtlasData,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literal_isManifold,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.contMDiff_literal_coe,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.mfderiv_literal_coe_injective,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.literal_isBoundaryPoint_iff,
      ``ExtendibilityPaper.Geometry.SmoothHoledBall.exists_pullback_chartData] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
