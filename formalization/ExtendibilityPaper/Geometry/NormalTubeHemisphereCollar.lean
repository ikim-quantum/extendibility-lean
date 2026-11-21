import ExtendibilityPaper.Geometry.NormalTubeHemisphere
import ExtendibilityPaper.Geometry.NearestPointLevelCoordinates

/-! Quantitative collars of actual hemisphere neighborhoods. The patch's
reach is derived from the embedded boundary tube and the reach of its edge.
Its neighborhood boundary then has the proved unit normal, Lipschitz bound,
and full signed collar. These are C¹/metric conclusions; smoothing the
boundary to C∞ remains a separate construction. -/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [CompactSpace N]
variable (f : ImmersedRegion d M N) (normal : f.UnitNormal) {R : ℝ} (hR : 0<R)
variable (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
variable (S Γ : Set N) (hS : IsCompact (f.boundaryMap '' S))
variable (hΓS : Γ ⊆ S) (hboundary : S \ interior S ⊆ Γ)
variable (hΓreach : ∀ z ∈ thickening R (f.boundaryMap '' Γ),
  ∃! q : Ambient d,q ∈ f.boundaryMap '' Γ ∧ dist z q=infDist z (f.boundaryMap '' Γ))

include normal hR hTube Γ hS hΓS hboundary hΓreach

/-- The actual patch-distance square is C¹ throughout its reach tube. -/
theorem boundaryPatch_infDist_sq_contDiffOn :
    ContDiffOn ℝ 1 (fun z : Ambient d => infDist z (f.boundaryMap '' S)^2)
      (thickening R (f.boundaryMap '' S)) :=
  NearestPoint.contDiffOn_one_infDist_sq hS R
    (fun _ hz => f.existsUnique_nearest_subset_of_mem_thickening normal hR hTube
      S Γ hS hΓS hboundary hΓreach hz)

/-- The unsmoothed hemisphere neighborhood has an actual unit Lipschitz
normal and a globally injective signed collar, with explicit depth bounds. -/
theorem boundaryPatch_frontier_normal_bounds {w : ℝ} (hw : 0<w) (hwR : w≤R/2) :
    (∀ x ∈ frontier (thickening w (f.boundaryMap '' S)),
      ‖NearestPoint.levelNormal hS R w x‖=1) ∧
      LipschitzOnWith ⟨w⁻¹,inv_nonneg.mpr hw.le⟩
        (NearestPoint.levelNormal hS R w) (frontier (thickening w (f.boundaryMap '' S))) ∧
      InjOn (NearestPoint.levelNormalMap hS R w)
        (frontier (thickening w (f.boundaryMap '' S)) ×ˢ Ioo (-w) (R-w)) := by
  have hreach := fun z hz => f.existsUnique_nearest_subset_of_mem_thickening
    normal hR hTube S Γ hS hΓS hboundary hΓreach (z:=z) hz
  obtain ⟨hunit,hLip⟩ := NearestPoint.levelNormal_frontier_bounds hS R hR hreach hw hwR
  refine ⟨hunit,hLip,?_⟩
  rw [NearestPoint.frontier_thickening_eq_infDist_level _ hw]
  exact NearestPoint.levelNormalMap_injOn hS R hreach hw (by linarith)

/-- The whole positive-distance part of the hemisphere tube is the actual
product collar of any intermediate distance level. The forward map is the
literal normal displacement and its inverse uses the nearest-point readout. -/
def boundaryPatch_levelTubeHomeomorph {w : ℝ} (hw : 0<w) (hwR : w<R) :
    ({x : Ambient d // infDist x (f.boundaryMap '' S)=w} × Ioo (-w) (R-w)) ≃ₜ
      {z : Ambient d // 0 < infDist z (f.boundaryMap '' S) ∧
        z ∈ thickening R (f.boundaryMap '' S)} :=
  NearestPoint.levelTubeHomeomorph hS R
    (fun _ hz => f.existsUnique_nearest_subset_of_mem_thickening normal hR hTube
      S Γ hS hΓS hboundary hΓreach hz) hw hwR

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryPatch_infDist_sq_contDiffOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryPatch_frontier_normal_bounds,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryPatch_levelTubeHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
