import ExtendibilityPaper.Geometry.NormalTubeHemisphere
import ExtendibilityPaper.Geometry.NearestPointContinuity

/-! Actual continuous metric projection onto a compact boundary patch.
The reach of the patch follows from the embedded boundary tube and the
reach of its edge. On its normal segments this projection is the original
boundary point, with no assumed projection formula. -/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [CompactSpace N]

/-- The chosen nearest-point map of a compact hemisphere is continuous,
using only the manuscript's boundary-tube and equator-reach hypotheses. -/
theorem continuous_nearest_boundaryPatch (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R : ℝ} (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (S Γ : Set N) (hS : IsCompact (f.boundaryMap '' S))
    (hΓS : Γ ⊆ S) (hboundary : S \ interior S ⊆ Γ)
    (hΓreach : ∀ z ∈ thickening R (f.boundaryMap '' Γ),
      ∃! w : Ambient d, w ∈ f.boundaryMap '' Γ ∧
        dist z w = infDist z (f.boundaryMap '' Γ)) :
    Continuous (NearestPoint.map hS R) :=
  NearestPoint.continuous_map_of_existsUnique hS R
    (fun _ hz => f.existsUnique_nearest_subset_of_mem_thickening normal hR hTube
      S Γ hS hΓS hboundary hΓreach hz)

/-- On any normal segment over the patch, the actual chosen metric
projection is its original foot. Uniqueness follows from the full embedded
boundary tube, and does not require equator reach. -/
theorem nearest_boundaryPatch_normalTube (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R a : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    {S : Set N} (hS : IsCompact (f.boundaryMap '' S))
    (x : N) (hx : x ∈ S) (t : ℝ) (htR : |t| < R) (hta : |t| < a) :
    (NearestPoint.map hS a
      ⟨WorkingCollar.normalTube f normal (x,t), mem_thickening_iff.mpr
        ⟨f.boundaryMap x,⟨x,hx,rfl⟩,(f.normalTube_dist normal x t).trans_lt hta⟩⟩).val =
      f.boundaryMap x := by
  let z : thickening a (f.boundaryMap '' S) :=
    ⟨WorkingCollar.normalTube f normal (x,t),mem_thickening_iff.mpr
      ⟨f.boundaryMap x,⟨x,hx,rfl⟩,(f.normalTube_dist normal x t).trans_lt hta⟩⟩
  change (NearestPoint.map hS a z).val = f.boundaryMap x
  obtain ⟨y,hy,heq⟩ := (NearestPoint.map hS a z).property
  have hyle : dist z.val (f.boundaryMap y) ≤ dist z.val (f.boundaryMap x) := by
    rw [heq]
    exact NearestPoint.map_dist_le hS a z _ ⟨x,hx,rfl⟩
  have hynear : NormalTube.IsNearest f.boundaryMap
      (WorkingCollar.normalTube f normal (x,t)) y := by
    intro v
    exact hyle.trans (f.normalTube_isNearest normal hTube x t htR v)
  have hyx := f.normalTube_nearest_unique normal hTube x t htR y hynear
  exact heq.symm.trans (congrArg f.boundaryMap hyx)

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.continuous_nearest_boundaryPatch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.nearest_boundaryPatch_normalTube] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
