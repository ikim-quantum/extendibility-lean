import ExtendibilityPaper.Geometry.NormalTubeNearestPoint

/-!
# Neighborhood of a boundary patch

The metric neighborhood of a compact boundary patch is the union of its
normal segments and the metric neighborhood of its edge. Interior nearest
points have actual normal displacement by Fermat's theorem. No curvature,
reach, or global normal-tube injectivity is needed for this decomposition.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- Actual boundary-patch neighborhoods split into normal segments and an
edge tube. Compactness is required only for the ambient patch image, and
the formula also covers empty patches and nonpositive radii. -/
theorem thickening_boundaryPatch_eq_normalTube_union
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) {S Γ : Set N}
    (hS : IsCompact (f.boundaryMap '' S)) (hΓ : Γ ⊆ S)
    (hedge : S \ interior S ⊆ Γ) (a : ℝ) :
    thickening a (f.boundaryMap '' S) =
      WorkingCollar.normalTube f normal '' (S ×ˢ Ioo (-a) a) ∪
        thickening a (f.boundaryMap '' Γ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀dist⟩ := mem_thickening_iff.mp hz
    obtain ⟨_, ⟨x, hx, rfl⟩, hxdist⟩ :=
      hS.exists_infDist_eq_dist ⟨f.boundaryMap x₀, x₀, hx₀, rfl⟩ z
    have hmin : IsMinOn (fun y => dist z (f.boundaryMap y)) S x := by
      intro y hy
      change dist z (f.boundaryMap x) ≤ dist z (f.boundaryMap y)
      rw [← hxdist]
      exact infDist_le_dist_of_mem ⟨y, hy, rfl⟩
    have hxa : dist z (f.boundaryMap x) < a := (hmin hx₀).trans_lt hx₀dist
    by_cases hxi : x ∈ interior S
    · have hlocal := hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hxi)
      obtain ⟨t, hzt, htdist⟩ := f.normal_direction_of_isLocalMin_dist normal z x hlocal
      exact Or.inl ⟨(x,t), ⟨hx, abs_lt.mp (htdist.trans_lt hxa)⟩, hzt.symm⟩
    · exact Or.inr (mem_thickening_iff.mpr
        ⟨f.boundaryMap x, ⟨x, hedge ⟨hx, hxi⟩, rfl⟩, hxa⟩)
  · rintro (⟨⟨x,t⟩, ⟨hx, ht⟩, rfl⟩ | hz)
    · exact mem_thickening_iff.mpr ⟨f.boundaryMap x, ⟨x, hx, rfl⟩,
        (f.normalTube_dist normal x t).trans_lt (abs_lt.mpr ht)⟩
    · exact thickening_subset_of_subset a (image_mono hΓ) hz

/-- Source-patch compactness is a convenient sufficient condition for the
ambient compactness used by the neighborhood decomposition. -/
theorem thickening_boundaryPatch_eq_normalTube_union_of_isCompact
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) {S Γ : Set N}
    (hS : IsCompact S) (hΓ : Γ ⊆ S) (hedge : S \ interior S ⊆ Γ) (a : ℝ) :
    thickening a (f.boundaryMap '' S) =
      WorkingCollar.normalTube f normal '' (S ×ˢ Ioo (-a) a) ∪
        thickening a (f.boundaryMap '' Γ) :=
  f.thickening_boundaryPatch_eq_normalTube_union normal
    (hS.image f.boundaryMap.contMDiff.continuous) hΓ hedge a

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.thickening_boundaryPatch_eq_normalTube_union,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.thickening_boundaryPatch_eq_normalTube_union_of_isCompact] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
