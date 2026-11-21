import ExtendibilityPaper.Geometry.NormalTubeNearestPoint

/-! Nearest-point uniqueness for a closed boundary patch. The argument is
independent of a hemisphere parametrization: interior minimizers use the
actual injective normal tube, while all remaining minimizers lie on the
specified boundary subset and use its nearest-point uniqueness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.ImmersedRegion
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [CompactSpace N]

/-- A compact nonempty patch has a unique nearest source point below the
tube radius if its noninterior points lie on a subset with the same nearest
point uniqueness. Normality of interior minimizers is proved by differentiation. -/
theorem existsUnique_nearest_on_subset (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R : ℝ} (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (S Γ : Set N) (hS : IsCompact (f.boundaryMap '' S)) (hne : S.Nonempty)
    (hΓS : Γ ⊆ S) (hboundary : S \ interior S ⊆ Γ)
    (hΓreach : ∀ z : Ambient d, (f.boundaryMap '' Γ).Nonempty →
      infDist z (f.boundaryMap '' Γ) < R →
      ∃! w : Ambient d, w ∈ f.boundaryMap '' Γ ∧
        dist z w = infDist z (f.boundaryMap '' Γ))
    (z : Ambient d) (hz : infDist z (f.boundaryMap '' S) < R) :
    ∃! x : N, x ∈ S ∧ dist z (f.boundaryMap x) = infDist z (f.boundaryMap '' S) := by
  have hFinj : Function.Injective f.boundaryMap := by
    intro x y hxy
    have he : (x,(0:ℝ)) = (y,0) := hTube
      ⟨mem_univ _,neg_neg_of_pos hR,hR⟩ ⟨mem_univ _,neg_neg_of_pos hR,hR⟩
      (by simpa only [WorkingCollar.normalTube,zero_smul,add_zero] using hxy)
    exact congrArg Prod.fst he
  by_cases hi : ∃ x ∈ interior S,
      dist z (f.boundaryMap x) = infDist z (f.boundaryMap '' S)
  · obtain ⟨x,hxi,hxd⟩ := hi
    have hmin : IsMinOn (fun y => dist z (f.boundaryMap y)) S x := by
      intro y hy
      change dist z (f.boundaryMap x) ≤ dist z (f.boundaryMap y)
      rw [hxd]
      exact infDist_le_dist_of_mem ⟨y,hy,rfl⟩
    have hlocal := hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hxi)
    obtain ⟨t,hzt,htd⟩ := f.normal_direction_of_isLocalMin_dist normal z x hlocal
    have htR : |t| < R := htd.trans_lt (hxd.trans_lt hz)
    have hxglobal : NormalTube.IsNearest f.boundaryMap z x := by
      rw [hzt]
      exact f.normalTube_isNearest normal hTube x t htR
    refine ⟨x,⟨interior_subset hxi,hxd⟩,?_⟩
    intro y hy
    have hyglobal : NormalTube.IsNearest f.boundaryMap z y := by
      intro v
      rw [hy.2,← hxd]
      exact hxglobal v
    apply f.normalTube_nearest_unique normal hTube x t htR y
    rwa [hzt] at hyglobal
  · obtain ⟨w,⟨x,hx,rfl⟩,hxd⟩ := hS.exists_infDist_eq_dist (hne.image f.boundaryMap) z
    have hallΓ : ∀ y ∈ S,
        dist z (f.boundaryMap y) = infDist z (f.boundaryMap '' S) → y ∈ Γ := by
      intro y hy hyd
      exact hboundary ⟨hy,fun hyi => hi ⟨y,hyi,hyd⟩⟩
    have hxΓ := hallΓ x hx hxd.symm
    have hdistΓ : infDist z (f.boundaryMap '' Γ) = infDist z (f.boundaryMap '' S) := by
      apply le_antisymm
      · exact (infDist_le_dist_of_mem (show f.boundaryMap x ∈ f.boundaryMap '' Γ from
          ⟨x,hxΓ,rfl⟩)).trans hxd.symm.le
      · exact infDist_le_infDist_of_subset (image_mono hΓS) ⟨f.boundaryMap x,⟨x,hxΓ,rfl⟩⟩
    obtain ⟨w,hw,hwu⟩ := hΓreach z ⟨f.boundaryMap x,⟨x,hxΓ,rfl⟩⟩ (hdistΓ.trans_lt hz)
    have hxw : f.boundaryMap x = w := hwu _ ⟨⟨x,hxΓ,rfl⟩,by rw [hdistΓ]; exact hxd.symm⟩
    refine ⟨x,⟨hx,hxd.symm⟩,?_⟩
    intro y hy
    have hyΓ := hallΓ y hy.1 hy.2
    have hyw : f.boundaryMap y = w := hwu _ ⟨⟨y,hyΓ,rfl⟩,by rw [hdistΓ]; exact hy.2⟩
    exact hFinj (hyw.trans hxw.symm)

/-- Image-level nearest-point uniqueness for the actual patch, including
its boundary. This is the conclusion needed for closed hemispheres. -/
theorem existsUnique_nearest_on_subset_image (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R : ℝ} (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (S Γ : Set N) (hS : IsCompact (f.boundaryMap '' S)) (hne : S.Nonempty)
    (hΓS : Γ ⊆ S) (hboundary : S \ interior S ⊆ Γ)
    (hΓreach : ∀ z : Ambient d, (f.boundaryMap '' Γ).Nonempty →
      infDist z (f.boundaryMap '' Γ) < R →
      ∃! w : Ambient d, w ∈ f.boundaryMap '' Γ ∧
        dist z w = infDist z (f.boundaryMap '' Γ))
    (z : Ambient d) (hz : infDist z (f.boundaryMap '' S) < R) :
    ∃! w : Ambient d, w ∈ f.boundaryMap '' S ∧
      dist z w = infDist z (f.boundaryMap '' S) := by
  obtain ⟨x,hx,hxu⟩ := f.existsUnique_nearest_on_subset normal hR hTube S Γ hS hne
    hΓS hboundary hΓreach z hz
  refine ⟨f.boundaryMap x,⟨⟨x,hx.1,rfl⟩,hx.2⟩,?_⟩
  rintro w ⟨⟨y,hy,rfl⟩,hyd⟩
  exact congrArg f.boundaryMap (hxu y ⟨hy,hyd⟩)

/-- The metric-neighborhood formulation also handles an empty patch or an
empty boundary subset: their metric thickenings are empty. -/
theorem existsUnique_nearest_subset_of_mem_thickening (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R : ℝ} (hR : 0 < R)
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (S Γ : Set N) (hS : IsCompact (f.boundaryMap '' S))
    (hΓS : Γ ⊆ S) (hboundary : S \ interior S ⊆ Γ)
    (hΓreach : ∀ z ∈ thickening R (f.boundaryMap '' Γ),
      ∃! w : Ambient d, w ∈ f.boundaryMap '' Γ ∧
        dist z w = infDist z (f.boundaryMap '' Γ))
    {z : Ambient d} (hz : z ∈ thickening R (f.boundaryMap '' S)) :
    ∃! w : Ambient d, w ∈ f.boundaryMap '' S ∧
      dist z w = infDist z (f.boundaryMap '' S) := by
  obtain ⟨w,⟨x,hx,rfl⟩,hxd⟩ := mem_thickening_iff.mp hz
  apply f.existsUnique_nearest_on_subset_image normal hR hTube S Γ hS ⟨x,hx⟩
    hΓS hboundary
  · intro z hΓne hdist
    exact hΓreach z ((mem_thickening_iff_infDist_lt hΓne).mpr hdist)
  · exact (infDist_le_dist_of_mem (show f.boundaryMap x ∈ f.boundaryMap '' S from
      ⟨x,hx,rfl⟩)).trans_lt hxd

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.existsUnique_nearest_on_subset,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.existsUnique_nearest_on_subset_image,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.existsUnique_nearest_subset_of_mem_thickening] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
