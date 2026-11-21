import ExtendibilityPaper.Geometry.NormalTubePatchNeighborhood
import ExtendibilityPaper.Geometry.NormalTubeNearestPoint

/-! The exact overlap of the metric neighborhoods of two boundary patches.
The two patches may meet only on the specified equator. Below the embedded
normal-tube radius, points outside its equator neighborhood cannot belong
to both patch neighborhoods: their unique normal coordinates would put the
same source point in both patches. All neighborhoods are open. -/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

/-- The overlap of two hemisphere neighborhoods is exactly the equator
tube. The statement allows arbitrary compact boundary patches with the
same boundary conditions, including empty patches and an empty equator. -/
theorem thickening_boundaryPatch_inter_eq (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) {R a : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube f normal) (univ ×ˢ Ioo (-R) R))
    (haR : a ≤ R) {S₁ S₂ Γ : Set N}
    (hS₁ : IsCompact (f.boundaryMap '' S₁))
    (hS₂ : IsCompact (f.boundaryMap '' S₂))
    (hΓ₁ : Γ ⊆ S₁) (hΓ₂ : Γ ⊆ S₂)
    (hedge₁ : S₁ \ interior S₁ ⊆ Γ) (hedge₂ : S₂ \ interior S₂ ⊆ Γ)
    (hinter : S₁ ∩ S₂ ⊆ Γ) :
    thickening a (f.boundaryMap '' S₁) ∩ thickening a (f.boundaryMap '' S₂) =
      thickening a (f.boundaryMap '' Γ) := by
  apply Subset.antisymm
  · intro z hz
    rw [f.thickening_boundaryPatch_eq_normalTube_union normal hS₁ hΓ₁ hedge₁ a] at hz
    rcases hz.1 with hnormal₁ | hΓz
    · rw [f.thickening_boundaryPatch_eq_normalTube_union normal hS₂ hΓ₂ hedge₂ a] at hz
      rcases hz.2 with hnormal₂ | hΓz
      · obtain ⟨⟨x,t⟩,⟨hx,ht⟩,hxt⟩ := hnormal₁
        obtain ⟨⟨y,s⟩,⟨hy,hs⟩,hys⟩ := hnormal₂
        have hxy : (x,t) = (y,s) := hTube
          ⟨mem_univ _, lt_of_le_of_lt (neg_le_neg haR) ht.1, ht.2.trans_le haR⟩
          ⟨mem_univ _, lt_of_le_of_lt (neg_le_neg haR) hs.1, hs.2.trans_le haR⟩
          (hxt.trans hys.symm)
        have hxy' : x = y := congrArg Prod.fst hxy
        have hxΓ : x ∈ Γ := hinter ⟨hx, hxy' ▸ hy⟩
        apply mem_thickening_iff.mpr
        refine ⟨f.boundaryMap x,⟨x,hxΓ,rfl⟩,?_⟩
        rw [← hxt, f.normalTube_dist normal]
        exact abs_lt.mpr ht
      · exact hΓz
    · exact hΓz
  · intro z hz
    obtain ⟨w,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
    exact ⟨mem_thickening_iff.mpr ⟨f.boundaryMap x,⟨x,hΓ₁ hx,rfl⟩,hd⟩,
      mem_thickening_iff.mpr ⟨f.boundaryMap x,⟨x,hΓ₂ hx,rfl⟩,hd⟩⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.ImmersedRegion.thickening_boundaryPatch_inter_eq do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in patch-neighborhood intersection"
