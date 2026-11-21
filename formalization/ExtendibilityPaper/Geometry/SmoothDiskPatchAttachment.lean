import ExtendibilityPaper.Geometry.SmoothDiskOuterBoundary
import ExtendibilityPaper.Geometry.NormalTubeNearestPoint

/-!
# Exact attachment of a patch neighborhood to the outer disk boundary

The closed metric neighborhood of a compact boundary patch meets the actual
outer parallel boundary exactly over that same patch. Open patch neighborhoods
do not meet the outer boundary. The full closed endpoint is retained, and no
equator reach, complement-ball topology, or attachment certificate is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hTube in
/-- At the closed endpoint of a normal segment, the compact subset tube
contains that point exactly when it contains the original boundary foot. -/
theorem normalTube_mem_cthickening_boundarySubset_iff
    (S : Set (Ambient d)) (hS : IsCompact S) (hsub : S ⊆ range F.boundaryMap)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) (x : Boundary d) :
    WorkingCollar.normalTube F.toImmersedRegion normal (x,a) ∈ cthickening a S ↔
      F.boundaryMap x ∈ S := by
  have ht : |a| < R := by rwa [abs_of_nonneg ha]
  have hdist : dist (WorkingCollar.normalTube F.toImmersedRegion normal (x,a))
      (F.boundaryMap x) = a :=
    (F.toImmersedRegion.normalTube_dist normal x a).trans (abs_of_nonneg ha)
  constructor
  · intro hz
    rw [hS.cthickening_eq_biUnion_closedBall ha] at hz
    obtain ⟨q,hq,hd⟩ := mem_iUnion₂.mp hz
    obtain ⟨y,rfl⟩ := hsub hq
    have hymin : NormalTube.IsNearest F.toImmersedRegion.boundaryMap
        (WorkingCollar.normalTube F.toImmersedRegion normal (x,a)) y := by
      intro u
      calc
        _ ≤ a := mem_closedBall.mp hd
        _ = dist (WorkingCollar.normalTube F.toImmersedRegion normal (x,a)) (F.boundaryMap x) :=
          hdist.symm
        _ ≤ _ := F.toImmersedRegion.normalTube_isNearest normal hTube x a ht u
    have hyx := F.toImmersedRegion.normalTube_nearest_unique normal hTube x a ht y hymin
    rwa [hyx] at hq
  · intro hx
    exact mem_cthickening_of_dist_le _ (F.boundaryMap x) a S hx hdist.le

include hTube in
/-- No point at exact full-boundary normal distance `a` lies in the strict
`a`-neighborhood of any boundary subset. Compactness of the subset is unnecessary. -/
theorem normalTube_not_mem_thickening_boundarySubset
    (S : Set (Ambient d)) (hsub : S ⊆ range F.boundaryMap)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) (x : Boundary d) :
    WorkingCollar.normalTube F.toImmersedRegion normal (x,a) ∉ thickening a S := by
  intro hz
  obtain ⟨q,hq,hd⟩ := mem_thickening_iff.mp hz
  obtain ⟨y,rfl⟩ := hsub hq
  have ht : |a| < R := by rwa [abs_of_nonneg ha]
  have hh := F.toImmersedRegion.normalTube_isNearest normal hTube x a ht y
  have hdist : dist (WorkingCollar.normalTube F.toImmersedRegion normal (x,a))
      (F.boundaryMap x) = a :=
    (F.toImmersedRegion.normalTube_dist normal x a).trans (abs_of_nonneg ha)
  change dist (WorkingCollar.normalTube F.toImmersedRegion normal (x,a)) (F.boundaryMap x) ≤
    dist (WorkingCollar.normalTube F.toImmersedRegion normal (x,a)) (F.boundaryMap y) at hh
  rw [hdist] at hh
  exact (not_lt_of_ge hh) hd

/-- The actual patch neighborhood is contained in the full outer neighborhood. -/
theorem cthickening_boundaryPatch_subset_outerNeighborhood (A : Set (Boundary d)) (a : ℝ) :
    cthickening a (F.boundaryMap '' A) ⊆ cthickening a F.image :=
  cthickening_subset_of_subset a ((image_subset_range F.boundaryMap A).trans F.boundary_subset_image)

include hR hTube

/-- The exact closed-endpoint attachment criterion in original source coordinates. -/
theorem outerBoundaryMap_mem_cthickening_patch_iff
    (A : Set (Boundary d)) (hA : IsCompact (F.boundaryMap '' A))
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) (x : Boundary d) :
    F.outerBoundaryMap normal hR hTube a x ∈ cthickening a (F.boundaryMap '' A) ↔ x ∈ A := by
  have hh := F.normalTube_mem_cthickening_boundarySubset_iff
    (F.outwardNormal normal hR hTube) (F.outwardNormal_normalTube_injOn normal hR hTube)
    (F.boundaryMap '' A) hA (image_subset_range _ _) ha haR x
  change F.outerBoundaryMap normal hR hTube a x ∈ cthickening a (F.boundaryMap '' A) ↔
    F.boundaryMap x ∈ F.boundaryMap '' A at hh
  rw [hh]
  constructor
  · rintro ⟨y,hy,he⟩
    exact F.boundaryMap_injective he ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- The literal intersection of the compact patch neighborhood with the
actual outer frontier is precisely the parallel image of that patch. -/
theorem cthickening_patch_inter_outerFrontier
    (A : Set (Boundary d)) (hA : IsCompact (F.boundaryMap '' A))
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    cthickening a (F.boundaryMap '' A) ∩ frontier (cthickening a F.image) =
      F.outerBoundaryMap normal hR hTube a '' A := by
  rw [F.frontier_cthickening_image_eq_outerBoundary normal hR hTube ha haR]
  ext z
  constructor
  · rintro ⟨hz,⟨x,rfl⟩⟩
    exact ⟨x,(F.outerBoundaryMap_mem_cthickening_patch_iff normal hR hTube A hA ha haR x).mp hz,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(F.outerBoundaryMap_mem_cthickening_patch_iff normal hR hTube A hA ha haR x).mpr hx,
      ⟨x,rfl⟩⟩

/-- Strict patch neighborhoods are disjoint from the whole actual outer frontier. -/
theorem thickening_patch_disjoint_outerFrontier
    (A : Set (Boundary d)) {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    Disjoint (thickening a (F.boundaryMap '' A)) (frontier (cthickening a F.image)) := by
  apply Set.disjoint_left.mpr
  intro z hz hfront
  rw [F.frontier_cthickening_image_eq_outerBoundary normal hR hTube ha haR] at hfront
  obtain ⟨x,rfl⟩ := hfront
  exact F.normalTube_not_mem_thickening_boundarySubset
    (F.outwardNormal normal hR hTube) (F.outwardNormal_normalTube_injOn normal hR hTube)
    (F.boundaryMap '' A) (image_subset_range _ _) ha haR x hz

/-- The closed endpoint over each source patch point is actually retained. -/
theorem outerBoundaryMap_mem_patch_attachment
    (A : Set (Boundary d)) (hA : IsCompact (F.boundaryMap '' A))
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) {x : Boundary d} (hx : x ∈ A) :
    F.outerBoundaryMap normal hR hTube a x ∈
      cthickening a (F.boundaryMap '' A) ∩ frontier (cthickening a F.image) := by
  rw [F.cthickening_patch_inter_outerFrontier normal hR hTube A hA ha haR]
  exact ⟨x,hx,rfl⟩

/-- The exact attachment carries the original source-patch topology, with
literal outward parallel forward map. -/
def patchAttachmentHomeomorph
    (A : Set (Boundary d)) (hA : IsCompact (F.boundaryMap '' A))
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    A ≃ₜ ↥(cthickening a (F.boundaryMap '' A) ∩ frontier (cthickening a F.image)) := by
  let h : IsEmbedding (fun x : A => F.outerBoundaryMap normal hR hTube a x.val) :=
    (F.outerBoundaryMap_isClosedEmbedding normal hR hTube ha haR).isEmbedding.comp
      IsEmbedding.subtypeVal
  refine h.toHomeomorph.trans (Homeomorph.setCongr ?_)
  change range (A.domRestrict (F.outerBoundaryMap normal hR hTube a)) = _
  rw [range_domRestrict]
  exact (F.cthickening_patch_inter_outerFrontier normal hR hTube A hA ha haR).symm

@[simp] theorem patchAttachmentHomeomorph_apply
    (A : Set (Boundary d)) (hA : IsCompact (F.boundaryMap '' A))
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) (x : A) :
    (F.patchAttachmentHomeomorph normal hR hTube A hA ha haR x).val =
      F.outerBoundaryMap normal hR hTube a x.val := rfl

/-- The actual lower hemisphere attaches along exactly its own parallel disk. -/
theorem cthickening_lowerPatch_inter_outerFrontier (i : Fin d)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    cthickening a (F.lowerPatch i) ∩ frontier (cthickening a F.image) =
      F.outerBoundaryMap normal hR hTube a '' lowerHemisphere i :=
  F.cthickening_patch_inter_outerFrontier normal hR hTube (lowerHemisphere i)
    (F.isCompact_lowerPatch i) ha haR

/-- The actual upper hemisphere has the identical exact attachment statement. -/
theorem cthickening_upperPatch_inter_outerFrontier (i : Fin d)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    cthickening a (F.upperPatch i) ∩ frontier (cthickening a F.image) =
      F.outerBoundaryMap normal hR hTube a '' upperHemisphere i :=
  F.cthickening_patch_inter_outerFrontier normal hR hTube (upperHemisphere i)
    (F.isCompact_upperPatch i) ha haR

theorem thickening_lowerPatch_disjoint_outerFrontier (i : Fin d)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    Disjoint (thickening a (F.lowerPatch i)) (frontier (cthickening a F.image)) :=
  F.thickening_patch_disjoint_outerFrontier normal hR hTube (lowerHemisphere i) ha haR

theorem thickening_upperPatch_disjoint_outerFrontier (i : Fin d)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    Disjoint (thickening a (F.upperPatch i)) (frontier (cthickening a F.image)) :=
  F.thickening_patch_disjoint_outerFrontier normal hR hTube (upperHemisphere i) ha haR

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalTube_mem_cthickening_boundarySubset_iff,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalTube_not_mem_thickening_boundarySubset,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.cthickening_boundaryPatch_subset_outerNeighborhood,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_mem_cthickening_patch_iff,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.cthickening_patch_inter_outerFrontier,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.thickening_patch_disjoint_outerFrontier,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_mem_patch_attachment,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchAttachmentHomeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchAttachmentHomeomorph_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.cthickening_lowerPatch_inter_outerFrontier,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.cthickening_upperPatch_inter_outerFrontier,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.thickening_lowerPatch_disjoint_outerFrontier,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.thickening_upperPatch_disjoint_outerFrontier] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
