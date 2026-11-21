import ExtendibilityPaper.Geometry.SmoothDiskRecipeBoundary
import ExtendibilityPaper.Geometry.SmoothDiskPatchAttachment
import ExtendibilityPaper.Geometry.SmoothDiskOpenNeighborhood
import ExtendibilityPaper.Geometry.RoundHemisphereStereographic

/-!
# Actual attachment faces of the half-open recipe caps

The closure of `BC` meets the outer support frontier exactly in the outward
parallel lower hemisphere, including its equator. The symmetric assertion
holds for `CD`. These identities retain the literal open-buffer conventions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff InnerProductSpace Manifold

namespace ExtendibilityPaper.Geometry
namespace RoundBall
variable {d : ℕ} [NeZero d]

/-- The strict half-sphere is dense in its closed hemisphere, also when the
horizontal plane has dimension zero. -/
theorem closedHemisphere_subset_closure_strict (n : Ambient d) (hn : ‖n‖=1) :
    {x : Boundary d | 0≤⟪n,x.val⟫_ℝ} ⊆ closure {x : Boundary d | 0<⟪n,x.val⟫_ℝ} := by
  intro x hx
  have hxunit : ‖x.val‖=1 := mem_sphere_zero_iff_norm.mp x.property
  let v := hemisphereStereo n hn x.val
  have hv : v∈closure (ball (0 : normalHyperplane n) 1) := by
    rw [closure_ball _ (by norm_num : (1:ℝ)≠0)]
    exact mem_closedBall_zero_iff.mpr (norm_hemisphereStereo_le_one n hn hxunit hx)
  have he : inverseStereoSphere n hn v=x :=
    Subtype.ext (inverseStereo_hemisphereStereo n hn hxunit hx)
  rw [←he]
  apply closure_mono (s := inverseStereoSphere n hn '' ball 0 1) _
    (mem_closure_image (contMDiff_inverseStereoSphere n hn).continuous.continuousAt hv)
  rintro z ⟨u,hu,rfl⟩
  change 0<⟪n,inverseStereo n u⟫_ℝ
  rw [inverseStereo_inner n hn]
  apply div_pos _ (by positivity)
  have hu' := mem_ball_zero_iff.mp hu
  nlinarith [norm_nonneg u]

theorem lowerHemisphere_subset_closure_strict (i : Fin d) :
    lowerHemisphere i ⊆ closure {x : Boundary d | x.val i<0} := by
  simpa [lowerHemisphere,EuclideanSpace.inner_single_left] using
    closedHemisphere_subset_closure_strict (-EuclideanSpace.single i 1) (by simp)

theorem upperHemisphere_subset_closure_strict (i : Fin d) :
    upperHemisphere i ⊆ closure {x : Boundary d | 0<x.val i} := by
  simpa [upperHemisphere,EuclideanSpace.inner_single_left] using
    closedHemisphere_subset_closure_strict (EuclideanSpace.single i 1) (by simp)

end RoundBall

namespace SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0<R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
include hR hTube

/-- A source point outside a compact boundary patch is approached, along
its own outward ray, by points in the literal complement of that patch tube. -/
theorem outerBoundaryMap_mem_closure_complement_of_not_mem_patch
    (A : Set (Boundary d)) (hA : IsCompact (F.boundaryMap '' A))
    {a : ℝ} (ha : 0<a) (haR : a<R) (x : Boundary d) (hx : x∉A) :
    F.outerBoundaryMap normal hR hTube a x ∈
      closure (thickening a F.image\thickening a (F.boundaryMap '' A)) := by
  let γ := F.normalRay (F.outwardNormal normal hR hTube) x
  have hγ : Continuous γ := F.continuous_normalRay _ x
  let V := γ ⁻¹' (cthickening a (F.boundaryMap '' A))ᶜ
  have hV : IsOpen V := isClosed_cthickening.isOpen_compl.preimage hγ
  have haV : a∈V := by
    exact fun h => hx ((F.outerBoundaryMap_mem_cthickening_patch_iff
      normal hR hTube A hA ha.le haR x).mp h)
  have hacl : a∈closure (Ioo 0 a) := by
    rw [closure_Ioo (ne_of_lt ha)]
    exact ⟨ha.le,le_rfl⟩
  have hcl := mem_closure_image hγ.continuousAt (hV.inter_closure ⟨haV,hacl⟩)
  change γ a ∈ _
  apply closure_mono _ hcl
  rintro z ⟨t,⟨htV,ht⟩,rfl⟩
  refine ⟨?_,fun h => htV (thickening_subset_cthickening a _ h)⟩
  apply mem_thickening_iff.mpr
  refine ⟨F.boundaryMap x,F.boundary_subset_image ⟨x,rfl⟩,?_⟩
  change dist (WorkingCollar.normalTube F.toImmersedRegion
    (F.outwardNormal normal hR hTube) (x,t)) (F.boundaryMap x)<a
  exact (F.toImmersedRegion.normalTube_dist (F.outwardNormal normal hR hTube) x t).trans_lt
    ((abs_of_pos ht.1).trans_lt ht.2)

omit hR in
/-- The strict and closed outer neighborhoods have the same actual frontier. -/
theorem frontier_thickening_image_eq_frontier_cthickening
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    frontier (thickening a F.image)=frontier (cthickening a F.image) := by
  simp only [frontier,isOpen_thickening.interior_eq,closure_thickening ha,
    isClosed_cthickening.closure_eq,F.interior_cthickening_image normal hTube ha haR]

/-- Every lower source point, including the equator, contributes its actual
outward endpoint to the closure of `BC`. -/
theorem outerBoundaryMap_lower_mem_closure_output (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) {x : Boundary d}
    (hx : x∈lowerHemisphere i) :
    F.outerBoundaryMap normal hR hTube a x∈closure (F.configuration i a).output := by
  have hclosed : IsClosed ((F.outerBoundaryMap normal hR hTube a) ⁻¹'
      closure (F.configuration i a).output) :=
    isClosed_closure.preimage (F.outerBoundaryMap normal hR hTube a).contMDiff.continuous
  apply closure_minimal (s := {x : Boundary d | x.val i<0}) _ hclosed
    (lowerHemisphere_subset_closure_strict i hx)
  intro y hy
  rw [mem_preimage,F.configuration_output_eq_thickening_sdiff i ha]
  exact F.outerBoundaryMap_mem_closure_complement_of_not_mem_patch normal hR hTube
    (upperHemisphere i) (F.isCompact_upperPatch i) ha haR y (by
      change ¬0≤y.val i
      exact not_le_of_gt hy)

/-- The symmetric closed endpoint statement for `CD`. -/
theorem outerBoundaryMap_upper_mem_closure_CD (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) {x : Boundary d}
    (hx : x∈upperHemisphere i) :
    F.outerBoundaryMap normal hR hTube a x∈
      closure ((F.configuration i a).C∪(F.configuration i a).D) := by
  have hclosed : IsClosed ((F.outerBoundaryMap normal hR hTube a) ⁻¹'
      closure ((F.configuration i a).C∪(F.configuration i a).D)) :=
    isClosed_closure.preimage (F.outerBoundaryMap normal hR hTube a).contMDiff.continuous
  apply closure_minimal (s := {x : Boundary d | 0<x.val i}) _ hclosed
    (upperHemisphere_subset_closure_strict i hx)
  intro y hy
  rw [mem_preimage,F.configuration_CD_eq_thickening_sdiff i ha]
  exact F.outerBoundaryMap_mem_closure_complement_of_not_mem_patch normal hR hTube
    (lowerHemisphere i) (F.isCompact_lowerPatch i) ha haR y (by
      change ¬y.val i≤0
      exact not_le_of_gt hy)

/-- The exact attachment face of the closed `BC` cap is the outward parallel
lower hemisphere. No extra outer endpoints are introduced. -/
theorem closure_output_inter_outerFrontier (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    closure (F.configuration i a).output ∩ frontier (thickening a F.image)=
      F.outerBoundaryMap normal hR hTube a '' lowerHemisphere i := by
  have hcl : closure (F.configuration i a).output⊆
      F.image∪cthickening a (F.lowerPatch i) := by
    apply closure_minimal _ (F.isClosed_image.union isClosed_cthickening)
    rintro z (hz | hz)
    · exact Or.inr (thickening_subset_cthickening a _ hz.1)
    · exact Or.inl (interior_subset hz.1)
  rw [F.frontier_thickening_image_eq_frontier_cthickening normal hTube ha haR]
  apply Subset.antisymm
  · intro z hz
    rw [← F.cthickening_lowerPatch_inter_outerFrontier normal hR hTube i ha.le haR]
    refine ⟨?_,hz.2⟩
    rcases hcl hz.1 with hK | hL
    · have hn := hz.2.2
      rw [F.interior_cthickening_image normal hTube ha haR] at hn
      exact False.elim (hn (self_subset_thickening ha _ hK))
    · exact hL
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨F.outerBoundaryMap_lower_mem_closure_output normal hR hTube i ha haR hx,
      (F.outerBoundaryMap_mem_patch_attachment normal hR hTube
        (lowerHemisphere i) (F.isCompact_lowerPatch i) ha.le haR hx).2⟩

/-- The exact attachment face of the closed `CD` cap is the outward parallel
upper hemisphere, with the same endpoint convention. -/
theorem closure_CD_inter_outerFrontier (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    closure ((F.configuration i a).C∪(F.configuration i a).D) ∩
      frontier (thickening a F.image)=
        F.outerBoundaryMap normal hR hTube a '' upperHemisphere i := by
  have hcl : closure ((F.configuration i a).C∪(F.configuration i a).D)⊆
      F.image∪cthickening a (F.upperPatch i) := by
    apply closure_minimal _ (F.isClosed_image.union isClosed_cthickening)
    rintro z (hz | hz)
    · exact Or.inl (interior_subset hz.1)
    · exact Or.inr (thickening_subset_cthickening a _ hz.1)
  rw [F.frontier_thickening_image_eq_frontier_cthickening normal hTube ha haR]
  apply Subset.antisymm
  · intro z hz
    rw [← F.cthickening_upperPatch_inter_outerFrontier normal hR hTube i ha.le haR]
    refine ⟨?_,hz.2⟩
    rcases hcl hz.1 with hK | hU
    · have hn := hz.2.2
      rw [F.interior_cthickening_image normal hTube ha haR] at hn
      exact False.elim (hn (self_subset_thickening ha _ hK))
    · exact hU
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨F.outerBoundaryMap_upper_mem_closure_CD normal hR hTube i ha haR hx,
      (F.outerBoundaryMap_mem_patch_attachment normal hR hTube
        (upperHemisphere i) (F.isCompact_upperPatch i) ha.le haR hx).2⟩

/-- The literal half-open `BC` cap is its compact closure with precisely
its outward lower-hemisphere attachment face removed. -/
theorem configuration_output_eq_closure_sdiff_lowerFace (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    (F.configuration i a).output=closure (F.configuration i a).output\
      (F.outerBoundaryMap normal hR hTube a '' lowerHemisphere i) := by
  rw [← F.closure_output_inter_outerFrontier normal hR hTube i ha haR]
  have he := F.configuration_output_eq_closure_sdiff_frontier i ha
  refine he.trans ?_
  ext x
  simp only [mem_sdiff,mem_inter_iff]
  tauto

/-- Symmetric half-open description of the literal `CD` cap. -/
theorem configuration_CD_eq_closure_sdiff_upperFace (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    (F.configuration i a).C∪(F.configuration i a).D=
      closure ((F.configuration i a).C∪(F.configuration i a).D)\
        (F.outerBoundaryMap normal hR hTube a '' upperHemisphere i) := by
  rw [← F.closure_CD_inter_outerFrontier normal hR hTube i ha haR]
  have he := F.configuration_CD_eq_closure_sdiff_frontier i ha
  refine he.trans ?_
  ext x
  simp only [mem_sdiff,mem_inter_iff]
  tauto

/-- The actual lower attachment face carries exactly its source-hemisphere
topology, with the outward parallel map as forward map. -/
def lowerAttachmentFaceHomeomorph (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    lowerHemisphere i ≃ₜ ↥(closure (F.configuration i a).output ∩
      frontier (thickening a F.image)) :=
  (F.patchAttachmentHomeomorph normal hR hTube (lowerHemisphere i)
    (F.isCompact_lowerPatch i) ha.le haR).trans (Homeomorph.setCongr (by
      rw [F.cthickening_patch_inter_outerFrontier normal hR hTube _
        (F.isCompact_lowerPatch i) ha.le haR,
        F.closure_output_inter_outerFrontier normal hR hTube i ha haR]))

/-- The symmetric identification of the upper attachment face. -/
def upperAttachmentFaceHomeomorph (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    upperHemisphere i ≃ₜ ↥(closure ((F.configuration i a).C∪(F.configuration i a).D) ∩
      frontier (thickening a F.image)) :=
  (F.patchAttachmentHomeomorph normal hR hTube (upperHemisphere i)
    (F.isCompact_upperPatch i) ha.le haR).trans (Homeomorph.setCongr (by
      rw [F.cthickening_patch_inter_outerFrontier normal hR hTube _
        (F.isCompact_upperPatch i) ha.le haR,
        F.closure_CD_inter_outerFrontier normal hR hTube i ha haR]))

@[simp] theorem lowerAttachmentFaceHomeomorph_apply (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) (x : lowerHemisphere i) :
    (F.lowerAttachmentFaceHomeomorph normal hR hTube i ha haR x).val=
      F.outerBoundaryMap normal hR hTube a x.val := rfl

@[simp] theorem upperAttachmentFaceHomeomorph_apply (i : Fin d)
    {a : ℝ} (ha : 0<a) (haR : a<R) (x : upperHemisphere i) :
    (F.upperAttachmentFaceHomeomorph normal hR hTube i ha haR x).val=
      F.outerBoundaryMap normal hR hTube a x.val := rfl

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundBall.closedHemisphere_subset_closure_strict,
      ``ExtendibilityPaper.Geometry.RoundBall.lowerHemisphere_subset_closure_strict,
      ``ExtendibilityPaper.Geometry.RoundBall.upperHemisphere_subset_closure_strict,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_mem_closure_complement_of_not_mem_patch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.frontier_thickening_image_eq_frontier_cthickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_lower_mem_closure_output,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBoundaryMap_upper_mem_closure_CD,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closure_output_inter_outerFrontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.closure_CD_inter_outerFrontier,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_output_eq_closure_sdiff_lowerFace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_CD_eq_closure_sdiff_upperFace,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerAttachmentFaceHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperAttachmentFaceHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerAttachmentFaceHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperAttachmentFaceHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
