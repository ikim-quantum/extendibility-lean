import ExtendibilityPaper.Geometry.SmoothDiskOuterNeighborhood
import ExtendibilityPaper.Geometry.SmoothDiskReach
import ExtendibilityPaper.Geometry.SmoothDiskWitnessDomains

/-!
# The actual open support is an open ball

The ambient normal motion carries the original physical interior onto the
literal open metric neighborhood. Restricting it gives an open-ball
homeomorphism for the BCDE support, preserving the manuscript's strict
neighborhood convention.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The actual open parameter ball maps homeomorphically to the physical interior. -/
def interiorHomeomorph : ball (0 : Ambient d) 1 ≃ₜ interior F.image := by
  let inc : ball (0 : Ambient d) 1 → RoundBall.Source d :=
    Set.inclusion ball_subset_closedBall
  have hi : IsEmbedding inc := IsEmbedding.inclusion ball_subset_closedBall
  let e := (F.isClosedEmbedding_map.isEmbedding.comp hi).toHomeomorph
  refine e.trans (Homeomorph.setCongr ?_)
  rw [← F.ambientMap_image_ball]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,F.ambientMap_coe (inc x)⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,(F.ambientMap_coe (inc ⟨x,hx⟩)).symm⟩

@[simp] theorem interiorHomeomorph_apply (x : ball (0 : Ambient d) 1) :
    (F.interiorHomeomorph x).val = F.ambientMap x.val :=
  (F.ambientMap_of_mem (ball_subset_closedBall x.property)).symm

variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hTube in
/-- No curvature bound is needed for the interior of the full closed buffer. -/
theorem interior_cthickening_image {a : ℝ} (ha : 0 < a) (haR : a < R) :
    interior (cthickening a F.image) = thickening a F.image := by
  have hb : HasReach (frontier F.image) R := by
    rw [← F.boundaryMap_range_eq_frontier]
    exact F.toImmersedRegion.boundary_hasReach_of_normalTube_injOn normal hTube
  exact NearestPoint.interior_cthickening_eq_thickening F.isCompact_image
    (F.interior_image_nonempty.mono interior_subset) R
    (hb.of_frontier F.isCompact_image) ha haR

/-- The same concrete ambient motion sends precisely the interior to the strict tube. -/
theorem outerNeighborhoodMotion_image_interior {a : ℝ} (ha : 0 < a) (haR : a < R) :
    F.outerNeighborhoodMotion normal hR hTube ha.le haR '' interior F.image =
      thickening a F.image := by
  rw [(F.outerNeighborhoodMotion normal hR hTube ha.le haR).image_interior,
    F.outerNeighborhoodMotion_image normal hR hTube ha.le haR]
  exact F.interior_cthickening_image normal hTube ha haR

/-- Every positive open metric buffer below the actual tube radius is an open ball. -/
def openNeighborhoodBallHomeomorph {a : ℝ} (ha : 0 < a) (haR : a < R) :
    ball (0 : Ambient d) 1 ≃ₜ thickening a F.image :=
  F.interiorHomeomorph.trans
    (((F.outerNeighborhoodMotion normal hR hTube ha.le haR).image (interior F.image)).trans
      (Homeomorph.setCongr (F.outerNeighborhoodMotion_image_interior normal hR hTube ha haR)))

@[simp] theorem openNeighborhoodBallHomeomorph_apply
    {a : ℝ} (ha : 0 < a) (haR : a < R) (x : ball (0 : Ambient d) 1) :
    (F.openNeighborhoodBallHomeomorph normal hR hTube ha haR x).val =
      F.outerNeighborhoodMotion normal hR hTube ha.le haR (F.ambientMap x.val) := by
  change F.outerNeighborhoodMotion normal hR hTube ha.le haR
    (F.interiorHomeomorph x).val = _
  rw [F.interiorHomeomorph_apply]

/-- Exact open-ball frontend for the literal BCDE support. -/
def configurationSupportBallHomeomorph (i : Fin d) {a : ℝ} (ha : 0 < a) (haR : a < R) :
    ball (0 : Ambient d) 1 ≃ₜ (F.configuration i a).support :=
  (F.openNeighborhoodBallHomeomorph normal hR hTube ha haR).trans
    (Homeomorph.setCongr (F.configuration_support_eq_thickening i ha).symm)

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interiorHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_cthickening_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerNeighborhoodMotion_image_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.openNeighborhoodBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.openNeighborhoodBallHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configurationSupportBallHomeomorph] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
