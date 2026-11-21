import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHoles
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleHostEmbeddings
import ExtendibilityPaper.Geometry.DoubledSourcePhysicalWindow
import ExtendibilityPaper.Geometry.SmoothSublevelFrontier

/-!
# The actual common exterior in the compatible doubled source

Interior commutes with the intersection of the two closed holes. Their
intersection has the already proved regular common defining function, so
the union of the literal hole exteriors is exactly its closed superlevel.
This needs no separate regularity assumption for either individual hole.
Outside the original disk the actual source is homeomorphic to this common
exterior; the two core copies elsewhere are retained.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a : ℝ} (ha : 0<a) (htame : F.IsTameBoundary R)
  (hΓ : HasReach (F.equator i) R) (haR : a≤R/2)

include htame hΓ haR in
theorem interior_compatible_holes_inter :
    interior (F.compatibleUpperHole i a ha ∩ F.compatibleLowerHole i a ha) =
      {z | F.smoothedPatchMaximum i (a/4096) (by positivity) z<a/4} := by
  rw [F.compatible_holes_inter]
  apply SmoothLevel.interior_closedSublevel (F.contDiff_smoothedPatchMaximum i _ _).continuous
  intro z hz he
  have hb := (F.compatible_common_level_regular i a ha htame hΓ haR hz).1
  rw [he,norm_zero] at hb
  norm_num at hb

include htame hΓ haR in
/-- The equality uses complements of the literal hole interiors, including
all boundary points; no replacement of a boundary convention is made. -/
theorem compatibleHostPieces_union (X : Set (Ambient d)) :
    compatibleHostPiece X (F.compatibleUpperHole i a ha) ∪
      compatibleHostPiece X (F.compatibleLowerHole i a ha) =
      X ∩ {z | a/4≤F.smoothedPatchMaximum i (a/4096) (by positivity) z} := by
  have hi := F.interior_compatible_holes_inter i ha htame hΓ haR
  rw [interior_inter] at hi
  ext z
  have hz := Set.ext_iff.mp hi z
  simp only [mem_inter_iff,mem_ofPred_eq] at hz
  simp only [compatibleHostPiece,mem_union,mem_sdiff,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro (⟨hx,hn⟩ | ⟨hx,hn⟩)
    · exact ⟨hx,le_of_not_gt (fun hh => hn (hz.mpr hh).1)⟩
    · exact ⟨hx,le_of_not_gt (fun hh => hn (hz.mpr hh).2)⟩
  · rintro ⟨hx,hh⟩
    by_cases hu : z ∈ interior (F.compatibleUpperHole i a ha)
    · exact Or.inr ⟨hx,fun hl => (not_lt_of_ge hh) (hz.mp ⟨hu,hl⟩)⟩
    · exact Or.inl ⟨hx,hu⟩

include htame hΓ haR in
theorem frontier_compatible_common_exterior :
    frontier {z | a/4≤F.smoothedPatchMaximum i (a/4096) (by positivity) z} =
      {z | F.smoothedPatchMaximum i (a/4096) (by positivity) z=a/4} := by
  apply SmoothLevel.frontier_closedSuperlevel (F.contDiff_smoothedPatchMaximum i _ _).continuous
  intro z hz he
  have hb := (F.compatible_common_level_regular i a ha htame hΓ haR hz).1
  rw [he,norm_zero] at hb
  norm_num at hb

/-- This restricts the ORIGINAL labeled source, using the original shared
region and source heights. It identifies no interior core occurrences. -/
def compatibleExteriorWindowHomeomorph (X : Set (Ambient d)) (hX : IsClosed X) :
    DoubledCompactSource.PhysicalWindow
      (compatibleHostPiece X (F.compatibleUpperHole i a ha))
      (compatibleHostPiece X (F.compatibleLowerHole i a ha))
      (F.compatibleHostSharedRegion X (F.compatibleUpperHole i a ha) (F.compatibleLowerHole i a ha))
      F.imageᶜ ≃ₜ
        ↥((X ∩ {z | a/4≤F.smoothedPatchMaximum i (a/4096) (by positivity) z}) ∩ F.imageᶜ) :=
  (DoubledCompactSource.physicalWindowHomeomorph
    (A := compatibleHostPiece X (F.compatibleUpperHole i a ha))
    (B := compatibleHostPiece X (F.compatibleLowerHole i a ha))
    (G := F.compatibleHostSharedRegion X (F.compatibleUpperHole i a ha) (F.compatibleLowerHole i a ha))
    (W := F.imageᶜ)
    (hX.sdiff isOpen_interior) (hX.sdiff isOpen_interior)
    (fun _ h => ⟨h.1,fun hi => h.2 (interior_subset hi)⟩)).trans
    (Homeomorph.setCongr (congrArg (fun S => S ∩ F.imageᶜ)
      (F.compatibleHostPieces_union i ha htame hΓ haR X)))

@[simp] theorem compatibleExteriorWindowHomeomorph_apply
    (X : Set (Ambient d)) (hX : IsClosed X)
    (z : DoubledCompactSource.PhysicalWindow
      (compatibleHostPiece X (F.compatibleUpperHole i a ha))
      (compatibleHostPiece X (F.compatibleLowerHole i a ha))
      (F.compatibleHostSharedRegion X (F.compatibleUpperHole i a ha) (F.compatibleLowerHole i a ha))
      F.imageᶜ) :
    (F.compatibleExteriorWindowHomeomorph i ha htame hΓ haR X hX z).val =
      F.compatibleHostPhysical X (F.compatibleUpperHole i a ha) (F.compatibleLowerHole i a ha) z.val := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.interior_compatible_holes_inter,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleHostPieces_union,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.frontier_compatible_common_exterior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleExteriorWindowHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.compatibleExteriorWindowHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
