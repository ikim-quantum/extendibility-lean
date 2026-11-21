import ExtendibilityPaper.Geometry.DoubledSourceAmbientHomeomorph
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostMotion
import ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlasSmoothLift

/-!
# Actual ambient transport of compatible-host occurrences

An ambient homeomorphism fixed on the proved hole-containing neighborhood
transports each native piece and the shared region exactly. Its source map
preserves copy labels and the physical coordinate is the given ambient map.
A smooth ambient transport lifts to the actual physical atlases in both
directions. No normal collar or radius-transfer conclusion is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

namespace ImmersedHalfSpaceAtlas.AtlasData
variable {d : ℕ} [NeZero d] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {PX : X→Ambient d} {PY : Y→Ambient d}
  (A : AtlasData PX) (B : AtlasData PY) (e : X≃ₜY) (j : Ambient d≃ₘ[ℝ]Ambient d)
  (hphysical : ∀x, PY (e x)=j (PX x))

include j hphysical in
/-- An actual physical homeomorphism whose ambient formula is a
Diffeomorphism is smooth for the two constructed source atlases. -/
theorem contMDiff_homeomorph_of_physical :
    letI := A.chartedSpace; letI := B.chartedSpace;
    ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ e := by
  let := A.chartedSpace
  let := B.chartedSpace
  apply B.contMDiff_of_physical e.continuous
  have he : PY ∘ e=j ∘ PX := funext hphysical
  rw [he]
  exact j.contMDiff.comp (A.contMDiff_physical A.continuous_physical)

include j hphysical in
/-- The inverse smoothness follows from the same physical identity; it is
not a further premise on the source transport. -/
theorem contMDiff_homeomorph_symm_of_physical :
    letI := A.chartedSpace; letI := B.chartedSpace;
    ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ e.symm := by
  let := A.chartedSpace
  let := B.chartedSpace
  apply A.contMDiff_of_physical e.symm.continuous
  have he : PX ∘ e.symm=j.symm ∘ PY := by
    funext y
    apply j.injective
    change j (PX (e.symm y))=j (j.symm (PY y))
    rw [j.apply_symm_apply]
    simpa only [e.apply_symm_apply] using (hphysical (e.symm y)).symm
  rw [he]
  exact j.symm.contMDiff.comp (B.contMDiff_physical B.continuous_physical)

/-- The same literal source equivalence, now with both smooth directions. -/
def physicalDiffeomorph :
    letI := A.chartedSpace; letI := B.chartedSpace;
    Diffeomorph (𝓡∂ d) (𝓡∂ d) X Y ∞ := by
  let := A.chartedSpace
  let := B.chartedSpace
  exact {e.toEquiv with
    contMDiff_toFun := A.contMDiff_homeomorph_of_physical B e j hphysical
    contMDiff_invFun := A.contMDiff_homeomorph_symm_of_physical B e j hphysical}

@[simp] theorem physicalDiffeomorph_apply (x:X) :
    letI := A.chartedSpace; letI := B.chartedSpace;
    A.physicalDiffeomorph B e j hphysical x=e x := rfl
end ImmersedHalfSpaceAtlas.AtlasData

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {a : ℝ} (ha : 0<a) (e : Ambient d≃ₜAmbient d)
  (hfix : EqOn e id (thickening (2*a) F.image))

include hfix in
private theorem image_eq_of_fixed {S : Set (Ambient d)} (hS : S⊆thickening (2*a) F.image) :
    e '' S=S := by
  calc
    e '' S=id '' S := image_congr (fun x hx => hfix (hS hx))
    _ = S := image_id _

include ha hfix in
/-- The actual disk is fixed, not just its boundary image. -/
theorem ambientTransport_image_disk : e '' F.image=F.image :=
  image_eq_of_fixed F e hfix (self_subset_thickening (by positivity) _)

include hfix in
theorem ambientTransport_image_upperHole :
    e '' F.regularCompatibleUpperHole i (a/4) (by positivity)=
      F.regularCompatibleUpperHole i (a/4) (by positivity) := by
  apply image_eq_of_fixed F e hfix
  exact (F.regularCompatibleQuarterUpperHole_subset_three_eighths i ha).trans
    ((thickening_subset_of_subset _ (F.upperPatch_subset_image i)).trans
      (thickening_mono (by linarith : 3*a/8≤2*a) F.image))

include hfix in
theorem ambientTransport_image_lowerHole :
    e '' F.regularCompatibleLowerHole i (a/4) (by positivity)=
      F.regularCompatibleLowerHole i (a/4) (by positivity) := by
  apply image_eq_of_fixed F e hfix
  exact (F.regularCompatibleQuarterLowerHole_subset_three_eighths i ha).trans
    ((thickening_subset_of_subset _ (F.lowerPatch_subset_image i)).trans
      (thickening_mono (by linarith : 3*a/8≤2*a) F.image))

include hfix in
theorem ambientTransport_image_leftPiece (X : Set (Ambient d)) :
    e '' F.regularCompatibleLeftPiece i X a ha=F.regularCompatibleLeftPiece i (e '' X) a ha := by
  change e '' (X\interior _)=(e '' X)\interior _
  rw [image_sdiff e.injective,e.image_interior,F.ambientTransport_image_upperHole i ha e hfix]

include hfix in
theorem ambientTransport_image_rightPiece (X : Set (Ambient d)) :
    e '' F.regularCompatibleRightPiece i X a ha=F.regularCompatibleRightPiece i (e '' X) a ha := by
  change e '' (X\interior _)=(e '' X)\interior _
  rw [image_sdiff e.injective,e.image_interior,F.ambientTransport_image_lowerHole i ha e hfix]

include hfix in
theorem ambientTransport_image_shared (X : Set (Ambient d)) :
    e '' F.regularCompatibleSharedRegion i X a ha=F.regularCompatibleSharedRegion i (e '' X) a ha := by
  change e '' ((F.regularCompatibleLeftPiece i X a ha∩F.regularCompatibleRightPiece i X a ha)\
    interior F.image)=_
  rw [image_sdiff e.injective,image_inter e.injective,e.image_interior,
    F.ambientTransport_image_disk ha e hfix,F.ambientTransport_image_leftPiece i ha e hfix,
    F.ambientTransport_image_rightPiece i ha e hfix]
  rfl

/-- Actual source transport to the enlarged enclosure, with both native
occurrences retained and their new shared-distance labels computed. -/
def regularCompatibleHostAmbientHomeomorph (X : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty) :
    F.RegularCompatibleHost i X a ha ≃ₜ F.RegularCompatibleHost i (e '' X) a ha :=
  (DoubledCompactSource.ambientHomeomorph e (F.isClosed_compatibleHostSharedRegion hX.isClosed)
    hne (hX.diff isOpen_interior) (hX.diff isOpen_interior)).trans
    (Homeomorph.setCongr (by
      change DoubledCompactSource.carrier
        (e '' F.regularCompatibleLeftPiece i X a ha)
        (e '' F.regularCompatibleRightPiece i X a ha)
        (e '' F.regularCompatibleSharedRegion i X a ha)=
          DoubledCompactSource.carrier
            (F.regularCompatibleLeftPiece i (e '' X) a ha)
            (F.regularCompatibleRightPiece i (e '' X) a ha)
            (F.regularCompatibleSharedRegion i (e '' X) a ha)
      rw [F.ambientTransport_image_leftPiece i ha e hfix,
        F.ambientTransport_image_rightPiece i ha e hfix,F.ambientTransport_image_shared i ha e hfix]))

@[simp] theorem regularCompatibleHostAmbientHomeomorph_physical (X : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty)
    (z : F.RegularCompatibleHost i X a ha) :
    F.regularCompatibleHostPhysical i (e '' X) a ha
      (F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne z)=
        e (F.regularCompatibleHostPhysical i X a ha z) :=
  DoubledCompactSource.ambientHomeomorph_physical e
    (F.isClosed_compatibleHostSharedRegion hX.isClosed) hne
    (hX.diff isOpen_interior) (hX.diff isOpen_interior) z

@[simp] theorem regularCompatibleHostAmbientHomeomorph_symm_physical
    (X : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty)
    (z : F.RegularCompatibleHost i (e '' X) a ha) :
    F.regularCompatibleHostPhysical i X a ha
      ((F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne).symm z)=
        e.symm (F.regularCompatibleHostPhysical i (e '' X) a ha z) := by
  have hh := F.regularCompatibleHostAmbientHomeomorph_physical i ha e hfix X hX hne
    ((F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne).symm z)
  rw [Homeomorph.apply_symm_apply] at hh
  apply e.injective
  rw [e.apply_symm_apply]
  exact hh.symm

/-- Exact left-occurrence formula, including its new distance label. -/
theorem regularCompatibleHostAmbientHomeomorph_left_val (X : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty)
    (x : F.regularCompatibleLeftPiece i X a ha) :
    (F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne
      (DoubledCompactSource.left _ _ _ x)).val=
        DoubledCompactSource.upper (F.regularCompatibleSharedRegion i (e '' X) a ha) (e x.val) := by
  change (DoubledCompactSource.ambientHomeomorph e
    (F.isClosed_compatibleHostSharedRegion hX.isClosed) hne
    (hX.diff isOpen_interior) (hX.diff isOpen_interior) (DoubledCompactSource.left _ _ _ x)).val=_
  rw [DoubledCompactSource.ambientHomeomorph_left]
  change DoubledCompactSource.upper (e '' F.regularCompatibleSharedRegion i X a ha) (e x.val)=_
  rw [F.ambientTransport_image_shared i ha e hfix]

/-- The right occurrence is retained even where its physical coordinate
also occurs in the left native piece. -/
theorem regularCompatibleHostAmbientHomeomorph_right_val (X : Set (Ambient d)) (hX : IsCompact X)
    (hne : (F.regularCompatibleSharedRegion i X a ha).Nonempty)
    (x : F.regularCompatibleRightPiece i X a ha) :
    (F.regularCompatibleHostAmbientHomeomorph i ha e hfix X hX hne
      (DoubledCompactSource.right _ _ _ x)).val=
        DoubledCompactSource.lower (F.regularCompatibleSharedRegion i (e '' X) a ha) (e x.val) := by
  change (DoubledCompactSource.ambientHomeomorph e
    (F.isClosed_compatibleHostSharedRegion hX.isClosed) hne
    (hX.diff isOpen_interior) (hX.diff isOpen_interior) (DoubledCompactSource.right _ _ _ x)).val=_
  rw [DoubledCompactSource.ambientHomeomorph_right]
  change DoubledCompactSource.lower (e '' F.regularCompatibleSharedRegion i X a ha) (e x.val)=_
  rw [F.ambientTransport_image_shared i ha e hfix]

include ha hfix in
/-- Every actual disk-supported ambient motion commutes with this exterior
transport. This applies to the single previously chosen flap pair. -/
theorem ambientTransport_commutes_of_fixed_outside_disk
    (p : Ambient d≃ₘ[ℝ]Ambient d) (hp : ∀x, x∉F.image → p x=x) (x : Ambient d) :
    e (p x)=p (e x) := by
  have heK : ∀y∈F.image, e y=y := fun y hy =>
    hfix (self_subset_thickening (by positivity : 0<2*a) F.image hy)
  by_cases hx : x∈F.image
  · have hpx : p x∈F.image := by
      by_contra hh
      have hpp := hp (p x) hh
      have heq : p x=x := p.injective hpp
      exact hh (heq.symm ▸ hx)
    rw [heK _ hpx,heK _ hx]
  · have hex : e x∉F.image := by
      intro hh
      have heq : e x=x := e.injective (heK _ hh)
      exact hx (heq ▸ hh)
    rw [hp x hx,hp (e x) hex]

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.contMDiff_homeomorph_of_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.contMDiff_homeomorph_symm_of_physical,
      ``ExtendibilityPaper.Geometry.ImmersedHalfSpaceAtlas.AtlasData.physicalDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientTransport_image_disk,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientTransport_image_upperHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientTransport_image_lowerHole,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientTransport_image_leftPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientTransport_image_rightPiece,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientTransport_image_shared,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientHomeomorph_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientHomeomorph_symm_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientHomeomorph_left_val,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostAmbientHomeomorph_right_val,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.ambientTransport_commutes_of_fixed_outside_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
