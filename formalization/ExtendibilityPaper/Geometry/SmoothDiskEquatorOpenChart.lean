import ExtendibilityPaper.Geometry.SmoothDiskEquatorCoordinates
import ExtendibilityPaper.Geometry.EquatorRadialCoordinates
import ExtendibilityPaper.Geometry.SmoothLocalHomeomorphInverse
import ExtendibilityPaper.Geometry.SmoothDiskEquatorCoordinateLipschitz

/-!
# An actual open ambient chart on the full equator tube

Radial encoding turns the source sphere and its two normal coordinates into
an open ambient domain. The chart has the literal full metric equator tube as
its target, and its total forward formula is the actual normal-plane map.
-/

noncomputable section
open Set Metric Topology Filter
open scoped ContDiff Manifold NNReal
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

/-- The actual total forward formula, smooth on the radial coordinate domain. -/
def equatorOpenMap (R : ℝ) (p : normalHyperplane n × ℝ) : Ambient d :=
  F.equatorNormalMap normal n hn (EquatorRadialCoordinates.decode R p)

variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
  (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
  (hreach : HasReach (F.stereographicRim n hn) R)

/-- The proved homeomorphism after the explicit radial encoding. -/
def equatorOpenHomeomorph :
    EquatorRadialCoordinates.source (normalHyperplane n) R ≃ₜ
      thickening R (F.stereographicRim n hn) :=
  (EquatorRadialCoordinates.homeomorph hR).trans
    (F.equatorTubeHomeomorph normal n hn hc hR hTube hreach)

@[simp] theorem equatorOpenHomeomorph_apply
    (p : EquatorRadialCoordinates.source (normalHyperplane n) R) :
    (F.equatorOpenHomeomorph normal n hn hc hR hTube hreach p).val =
      F.equatorOpenMap normal n hn R p.val := rfl

include hc hR in
theorem contDiffOn_equatorOpenMap : ContDiffOn ℝ ∞ (F.equatorOpenMap normal n hn R)
    (EquatorRadialCoordinates.source (normalHyperplane n) R) := by
  intro p hp
  exact ((F.contDiffAt_equatorNormalMap normal n hn hc hR
      (EquatorRadialCoordinates.decode_mem hp).1).comp p
    (EquatorRadialCoordinates.contDiffAt_decode R hp.1)).contDiffWithinAt

include hc hR hTube hreach in
theorem equatorOpenMap_injOn : InjOn (F.equatorOpenMap normal n hn R)
    (EquatorRadialCoordinates.source (normalHyperplane n) R) := by
  intro p hp q hq he
  have h := (F.equatorOpenHomeomorph normal n hn hc hR hTube hreach).injective
    (show F.equatorOpenHomeomorph normal n hn hc hR hTube hreach ⟨p,hp⟩ =
      F.equatorOpenHomeomorph normal n hn hc hR hTube hreach ⟨q,hq⟩ from Subtype.ext he)
  exact congrArg Subtype.val h

include hc hR hTube hreach in
theorem image_equatorOpenMap_eq_thickening :
    F.equatorOpenMap normal n hn R '' EquatorRadialCoordinates.source (normalHyperplane n) R =
      thickening R (F.stereographicRim n hn) := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (F.equatorOpenHomeomorph normal n hn hc hR hTube hreach ⟨p,hp⟩).property
  · intro hz
    obtain ⟨p,hp⟩ := (F.equatorOpenHomeomorph normal n hn hc hR hTube hreach).surjective ⟨z,hz⟩
    exact ⟨p.val,p.property,congrArg Subtype.val hp⟩

include hc hR hTube hreach in
theorem equatorOpenMap_isOpenMap_restrict :
    IsOpenMap ((EquatorRadialCoordinates.source (normalHyperplane n) R).domRestrict
      (F.equatorOpenMap normal n hn R)) :=
  isOpen_thickening.isOpenEmbedding_subtypeVal.isOpenMap.comp
    (F.equatorOpenHomeomorph normal n hn hc hR hTube hreach).isOpenMap

/-- The actual ambient open partial homeomorphism over the entire strict
normal disk. Its inverse is determined by the proved geometric bijection. -/
def equatorOpenChart : OpenPartialHomeomorph (normalHyperplane n × ℝ) (Ambient d) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((F.equatorOpenMap_injOn normal n hn hc hR hTube hreach).toPartialEquiv
      (F.equatorOpenMap normal n hn R) (EquatorRadialCoordinates.source (normalHyperplane n) R))
    (F.contDiffOn_equatorOpenMap normal n hn hc hR).continuousOn
    (F.equatorOpenMap_isOpenMap_restrict normal n hn hc hR hTube hreach)
    (EquatorRadialCoordinates.isOpen_source R)

@[simp] theorem equatorOpenChart_apply (p : normalHyperplane n × ℝ) :
    F.equatorOpenChart normal n hn hc hR hTube hreach p = F.equatorOpenMap normal n hn R p := rfl

@[simp] theorem equatorOpenChart_source :
    (F.equatorOpenChart normal n hn hc hR hTube hreach).source =
      EquatorRadialCoordinates.source (normalHyperplane n) R := rfl

@[simp] theorem equatorOpenChart_target :
    (F.equatorOpenChart normal n hn hc hR hTube hreach).target =
      thickening R (F.stereographicRim n hn) :=
  F.image_equatorOpenMap_eq_thickening normal n hn hc hR hTube hreach

theorem equatorOpenChart_symm_apply {z : Ambient d}
    (hz : z ∈ thickening R (F.stereographicRim n hn)) :
    (F.equatorOpenChart normal n hn hc hR hTube hreach).symm z =
      EquatorRadialCoordinates.encode R (F.equatorCoordinateReadout normal n hn R ⟨z,hz⟩) := by
  let e := F.equatorOpenHomeomorph normal n hn hc hR hTube hreach
  obtain ⟨p,hp⟩ := e.surjective ⟨z,hz⟩
  have hval : F.equatorOpenMap normal n hn R p.val = z := congrArg Subtype.val hp
  have hleft : (F.equatorOpenChart normal n hn hc hR hTube hreach).symm z = p.val := by
    rw [← hval]
    exact (F.equatorOpenChart normal n hn hc hR hTube hreach).left_inv p.property
  rw [hleft]
  have hread : F.equatorCoordinateReadout normal n hn R ⟨z,hz⟩ =
      EquatorRadialCoordinates.decode R p.val := by
    rw [← hp]
    exact F.equatorCoordinateReadout_tubeMap normal n hn hc hR hTube hreach
      (EquatorRadialCoordinates.homeomorph hR p)
  rw [hread]
  exact (EquatorRadialCoordinates.encode_decode hR p.property).symm

theorem contDiffOn_equatorOpenChart :
    ContDiffOn ℝ ∞ (F.equatorOpenChart normal n hn hc hR hTube hreach)
      (F.equatorOpenChart normal n hn hc hR hTube hreach).source :=
  F.contDiffOn_equatorOpenMap normal n hn hc hR


/-- The actual partial-homeomorphism inverse agrees with the explicit ambient
nearest-coordinate extension throughout its whole target. -/
theorem equatorOpenChart_symm_eq_extension {z : Ambient d}
    (hz : z ∈ thickening R (F.stereographicRim n hn)) :
    (F.equatorOpenChart normal n hn hc hR hTube hreach).symm z =
      F.equatorOpenCoordinateExtension normal n hn hc hTube z := by
  rw [F.equatorOpenChart_symm_apply normal n hn hc hR hTube hreach hz,
    F.equatorOpenCoordinateExtension_eq_readout normal n hn hc hTube hR ⟨z,hz⟩]
  rfl

/-- Actual local inverse bounds are derived from the reach projection and
the explicit smooth readout; there is no inverse-regularity hypothesis. -/
theorem equatorOpenChart_symm_locally_lipschitz {z : Ambient d}
    (hz : z ∈ (F.equatorOpenChart normal n hn hc hR hTube hreach).target) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 z,
      LipschitzOnWith K (F.equatorOpenChart normal n hn hc hR hTube hreach).symm U := by
  rw [F.equatorOpenChart_target] at hz
  obtain ⟨K,U,hU,hUt,hLip⟩ :=
    F.exists_lipschitzOnWith_equatorOpenCoordinateExtension_nhds normal n hn hc hTube hR hreach hz
  refine ⟨K,U,hU,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [F.equatorOpenChart_symm_eq_extension normal n hn hc hR hTube hreach (hUt hx),
    F.equatorOpenChart_symm_eq_extension normal n hn hc hR hTube hreach (hUt hy)]
  exact hLip.dist_le_mul x hx y hy

/-- The full actual equator chart has a C∞ inverse on the entire metric tube.
Equal ambient rank and the proved local inverse bound supply the inverse
function theorem, without a differential-invertibility certificate. -/
theorem contDiffOn_equatorOpenChart_symm :
    ContDiffOn ℝ ∞ (F.equatorOpenChart normal n hn hc hR hTube hreach).symm
      (F.equatorOpenChart normal n hn hc hR hTube hreach).target :=
  Geometry.OpenPartialHomeomorph.contDiffOn_symm_of_locally_lipschitz
    (F.equatorOpenChart normal n hn hc hR hTube hreach)
    (normalFrame n hn).toLinearEquiv.finrank_eq
    (F.contDiffOn_equatorOpenChart normal n hn hc hR hTube hreach)
    (fun _ hz => F.equatorOpenChart_symm_locally_lipschitz normal n hn hc hR hTube hreach hz)

include hR hreach in
/-- The concrete ambient readout is therefore actually smooth on the full
open metric tube, strengthening the preliminary local Lipschitz statement. -/
theorem contDiffOn_equatorOpenCoordinateExtension :
    ContDiffOn ℝ ∞ (F.equatorOpenCoordinateExtension normal n hn hc hTube)
      (thickening R (F.stereographicRim n hn)) := by
  have h := F.contDiffOn_equatorOpenChart_symm normal n hn hc hR hTube hreach
  rw [F.equatorOpenChart_target] at h
  apply h.congr
  intro z hz
  exact (F.equatorOpenChart_symm_eq_extension normal n hn hc hR hTube hreach hz).symm

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding


open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_equatorOpenMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenChart_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenChart_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenChart_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_equatorOpenChart,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenChart_symm_eq_extension,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorOpenChart_symm_locally_lipschitz,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_equatorOpenChart_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_equatorOpenCoordinateExtension] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
