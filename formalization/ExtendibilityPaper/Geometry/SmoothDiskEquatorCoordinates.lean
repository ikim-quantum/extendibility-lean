import ExtendibilityPaper.Geometry.SmoothDiskStereographicEquator
import ExtendibilityPaper.Geometry.SmoothDiskEquatorNearestCone

/-!
# Explicit topological coordinates on the actual equator metric tube

The foot coordinate is the inverse of the compact embedded rim parametrization
applied to the canonical metric nearest point. The two signed coordinates are
ordinary inner products with the actual orthonormal normal/conormal frame.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

/-- The signed normal-disk parameter domain, without an assumed manifold atlas. -/
def equatorTubeDomain (R : ℝ) : Set (normalHyperplane n × ℝ × ℝ) :=
  {p | ‖p.1‖ = 1 ∧ p.2.1^2+p.2.2^2 < R^2}

/-- The actual rim source point read from the canonical nearest metric foot. -/
def equatorFootParameter (R : ℝ) (z : thickening R (F.stereographicRim n hn)) :
    sphere (0 : normalHyperplane n) 1 :=
  (F.stereographicRimHomeomorph n hn).symm (NearestPoint.map (F.isCompact_stereographicRim n hn) R z)

theorem equatorFootParameter_physical (R : ℝ) (z : thickening R (F.stereographicRim n hn)) :
    F.stereographicBoundaryParam n hn (F.equatorFootParameter n hn R z).val =
      (NearestPoint.map (F.isCompact_stereographicRim n hn) R z).val :=
  congrArg Subtype.val ((F.stereographicRimHomeomorph n hn).apply_symm_apply _)

/-- Explicit signed coordinates, all obtained from the actual nearest point. -/
def equatorCoordinateReadout (R : ℝ) (z : thickening R (F.stereographicRim n hn)) :
    normalHyperplane n × ℝ × ℝ :=
  let v := (F.equatorFootParameter n hn R z).val
  let w := z.val-F.stereographicBoundaryParam n hn v
  (v,⟪F.stereographicNormal normal n hn v,w⟫_ℝ,⟪F.patchConormal normal n hn v,w⟫_ℝ)

variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
  (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
  (hreach : HasReach (F.stereographicRim n hn) R)

/-- The actual normal-plane map corestricted to the proved metric tube. -/
def equatorTubeMap (p : equatorTubeDomain n R) : thickening R (F.stereographicRim n hn) :=
  ⟨F.equatorNormalMap normal n hn p.val,
    F.equatorNormalMap_mem_thickening normal n hn hc hR hTube hreach
      p.property.1 p.val.2.1 p.val.2.2 p.property.2⟩

include hreach in
theorem continuous_equatorFootParameter : Continuous (F.equatorFootParameter n hn R) :=
  (F.stereographicRimHomeomorph n hn).symm.continuous.comp
    (NearestPoint.continuous_map_of_existsUnique (F.isCompact_stereographicRim n hn) R hreach)

include hc hR hreach in
theorem continuous_equatorCoordinateReadout :
    Continuous (F.equatorCoordinateReadout normal n hn R) := by
  have hv : Continuous (fun z : thickening R (F.stereographicRim n hn) =>
      (F.equatorFootParameter n hn R z).val) :=
    continuous_subtype_val.comp (F.continuous_equatorFootParameter n hn hreach)
  have hN := (F.contDiff_stereographicNormal normal n hn).continuous.comp hv
  have hν : Continuous (fun z : thickening R (F.stereographicRim n hn) =>
      F.patchConormal normal n hn (F.equatorFootParameter n hn R z).val) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hvne : (F.equatorFootParameter n hn R z).val ≠ 0 := by
      have hh := mem_sphere_zero_iff_norm.mp (F.equatorFootParameter n hn R z).property
      intro he
      simp [he] at hh
    have hvc : ContinuousAt (fun q : thickening R (F.stereographicRim n hn) =>
        (F.equatorFootParameter n hn R q).val) z := hv.continuousAt
    exact ContinuousAt.comp (f := fun q : thickening R (F.stereographicRim n hn) =>
      (F.equatorFootParameter n hn R q).val)
      (F.contDiffAt_patchConormal normal n hn hc hR hvne).continuousAt hvc
  have hw := continuous_subtype_val.sub
    ((F.contDiff_stereographicBoundaryParam n hn).continuous.comp hv)
  exact hv.prodMk ((hN.inner hw).prodMk (hν.inner hw))

include hc hR in
theorem continuous_equatorTubeMap :
    Continuous (F.equatorTubeMap normal n hn hc hR hTube hreach) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro p
  exact (F.contDiffAt_equatorNormalMap normal n hn hc hR p.property.1).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem equatorFootParameter_tubeMap (p : equatorTubeDomain n R) :
    (F.equatorFootParameter n hn R (F.equatorTubeMap normal n hn hc hR hTube hreach p)).val =
      p.val.1 := by
  let z := F.equatorTubeMap normal n hn hc hR hTube hreach p
  have hnearest := (F.equator_normalPlane_nearest normal n hn hc hR hTube hreach
    p.property.1 p.val.2.1 p.val.2.2 p.property.2).2.2.1
  have he : (NearestPoint.map (F.isCompact_stereographicRim n hn) R z).val =
      F.stereographicBoundaryParam n hn p.val.1 := by
    rw [← NearestPoint.extension_of_mem (F.isCompact_stereographicRim n hn) z.property]
    exact hnearest
  apply F.stereographicBoundaryParam_injective n hn
  exact (F.equatorFootParameter_physical n hn R z).trans he

theorem equatorCoordinateReadout_tubeMap (p : equatorTubeDomain n R) :
    F.equatorCoordinateReadout normal n hn R
      (F.equatorTubeMap normal n hn hc hR hTube hreach p) = p.val := by
  have hvne : p.val.1 ≠ 0 := by intro he; simpa [he] using p.property.1
  have horth := F.patchConormal_orthogonal normal n hn hc hR p.val.1
  have horth' : ⟪F.stereographicNormal normal n hn p.val.1,
      F.patchConormal normal n hn p.val.1⟫_ℝ = 0 := by rwa [real_inner_comm]
  unfold equatorCoordinateReadout
  rw [F.equatorFootParameter_tubeMap normal n hn hc hR hTube hreach p]
  change (p.val.1,⟪_,(_+_)-_⟫_ℝ,⟪_,(_+_)-_⟫_ℝ) = p.val
  simp only [add_sub_cancel_left,inner_add_right,inner_smul_right,
    real_inner_self_eq_norm_sq,F.norm_stereographicNormal,
    F.norm_patchConormal normal n hn hc hR hvne,horth,horth',one_pow,mul_one,mul_zero,
    add_zero,zero_add]

theorem equatorTubeMap_injective :
    Function.Injective (F.equatorTubeMap normal n hn hc hR hTube hreach) := by
  intro p q he
  apply Subtype.ext
  have h := congrArg (F.equatorCoordinateReadout normal n hn R) he
  simpa only [F.equatorCoordinateReadout_tubeMap normal n hn hc hR hTube hreach] using h


theorem equatorTubeMap_surjective :
    Function.Surjective (F.equatorTubeMap normal n hn hc hR hTube hreach) := by
  intro z
  obtain ⟨p,hp,he⟩ := F.equatorNormalMap_surjOn normal n hn hc hR z.property
  exact ⟨⟨p,hp⟩,Subtype.ext he⟩

/-- The actual normal-plane map is a homeomorphism onto the entire literal
metric tube. Its inverse continuity is proved from canonical nearest feet. -/
def equatorTubeHomeomorph :
    equatorTubeDomain n R ≃ₜ thickening R (F.stereographicRim n hn) := by
  let e := Equiv.ofBijective (F.equatorTubeMap normal n hn hc hR hTube hreach)
    ⟨F.equatorTubeMap_injective normal n hn hc hR hTube hreach,
      F.equatorTubeMap_surjective normal n hn hc hR hTube hreach⟩
  refine { e with
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · exact F.continuous_equatorTubeMap normal n hn hc hR hTube hreach
  · apply continuous_induced_rng.mpr
    have he : (fun z => (e.symm z).val) = F.equatorCoordinateReadout normal n hn R := by
      funext z
      obtain ⟨p,rfl⟩ := F.equatorTubeMap_surjective normal n hn hc hR hTube hreach z
      change (e.symm (e p)).val = _
      rw [e.symm_apply_apply]
      exact (F.equatorCoordinateReadout_tubeMap normal n hn hc hR hTube hreach p).symm
    change Continuous (fun z => (e.symm z).val)
    rw [he]
    exact F.continuous_equatorCoordinateReadout normal n hn hc hR hreach

@[simp] theorem equatorTubeHomeomorph_apply (p : equatorTubeDomain n R) :
    (F.equatorTubeHomeomorph normal n hn hc hR hTube hreach p).val =
      F.equatorNormalMap normal n hn p.val := rfl

theorem equatorTubeHomeomorph_symm_apply (z : thickening R (F.stereographicRim n hn)) :
    ((F.equatorTubeHomeomorph normal n hn hc hR hTube hreach).symm z).val =
      F.equatorCoordinateReadout normal n hn R z := by
  obtain ⟨p,rfl⟩ := (F.equatorTubeHomeomorph normal n hn hc hR hTube hreach).surjective z
  rw [Homeomorph.symm_apply_apply]
  exact (F.equatorCoordinateReadout_tubeMap normal n hn hc hR hTube hreach p).symm

/-- In coordinates, distance to the physical equator is the exact Euclidean
length of the two signed normal coefficients. -/
theorem equatorTubeHomeomorph_infDist (p : equatorTubeDomain n R) :
    infDist (F.equatorTubeHomeomorph normal n hn hc hR hTube hreach p).val
      (F.stereographicRim n hn) = Real.sqrt (p.val.2.1^2+p.val.2.2^2) :=
  (F.equator_normalPlane_nearest normal n hn hc hR hTube hreach p.property.1
    p.val.2.1 p.val.2.2 p.property.2).2.1

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding


open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorFootParameter_physical,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_equatorFootParameter,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_equatorCoordinateReadout,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_equatorTubeMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorCoordinateReadout_tubeMap,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorTubeMap_surjective,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorTubeHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorTubeHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorTubeHomeomorph_symm_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.equatorTubeHomeomorph_infDist] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
