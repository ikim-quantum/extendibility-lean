import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodContraction
import ExtendibilityPaper.Geometry.SmoothDiskPatchShrinkInterior

/-!
# The contraction of both chart coordinates preserves the original disk

The actual chart contraction multiplies both coordinates by the same strictly
positive scalar. It therefore preserves zero normal height, and hence exact
membership in the original physical boundary. Applying this at every time of
the actual isotopy proves preservation of the full disk and its interior.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.CompactChartBallShrink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (hk1 : k ≤ 1)

include hk hk1 in
omit [FiniteDimensional ℝ E] in
private theorem contractionCoefficient_pos (p : E × ℝ) :
    0 < CompactRadialShrink.coefficient k (coordinateEquiv hR p) := by
  unfold CompactRadialShrink.coefficient
  exact add_pos_of_pos_of_nonneg hk
    (mul_nonneg (sub_nonneg.mpr hk1) (Real.smoothTransition.nonneg _))

include hk1 in
omit [FiniteDimensional ℝ E] in
private theorem contractionCoefficient_le_one (p : E × ℝ) :
    CompactRadialShrink.coefficient k (coordinateEquiv hR p) ≤ 1 := by
  unfold CompactRadialShrink.coefficient
  have h := mul_le_mul_of_nonneg_left
    (Real.smoothTransition.le_one (‖coordinateEquiv hR p‖ ^ 2 - 1))
    (sub_nonneg.mpr hk1)
  linarith

/-- Anisotropic linear conjugation retains the same positive radial factor. -/
theorem diffeomorph_eq_smul (p : E × ℝ) :
    diffeomorph hR hk hk1 p =
      CompactRadialShrink.coefficient k (coordinateEquiv hR p) • p := by
  rw [diffeomorph_apply, shrinkMap, CompactRadialShrink.radialMap, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

theorem diffeomorph_snd_eq_zero_iff (p : E × ℝ) :
    (diffeomorph hR hk hk1 p).2 = 0 ↔ p.2 = 0 := by
  rw [diffeomorph_eq_smul]
  change CompactRadialShrink.coefficient k (coordinateEquiv hR p) * p.2 = 0 ↔ _
  exact mul_eq_zero.trans (or_iff_right (ne_of_gt (contractionCoefficient_pos hR hk hk1 p)))

theorem diffeomorph_mem_strip (p : E × ℝ) (hp : |p.2| < R) :
    |(diffeomorph hR hk hk1 p).2| < R := by
  rw [diffeomorph_eq_smul]
  change |CompactRadialShrink.coefficient k (coordinateEquiv hR p) * p.2| < R
  rw [abs_mul, abs_of_pos (contractionCoefficient_pos hR hk hk1 p)]
  exact (mul_le_mul_of_nonneg_right (contractionCoefficient_le_one hR hk1 p)
    (abs_nonneg p.2)).trans_lt (by simpa only [one_mul] using hp)

end ExtendibilityPaper.Geometry.CompactChartBallShrink

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall CompactFiberShrinkIsotopy
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R k : ℝ} (hR : 0 < R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hk : 0 < k) (hk1 : k ≤ 1)

/-- Contracting the signed depth preserves its zero set exactly. -/
theorem patchContraction_mem_boundary_iff (z : Ambient d) :
    F.patchContraction normal n hn hR hc hTube hk hk1 z ∈ range F.boundaryMap ↔
      z ∈ range F.boundaryMap := by
  by_cases hs : z ∈ F.patchContractionSupport normal n hn (R := R)
  · obtain ⟨p, hp, rfl⟩ := hs
    have ht := CompactChartBallShrink.supportBox_subset_strip hR hp
    rw [F.patchContraction_apply_normalCoordinates normal n hn hR hc hTube hk hk1 p ht,
      F.stereographicNormalMap_mem_boundary_iff normal n hn hR hTube _
        (CompactChartBallShrink.diffeomorph_mem_strip hR hk hk1 p ht),
      CompactChartBallShrink.diffeomorph_snd_eq_zero_iff,
      F.stereographicNormalMap_mem_boundary_iff normal n hn hR hTube p ht]
  · rw [F.patchContraction_fixed normal n hn hR hc hTube hk hk1 hs]

theorem patchContraction_image_boundary :
    F.patchContraction normal n hn hR hc hTube hk hk1 '' range F.boundaryMap =
      range F.boundaryMap := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (F.patchContraction_mem_boundary_iff normal n hn hR hc hTube hk hk1 x).mpr hx
  · intro hz
    let H := F.patchContraction normal n hn hR hc hTube hk hk1
    refine ⟨H.symm z, ?_, H.apply_symm_apply z⟩
    exact (F.patchContraction_mem_boundary_iff normal n hn hR hc hTube hk hk1
      (H.symm z)).mp (by
        change H (H.symm z) ∈ range F.boundaryMap
        simpa only [H.apply_symm_apply] using hz)

theorem patchContraction_symm_mem_boundary_iff (z : Ambient d) :
    (F.patchContraction normal n hn hR hc hTube hk hk1).symm z ∈ range F.boundaryMap ↔
      z ∈ range F.boundaryMap := by
  simpa only [Diffeomorph.apply_symm_apply] using
    (F.patchContraction_mem_boundary_iff normal n hn hR hc hTube hk hk1
      ((F.patchContraction normal n hn hR hc hTube hk hk1).symm z)).symm

theorem patchContraction_symm_image_boundary :
    (F.patchContraction normal n hn hR hc hTube hk hk1).symm '' range F.boundaryMap =
      range F.boundaryMap := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (F.patchContraction_symm_mem_boundary_iff normal n hn hR hc hTube hk hk1 x).mpr hx
  · intro hz
    exact ⟨F.patchContraction normal n hn hR hc hTube hk hk1 z,
      (F.patchContraction_mem_boundary_iff normal n hn hR hc hTube hk hk1 z).mpr hz,
      (F.patchContraction normal n hn hR hc hTube hk hk1).symm_apply_apply z⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall CompactFiberShrinkIsotopy
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R k : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hk : 0<k) (hk1 : k≤1)

theorem patchContractionIsotopy_mem_boundary_iff (u : ℝ) (z : Ambient d) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u z ∈ range F.boundaryMap ↔
      z∈range F.boundaryMap :=
  F.patchContraction_mem_boundary_iff normal n hn hR hc hTube
    (factor_pos hk hk1 u) (factor_le_one hk1 u) z

theorem patchContractionIsotopy_image_boundary (u : ℝ) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u '' range F.boundaryMap =
      range F.boundaryMap :=
  F.patchContraction_image_boundary normal n hn hR hc hTube
    (factor_pos hk hk1 u) (factor_le_one hk1 u)

/-- Every actual time slice preserves membership in the original closed disk. -/
theorem patchContractionIsotopy_mem_image_iff (u : ℝ) (z : Ambient d) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u z ∈ F.image ↔ z∈F.image := by
  apply BoundaryPreservingMotion.mem_closed_iff_of_continuous_family F.image
    F.isCompact_image.isClosed
    (fun t x => F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 t x)
    _ 0 (F.patchContractionIsotopy_zero normal n hn hR hc hTube hk hk1) _ u z
  · intro x
    exact Continuous.comp
      (g:=fun p : ℝ×Ambient d => F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 p.1 p.2)
      (f:=fun t : ℝ => (t,x))
      (F.contDiff_patchContractionIsotopy normal n hn hR hc hTube hk hk1).continuous
      (continuous_id.prodMk continuous_const)
  · intro t x
    rw [← F.boundaryMap_range_eq_frontier]
    exact F.patchContractionIsotopy_mem_boundary_iff normal n hn hR hc hTube hk hk1 t x

theorem patchContractionIsotopy_image_image (u : ℝ) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u '' F.image = F.image := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.patchContractionIsotopy_mem_image_iff normal n hn hR hc hTube hk hk1 u x).mpr hx
  · intro hz
    let H := F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    exact (F.patchContractionIsotopy_mem_image_iff normal n hn hR hc hTube hk hk1 u
      (H.symm z)).mp (by
        change H (H.symm z)∈F.image
        simpa only [H.apply_symm_apply] using hz)

theorem patchContractionIsotopy_image_interior (u : ℝ) :
    F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u '' interior F.image =
      interior F.image := by
  have h := (F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u).toHomeomorph.image_interior F.image
  change F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u '' interior F.image =
    interior (F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 u '' F.image) at h
  rw [F.patchContractionIsotopy_image_image normal n hn hR hc hTube hk hk1 u] at h
  exact h

theorem patchContraction_mem_image_iff (z : Ambient d) :
    F.patchContraction normal n hn hR hc hTube hk hk1 z ∈ F.image ↔ z∈F.image := by
  simpa only [F.patchContractionIsotopy_one normal n hn hR hc hTube hk hk1] using
    F.patchContractionIsotopy_mem_image_iff normal n hn hR hc hTube hk hk1 1 z

/-- The full physical disk is preserved, not merely its boundary. -/
theorem patchContraction_image_image :
    F.patchContraction normal n hn hR hc hTube hk hk1 '' F.image = F.image := by
  have he : (F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 1 : Ambient d→Ambient d) =
      F.patchContraction normal n hn hR hc hTube hk hk1 :=
    funext (F.patchContractionIsotopy_one normal n hn hR hc hTube hk hk1)
  simpa only [he] using F.patchContractionIsotopy_image_image normal n hn hR hc hTube hk hk1 1

/-- The same actual ambient diffeomorphism preserves the disk interior. -/
theorem patchContraction_image_interior :
    F.patchContraction normal n hn hR hc hTube hk hk1 '' interior F.image = interior F.image := by
  have he : (F.patchContractionIsotopy normal n hn hR hc hTube hk hk1 1 : Ambient d→Ambient d) =
      F.patchContraction normal n hn hR hc hTube hk hk1 :=
    funext (F.patchContractionIsotopy_one normal n hn hR hc hTube hk hk1)
  simpa only [he] using F.patchContractionIsotopy_image_interior normal n hn hR hc hTube hk hk1 1

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_eq_smul,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_snd_eq_zero_iff,
      ``ExtendibilityPaper.Geometry.CompactChartBallShrink.diffeomorph_mem_strip,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_image_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_symm_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_symm_image_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_image_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_mem_image_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_image_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContractionIsotopy_image_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_mem_image_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_image_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchContraction_image_interior] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
