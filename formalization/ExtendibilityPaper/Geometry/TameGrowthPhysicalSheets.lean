import ExtendibilityPaper.Geometry.TameGrowthOffsetPerturbation
import ExtendibilityPaper.Geometry.TameGrowthCoordinateTent

/-!
# Actual physical sheets normalized to the unit disk

A small scheduled height sheet is a `23/48`-Lipschitz perturbation of the
horizontal inclusion. Translating and rescaling its parameter disk to the
unit disk preserves this constant exactly. The formulas use the actual
immersed boundary and its normal, and the source disk is the exact support
of the corresponding coordinate tent.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

section Rescaling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Translate a parameter disk to the origin and rescale both coordinates
and image by its radius. The output reference point is arbitrary. -/
def normalizedDiskMap (H : E → F) (center : E) (base : F) (s : ℝ) (u : E) : F :=
  s⁻¹ • (H (center + s • u) - base)

/-- Scaling a unit closed disk gives a closed disk of positive radius. -/
theorem add_smul_mem_closedBall {center : E} {s : ℝ} (hs : 0 < s)
    {u : E} (hu : u ∈ Metric.closedBall 0 1) : center + s • u ∈ Metric.closedBall center s := by
  change dist (center + s • u) center ≤ s
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
  have hu' : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
  nlinarith

/-- Simultaneous scaling of a disk and its image preserves the Lipschitz
constant of the displacement from any fixed linear reference map. -/
theorem normalizedDiskMap_displacement_lipschitzOnWith
    (H : E → F) (A : E →L[ℝ] F) (center : E) (base : F) {s : ℝ} (hs : 0 < s)
    {K : ℝ≥0} (hH : LipschitzOnWith K (fun v => H v - A v) (Metric.closedBall center s)) :
    LipschitzOnWith K (fun u => normalizedDiskMap H center base s u - A u)
      (Metric.closedBall 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have h := hH.dist_le_mul (center + s • u) (add_smul_mem_closedBall hs hu)
    (center + s • v) (add_smul_mem_closedBall hs hv)
  have hid : (normalizedDiskMap H center base s u - A u) -
      (normalizedDiskMap H center base s v - A v) =
      s⁻¹ • ((H (center + s • u) - A (center + s • u)) -
        (H (center + s • v) - A (center + s • v))) := by
    simp only [normalizedDiskMap, map_add, map_smul, smul_sub, smul_add, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
    module
  have hdist : dist (center + s • u) (center + s • v) = s * dist u v := by
    rw [dist_eq_norm, show center + s • u - (center + s • v) = s • (u-v) by module,
      norm_smul, Real.norm_of_nonneg hs.le, dist_eq_norm]
  rw [hdist] at h
  rw [dist_eq_norm] at h
  rw [dist_eq_norm, hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  calc
    _ ≤ s⁻¹ * ((K : ℝ) * (s * dist u v)) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)
    _ = (K : ℝ) * (s⁻¹*s) * dist u v := by ring
    _ = _ := by rw [inv_mul_cancel₀ hs.ne', mul_one]

/-- The source image of a positive-radius open disk is exactly the image of
the unit open disk under its affine parameterization. -/
theorem image_ball_eq_image_rescaled_unitBall {X : Type*} (g : E → X) (center : E)
    {s : ℝ} (hs : 0 < s) :
    g '' Metric.ball center s = (fun u => g (center + s • u)) '' Metric.ball 0 1 := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨s⁻¹ • (v-center),?_,?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      have hv' : ‖v-center‖ < s := by simpa only [mem_ball, dist_eq_norm] using hv
      exact (inv_mul_lt_one₀ hs).mpr hv'
    · simp only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  · rintro ⟨u,hu,rfl⟩
    refine ⟨center+s•u,?_,rfl⟩
    change dist (center+s•u) center < s
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    have hu' : ‖u‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hu
    nlinarith

/-- The closed parameter disk has the corresponding exact unit-disk
parameterization, including its boundary sphere. -/
theorem image_closedBall_eq_image_rescaled_unitClosedBall {X : Type*} (g : E → X) (center : E)
    {s : ℝ} (hs : 0 < s) :
    g '' Metric.closedBall center s =
      (fun u => g (center + s • u)) '' Metric.closedBall 0 1 := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨s⁻¹ • (v-center),?_,?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      have hv' : ‖v-center‖ ≤ s := by simpa only [mem_closedBall, dist_eq_norm] using hv
      calc
        _ ≤ s⁻¹*s := mul_le_mul_of_nonneg_left hv' (inv_nonneg.mpr hs.le)
        _ = 1 := inv_mul_cancel₀ hs.ne'
    · simp only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  · rintro ⟨u,hu,rfl⟩
    exact ⟨center+s•u,add_smul_mem_closedBall hs hu,rfl⟩

end Rescaling

namespace ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The actual physical height sheet, centered at the unshifted boundary
basepoint and normalized to a unit parameter disk. -/
def normalizedPhysicalSheet (g : f.LocalBoundaryGraph normal y (R/8))
    (s : ℝ) (w : normalHyperplane (normal.map y) → ℝ) :
    normalHyperplane (normal.map y) → Ambient d :=
  normalizedDiskMap (fun v => g.offsetMap (v,w v)) (f.projectedBoundary normal y y)
    (g.offsetMap (f.projectedBoundary normal y y,0)) s

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- Explicit physical coordinates of the normalized sheet, using the actual
source graph and actual unit normal field. -/
theorem normalizedPhysicalSheet_apply (g : f.LocalBoundaryGraph normal y (R/8))
    (s : ℝ) (w : normalHyperplane (normal.map y) → ℝ) (u : normalHyperplane (normal.map y)) :
    g.normalizedPhysicalSheet s w u =
      s⁻¹ • (f.boundaryMap (g.map (f.projectedBoundary normal y y + s • u)) +
        w (f.projectedBoundary normal y y + s • u) •
          normal.map (g.map (f.projectedBoundary normal y y + s • u)) - f.boundaryMap y) := by
  simp only [normalizedPhysicalSheet, normalizedDiskMap, offsetMap, g.basepoint, zero_smul, add_zero]

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- Undoing the normalization recovers exactly the physical sheet point. -/
theorem rescale_normalizedPhysicalSheet (g : f.LocalBoundaryGraph normal y (R/8))
    {s : ℝ} (hs : 0 < s) (w : normalHyperplane (normal.map y) → ℝ)
    (u : normalHyperplane (normal.map y)) :
    f.boundaryMap y + s • g.normalizedPhysicalSheet s w u =
      g.offsetMap (f.projectedBoundary normal y y + s • u,
        w (f.projectedBoundary normal y y + s • u)) := by
  change f.boundaryMap y + s • (s⁻¹ • (_ - g.offsetMap (f.projectedBoundary normal y y,0))) = _
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, g.offsetMap_center, add_sub_cancel]

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The actual closed physical sheet disk is precisely the translated and
scaled image of the normalized closed unit disk. -/
theorem physicalSheet_closedDisk_eq_normalized_image
    (g : f.LocalBoundaryGraph normal y (R/8)) {s : ℝ} (hs : 0 < s)
    (w : normalHyperplane (normal.map y) → ℝ) :
    (fun v => g.offsetMap (v,w v)) '' closedBall (f.projectedBoundary normal y y) s =
      (fun u => f.boundaryMap y + s • g.normalizedPhysicalSheet s w u) '' closedBall 0 1 := by
  rw [image_closedBall_eq_image_rescaled_unitClosedBall _ _ hs]
  congr 1
  funext u
  exact (g.rescale_normalizedPhysicalSheet hs w u).symm

/-- The physical sheet displacement from horizontal inclusion is bounded
by the proved slab estimate at slab coordinate zero. -/
theorem physicalSheet_displacement_lipschitzOnWith
    (g : f.LocalBoundaryGraph normal y (R/8)) (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (f.projectedBoundary normal y y) (R/32)))
    (hheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |w v| ≤ R/32) :
    LipschitzOnWith (23/48 : ℝ≥0)
      (fun v => g.offsetMap (v,w v) - (v : Ambient d))
      (closedBall (f.projectedBoundary normal y y) (R/32)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv u hu
  have h := (g.offset_slab_displacement_lipschitzOnWith hc hR w hw).dist_le_mul
    (v,0) ⟨hv,by simpa using hheight v hv⟩ (u,0) ⟨hu,by simpa using hheight u hu⟩
  simpa only [add_zero, normalFrame_apply, zero_smul, add_zero, Prod.dist_eq, dist_self,
    max_eq_left dist_nonneg] using h

/-- Restriction gives the same physical displacement estimate on every
smaller closed parameter disk. -/
theorem physicalSheet_displacement_lipschitzOnWith_subdisk
    (g : f.LocalBoundaryGraph normal y (R/8)) (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (f.projectedBoundary normal y y) (R/32)))
    (hheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |w v| ≤ R/32)
    {s : ℝ} (hs : s ≤ R/32) :
    LipschitzOnWith (23/48 : ℝ≥0)
      (fun v => g.offsetMap (v,w v) - (v : Ambient d))
      (closedBall (f.projectedBoundary normal y y) s) :=
  (g.physicalSheet_displacement_lipschitzOnWith hc hR w hw hheight).mono
    (Metric.closedBall_subset_closedBall hs)

/-- Normalization preserves the actual sheet's `23/48` near-identity bound
on the unit closed disk. -/
theorem normalizedPhysicalSheet_displacement_lipschitzOnWith
    (g : f.LocalBoundaryGraph normal y (R/8)) (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall (f.projectedBoundary normal y y) (R/32)))
    (hheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |w v| ≤ R/32)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R/32) :
    LipschitzOnWith (23/48 : ℝ≥0)
      (fun u => g.normalizedPhysicalSheet s w u - (u : Ambient d))
      (closedBall 0 1) := by
  exact normalizedDiskMap_displacement_lipschitzOnWith _ (normalHyperplane (normal.map y)).subtypeL
    _ _ hs (g.physicalSheet_displacement_lipschitzOnWith_subdisk hc hR w hw hheight hsR)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The exact support of a coordinate tent is the source graph parameterized
by the open unit disk, with the same scaling as the physical sheet. -/
theorem coordinateTent_support_eq_rescaled_unitDisk
    (g : f.LocalBoundaryGraph normal y (R/8)) {s : ℝ} (hs : 0 < s) (hsR : s < R/8) :
    Function.support (g.coordinateTent s) =
      (fun u => g.map (f.projectedBoundary normal y y + s • u)) '' Metric.ball 0 1 := by
  rw [g.coordinateTent_support hsR]
  exact image_ball_eq_image_rescaled_unitBall g.map _ hs

end ImmersedRegion.LocalBoundaryGraph
end ExtendibilityPaper.Geometry
