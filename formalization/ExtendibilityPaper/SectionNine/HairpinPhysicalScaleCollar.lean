import ExtendibilityPaper.SectionNine.BridgeGeometricHalfCollar
import ExtendibilityPaper.Geometry.TamePointSimilarityWitness

/-! The material half-collar of a tame point is intrinsic under positive
Euclidean similarities. The similar point `Point.similarity` has the same
source and boundary, its physical immersion is `x ↦ c + s • L x` after the
original one, its unit normal is the frame image of the original normal,
and its tame radius is multiplied by `s`. Its inward collar is some collar
supplied by the definition of a tame point. Uniqueness of lifts of normal
rays through the locally injective immersion identifies the chosen collar
at depth `s*t` with the original chosen collar at depth `t`. Hence the
labeled half-collars, of depths `s*R/2` and `R/2`, are the same subsets of
the material source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalScale
open Geometry TameParameterSpace WorkingCollar GeometricCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
variable (c : Ambient d) (s : ℝ) (hs : 0 < s) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d) (p : Point b R)

/-- The depth `s*t` in the scaled closed interval. -/
def scaledDepth {T : ℝ} (t : Icc (0:ℝ) T) : Icc (0:ℝ) (s*T) :=
  ⟨s*t.val, mul_nonneg hs.le t.property.1, mul_le_mul_of_nonneg_left t.property.2 hs.le⟩

omit [NeZero d] in
theorem continuous_scaledDepth {T : ℝ} : Continuous (scaledDepth s hs (T := T)) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- **The inward collar is intrinsic.** The chosen collar of the similar
point at depth `s*t` is the chosen collar of the original point at depth
`t`, at every depth below the tame radius. -/
theorem similarity_inwardStrip {T : ℝ} (hTR : T < R) (z : N × Icc (0:ℝ) T) :
    (Point.similarity c s hs L p).inwardStrip (s*T) (z.1, scaledDepth s hs z.2) =
      p.inwardStrip T z := by
  have hT : 0 ≤ T := z.2.property.1.trans z.2.property.2
  have hsTR : s*T < s*R := mul_lt_mul_of_pos_left hTR hs
  let : PreconnectedSpace (Icc (0:ℝ) T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq : (fun t : Icc (0:ℝ) T =>
      (Point.similarity c s hs L p).inwardStrip (s*T) (z.1, scaledDepth s hs t)) =
      (fun t => p.inwardStrip T (z.1, t)) := by
    refine (T2Space.isSeparatedMap (Point.similarity c s hs L p).f.map).eq_of_comp_eq
      (Point.similarity c s hs L p).f.isLocallyInjective
      (((Point.similarity c s hs L p).continuous_inwardStrip hsTR).comp
        (continuous_const.prodMk (continuous_scaledDepth s hs)))
      ((p.continuous_inwardStrip hTR).comp (continuous_const.prodMk continuous_id))
      ?_ ⟨0, le_rfl, hT⟩ ?_
    · funext t
      change (Point.similarity c s hs L p).f.map
          ((Point.similarity c s hs L p).inwardStrip (s*T) (z.1, scaledDepth s hs t)) =
        (Point.similarity c s hs L p).f.map (p.inwardStrip T (z.1, t))
      rw [(Point.similarity c s hs L p).map_inwardStrip hsTR, Point.similarity_map,
        p.map_inwardStrip hTR]
      simp only [Point.inwardPhysical, Point.similarity_map, Point.similarity_normal_map, scaledDepth,
        map_sub, map_smul, smul_sub, smul_smul]
      abel
    · have h0 : scaledDepth s hs (⟨0, le_rfl, hT⟩ : Icc (0:ℝ) T) =
          ⟨0, le_rfl, mul_nonneg hs.le hT⟩ := Subtype.ext (mul_zero s)
      rw [h0, (Point.similarity c s hs L p).inwardStrip_zero (mul_nonneg hs.le hT),
        p.inwardStrip_zero hT]
  exact congrFun heq z.2

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- The material band of the similar point of depth `s*T` is the material
band of the original point of depth `T`, for every depth up to the tame
radius. -/
theorem materialBand_similarity (S : Set N) {T : ℝ} (hT : T ≤ R) :
    materialBand (Point.similarity c s hs L p) S (s*T) = materialBand p S T := by
  have key (n : N) (t : ℝ) (ht0 : 0 ≤ t) (htT : t < T) :
      (Point.similarity c s hs L p).collar.chart (n, inwardHalf (s*t)) =
        p.collar.chart (n, inwardHalf t) := by
    have hlt : t < R := htT.trans_le hT
    exact similarity_inwardStrip c s hs L p hlt (n, ⟨t, ht0, le_rfl⟩)
  ext x
  constructor
  · rintro ⟨⟨n, t⟩, ⟨hn, ht⟩, rfl⟩
    change t.val 0 < s*T at ht
    have ht0 : 0 ≤ t.val 0 / s := div_nonneg t.property hs.le
    have htT : t.val 0 / s < T := by rwa [div_lt_iff₀ hs, mul_comm]
    have hk := key n (t.val 0 / s) ht0 htT
    rw [mul_div_cancel₀ _ hs.ne', inwardHalf_of_half] at hk
    refine ⟨(n, inwardHalf (t.val 0 / s)), ⟨hn, ?_⟩, hk.symm⟩
    change max 0 (t.val 0 / s) < T
    rwa [max_eq_right ht0]
  · rintro ⟨⟨n, t⟩, ⟨hn, ht⟩, rfl⟩
    change t.val 0 < T at ht
    have hk := key n (t.val 0) t.property ht
    rw [inwardHalf_of_half] at hk
    refine ⟨(n, inwardHalf (s * t.val 0)), ⟨hn, ?_⟩, hk⟩
    change max 0 (s * t.val 0) < s*T
    rw [max_eq_right (mul_nonneg hs.le t.property)]
    exact mul_lt_mul_of_pos_left ht hs

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- **The labeled half-collar is unchanged by the similarity.** -/
theorem halfCollar_similarity (S : Set N) :
    halfCollar (Point.similarity c s hs L p) S = halfCollar p S := by
  have h := materialBand_similarity c s hs L p S (half_le_self p.positive.le)
  rwa [← mul_div_assoc] at h

end ExtendibilityPaper.SectionNine.HairpinPhysicalScale

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarity_inwardStrip,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.materialBand_similarity,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.halfCollar_similarity] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
