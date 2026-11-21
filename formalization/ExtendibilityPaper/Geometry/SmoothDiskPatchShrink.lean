import ExtendibilityPaper.Geometry.SmoothDiskStereographicNormalChart
import ExtendibilityPaper.Geometry.NormalTubeNearestPoint
import ExtendibilityPaper.Geometry.CompactFiberShrink
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion

/-! # A confined smooth shrinking motion of an actual hemisphere patch

The support is the image of one fixed compact coordinate box in the actual
stereographic normal chart. Its horizontal and normal extents are independent
of the amount of shrinking. All physical maps and support sets refer to the
original embedded disk and normal field.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)

/-- The fixed coordinate support, with a strict margin inside the normal strip. -/
def patchShrinkCoordinateSupport (R : ℝ) : Set (normalHyperplane n × ℝ) :=
  closedBall (0:normalHyperplane n) 2 ×ˢ Icc (-R/2) (R/2)

/-- The actual compact physical set on which the patch motion can act. -/
def patchShrinkSupport (R : ℝ) : Set (Ambient d) :=
  F.stereographicNormalMap normal n hn '' patchShrinkCoordinateSupport n R

omit [NeZero d] in
theorem isCompact_patchShrinkCoordinateSupport (R : ℝ) :
    IsCompact (patchShrinkCoordinateSupport n R) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

theorem isCompact_patchShrinkSupport (R : ℝ) : IsCompact (F.patchShrinkSupport normal n hn R) :=
  (isCompact_patchShrinkCoordinateSupport n R).image
    (F.contDiff_stereographicNormalMap normal n hn).continuous

omit [NeZero d] in
theorem patchShrinkCoordinateSupport_subset_strip {R : ℝ} (hR : 0<R) :
    patchShrinkCoordinateSupport n R ⊆ univ ×ˢ Ioo (-R) R := by
  rintro ⟨v,t⟩ ⟨_,ht⟩
  exact ⟨mem_univ _,by constructor <;> linarith [ht.1,ht.2]⟩

theorem patchShrinkSupport_subset_chart_target {R : ℝ} (hR : 0<R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    F.patchShrinkSupport normal n hn R ⊆
      (F.stereographicNormalChart normal n hn hc hTube).target :=
  image_mono (patchShrinkCoordinateSupport_subset_strip n hR)

/-- The physical support stays within the closed half-radius boundary tube. -/
theorem patchShrinkSupport_subset_cthickening (R : ℝ) :
    F.patchShrinkSupport normal n hn R ⊆ cthickening (R/2) (range F.boundaryMap) := by
  rintro _ ⟨⟨v,t⟩,⟨_,ht⟩,rfl⟩
  refine mem_cthickening_of_dist_le _ (F.boundaryMap (inverseStereoSphere n hn v))
    (R/2) (range F.boundaryMap) ⟨inverseStereoSphere n hn v,rfl⟩ ?_
  calc
    dist (F.stereographicNormalMap normal n hn (v,t))
        (F.boundaryMap (inverseStereoSphere n hn v)) = |t| :=
      F.toImmersedRegion.normalTube_dist normal (inverseStereoSphere n hn v) t
    _ ≤ R/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩

/-- A containing ball is chosen from the original chart before the shrinking
factor or later isotopy parameter is supplied. -/
theorem exists_patchShrinkSupport_ball (R : ℝ) (c : Ambient d) :
    ∃ L : ℝ, 0<L ∧ F.patchShrinkSupport normal n hn R ⊆ ball c L :=
  (F.isCompact_patchShrinkSupport normal n hn R).isBounded.subset_ball_lt 0 c

/-- Shrinking the source disk sufficiently puts its actual physical image
in any prescribed neighborhood of the pole. -/
theorem exists_small_stereographicPatch {ε : ℝ} (hε : 0<ε) :
    ∃ k : ℝ, 0<k ∧ k≤1 ∧
      F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) k ⊆
        ball (F.stereographicBoundaryParam n hn 0) ε := by
  obtain ⟨δ,hδ,hmap⟩ := Metric.continuousAt_iff.mp
    (F.contDiff_stereographicBoundaryParam n hn).continuous.continuousAt ε hε
  refine ⟨min 1 (δ/2),lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  apply hmap
  have hv' : dist v 0≤min 1 (δ/2) := hv
  exact hv'.trans_lt ((min_le_right _ _).trans_lt (by linarith))

variable {R k : ℝ} (hR : 0<R)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hk : 0<k) (hk1 : k≤1)

/-- The actual globally smooth ambient shrink, confined to the fixed chart
support. Its inverse is constructed and proved smooth, not supplied. -/
def patchShrink : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ :=
  SmoothChartSupportedMotion.ambientDiffeomorph
    (F.stereographicNormalChart normal n hn hc hTube)
    (CompactFiberShrink.diffeomorph (E:=normalHyperplane n) hk hk1 (R/2))
    (isCompact_patchShrinkCoordinateSupport n R)
    (patchShrinkCoordinateSupport_subset_strip n hR)
    (fun p hp => CompactFiberShrink.diffeomorph_eq_of_not_mem hk hk1 (R/2) (half_pos hR)
      (by simpa only [patchShrinkCoordinateSupport,neg_div] using hp))
    (F.contDiff_stereographicNormalMap normal n hn).contDiffOn
    (F.contDiffOn_stereographicNormalChart_symm normal n hn hc hTube)

/-- Literal conjugation in the original signed normal coordinates. -/
theorem patchShrink_apply_normalCoordinates (p : normalHyperplane n × ℝ) (hp : |p.2|<R) :
    F.patchShrink normal n hn hR hc hTube hk hk1
        (F.stereographicNormalMap normal n hn p) =
      F.stereographicNormalMap normal n hn (CompactFiberShrink.fiberMap k (R/2) p) :=
  SmoothChartSupportedMotion.ambientDiffeomorph_apply _ _ _ _ _ _ _
    (show p∈univ ×ˢ Ioo (-R) R from ⟨mem_univ _,abs_lt.mp hp⟩)

/-- On the entire marked disk the physical boundary map is exactly
reparametrized by scalar multiplication. -/
theorem patchShrink_apply_boundary (v : normalHyperplane n) (hv : ‖v‖≤1) :
    F.patchShrink normal n hn hR hc hTube hk hk1 (F.stereographicBoundaryParam n hn v) =
      F.stereographicBoundaryParam n hn (k • v) := by
  have h := F.patchShrink_apply_normalCoordinates normal n hn hR hc hTube hk hk1 (v,0)
    (by simpa using hR)
  have he : CompactFiberShrink.fiberMap k (R/2) (v,0) = (k • v,0) :=
    CompactFiberShrink.fiberMap_central k (R/2) hv
  rw [he] at h
  simpa only [stereographicNormalMap,zero_smul,add_zero] using h

/-- Exact image of the original closed hemisphere in its rational coordinates. -/
theorem patchShrink_image_patch :
    F.patchShrink normal n hn hR hc hTube hk hk1 ''
        (F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) 1) =
      F.stereographicBoundaryParam n hn '' closedBall (0:normalHyperplane n) k := by
  ext z
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨k • v,?_,(F.patchShrink_apply_boundary normal n hn hR hc hTube hk hk1 v
      (mem_closedBall_zero_iff.mp hv)).symm⟩
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hk.le]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hk.le
  · rintro ⟨v,hv,rfl⟩
    have hv' : ‖k⁻¹ • v‖≤1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
      calc
        k⁻¹*‖v‖ ≤ k⁻¹*k := mul_le_mul_of_nonneg_left
          (mem_closedBall_zero_iff.mp hv) (inv_nonneg.mpr hk.le)
        _ = 1 := inv_mul_cancel₀ hk.ne'
    refine ⟨F.stereographicBoundaryParam n hn (k⁻¹ • v),
      ⟨k⁻¹ • v,mem_closedBall_zero_iff.mpr hv',rfl⟩,?_⟩
    rw [F.patchShrink_apply_boundary normal n hn hR hc hTube hk hk1 _ hv',
      smul_inv_smul₀ hk.ne']

theorem patchShrink_fixed {z : Ambient d} (hz : z∉F.patchShrinkSupport normal n hn R) :
    F.patchShrink normal n hn hR hc hTube hk hk1 z=z :=
  SmoothChartSupportedMotion.ambientDiffeomorph_fixed _ _ _ _ _ _ _ hz

theorem patchShrink_symm_fixed {z : Ambient d} (hz : z∉F.patchShrinkSupport normal n hn R) :
    (F.patchShrink normal n hn hR hc hTube hk hk1).symm z=z :=
  SmoothChartSupportedMotion.ambientDiffeomorph_symm_fixed _ _ _ _ _ _ _ hz

/-- A containing sphere and everything outside it are fixed exactly. -/
theorem patchShrink_fixed_outside_ball (c : Ambient d) (L : ℝ)
    (hL : F.patchShrinkSupport normal n hn R ⊆ ball c L) {z : Ambient d}
    (hz : L≤dist z c) : F.patchShrink normal n hn hR hc hTube hk hk1 z=z :=
  F.patchShrink_fixed normal n hn hR hc hTube hk hk1
    (fun h => (not_lt_of_ge hz) (hL h))

include hR hc hTube in
/-- The original physical hemisphere can be shrunk into an arbitrarily
small ball by an actual ambient diffeomorphism with this fixed compact support. -/
theorem exists_confined_hemisphere_shrink {ε : ℝ} (hε : 0<ε) :
    ∃ H : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞,
      H '' (F.boundaryMap '' {x : Boundary d | 0≤⟪n,x.val⟫_ℝ}) ⊆
        ball (F.stereographicBoundaryParam n hn 0) ε ∧
      ∀ z∉F.patchShrinkSupport normal n hn R, H z=z := by
  obtain ⟨k,hk,hk1,hsmall⟩ := F.exists_small_stereographicPatch n hn hε
  refine ⟨F.patchShrink normal n hn hR hc hTube hk hk1,?_,?_⟩
  · rw [← F.image_stereographicBoundaryParam_closedBall n hn,
      F.patchShrink_image_patch normal n hn hR hc hTube hk hk1]
    exact hsmall
  · exact fun _ hz => F.patchShrink_fixed normal n hn hR hc hTube hk hk1 hz

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_patchShrinkCoordinateSupport,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_patchShrinkSupport,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkCoordinateSupport_subset_strip,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkSupport_subset_chart_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrinkSupport_subset_cthickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_patchShrinkSupport_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_small_stereographicPatch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_apply_normalCoordinates,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_apply_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_image_patch,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_symm_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_fixed_outside_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_confined_hemisphere_shrink] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
