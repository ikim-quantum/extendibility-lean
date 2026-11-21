import ExtendibilityPaper.Geometry.TameRelativeReferenceScale
import ExtendibilityPaper.Geometry.SmoothDiskReadoutReferences
import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleTameness

/-!
# Upper and lower readout references at the host's common scale

The common radius is the same positive dimension-dependent multiple of `a`
used by the compatible host. Restriction retains the literal readout sources,
immersions, normals and completed maps, and the full closed spherical collar
at this common radius.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

theorem regularCompatibleTameRadius_le_readoutScale (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    regularCompatibleTameRadius d a ≤ a/512 :=
  (regularCompatibleTameRadius_le_scale d a).trans (by linarith)

namespace SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

section Patch
variable {S : Set (Ambient d)} (hS : IsCompact S) (hne : S.Nonempty)
  (hSI : S ⊆ F.image) {R a L depth Q : ℝ}
  (hreach : HasReach S R) (ha : 0 < a) (haR : a ≤ R/4)
  (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth) (hQ : 0 < Q) (hQa : Q ≤ a/512)

/-- The literal patch readout reference at any smaller positive scale. -/
def patchReadoutReferenceAtScale :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    TameRelative.Reference
      (F.patchReadoutImmersion hS hne hSI hreach ha haR hL hdepth hcover).boundary
      Q (F.patchReadoutFixed S a ha L) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  exact (F.patchReadoutReference hS hne hSI hreach ha haR hL hdepth hcover hmargin).restrictScale hQ hQa

@[simp] theorem patchReadoutReferenceAtScale_base :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa).base =
      (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).restrictScale hQ hQa := rfl

@[simp] theorem patchReadoutReferenceAtScale_completedMap (b : ℝ) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa).base.completedMap b =
      (F.patchReadoutPoint hS hne hSI hreach ha haR hL hdepth hcover hmargin).completedMap b := rfl

/-- No endpoint is omitted: the radial formula holds also at `t = Q`. -/
theorem patchReadoutReferenceAtScale_collar_radial (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) Q) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    ((F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction S a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t)).val =
      F.outerBallCenter+(L-t.val) • n.val := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  exact F.patchReadoutReference_collar_radial hS hne hSI hreach ha haR hL hdepth hcover hmargin n
    ⟨t.val,t.property.1,t.property.2.trans hQa⟩

/-- The closed collar's physical coordinate in arbitrary boundary-source labels. -/
theorem patchReadoutReferenceAtScale_collar_val
    (z : F.patchReadoutFixed S a ha L × Icc (0 : ℝ) Q) :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    ((F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa).collar.map z).val =
      F.outerBallCenter+(L-z.2.val) • (L⁻¹ • (z.1.val.val-F.outerBallCenter)) := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  have he := (F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa).collar.normal_formula z
  change ((F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa).collar.map z).val = z.1.val.val-z.2.val • SmoothLevel.normal
    (SmoothHoledBall.definingFunction (patchReadoutFunction S a ha) (2*a/4) F.outerBallCenter L) z.1.val.val at he
  rw [SmoothHoledBall.normal_outer
    (QuarterNeighborhood.contDiff_definingFunction S (2*a) (by positivity)) hL
    (F.patchReadout_hole_subset_outerBall hS hne hSI ha hdepth hcover) z.1.property] at he
  rw [he]
  simp only [smul_smul,sub_mul,mul_inv_cancel₀ hL.ne',sub_smul,one_smul]
  abel

/-- The literal fixed source region has exactly the full closed radius-Q shell as image. -/
theorem patchReadoutReferenceAtScale_region_image :
    letI := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    letI := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
    (fun x : F.PatchReadoutSource S a ha L => x.val) ''
      (F.patchReadoutReferenceAtScale hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa).collar.region =
      {x : Ambient d | L-Q ≤ dist x F.outerBallCenter ∧ dist x F.outerBallCenter ≤ L} := by
  let := F.patchReadoutSourceChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  let := F.patchReadoutBoundaryChartedSpace hS hne hSI hreach ha haR hL hdepth hcover
  have hdL := F.patchReadout_depth_lt_radius ha hcover
  have hQL : Q < L := by linarith
  ext x
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    dsimp only
    rw [F.patchReadoutReferenceAtScale_collar_val hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa]
    have hp : 0 ≤ L-z.2.val := by linarith [z.2.property.2]
    rw [mem_ofPred_eq,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp,
      SmoothHoledBall.norm_sphere_normal hL ⟨z.1.val.val,z.1.property⟩,mul_one]
    exact ⟨by linarith [z.2.property.2],by linarith [z.2.property.1]⟩
  · intro hx
    have hd : 0 < dist x F.outerBallCenter := by linarith [hx.1]
    let n : RoundBall.Boundary d := ⟨(dist x F.outerBallCenter)⁻¹ • (x-F.outerBallCenter),by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
        ← dist_eq_norm,inv_mul_cancel₀ hd.ne']⟩
    let t : Icc (0 : ℝ) Q := ⟨L-dist x F.outerBallCenter,by constructor <;> linarith [hx.1,hx.2]⟩
    refine ⟨_,⟨(SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction S a ha)
      (w := 2*a/4) (c := F.outerBallCenter) hL n,t),rfl⟩,?_⟩
    dsimp only
    rw [F.patchReadoutReferenceAtScale_collar_radial hS hne hSI hreach ha haR hL hdepth hcover hmargin hQ hQa]
    dsimp only [t,n]
    rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel

end Patch

section CommonScale
variable (i : Fin d) {R a L depth : ℝ}
  (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0 < a) (haR : a ≤ R/4) (hL : 0 < L) (hdepth : 0 ≤ depth)
  (hcover : thickening (2*a) F.image ⊆ ball F.outerBallCenter (L-depth))
  (hmargin : a/256 ≤ depth)

/-- The actual upper readout at precisely the compatible host's tame radius. -/
def smoothedUpperReadoutReferenceCommonScale :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameRelative.Reference
      (F.smoothedUpperReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
      (regularCompatibleTameRadius d a) (F.smoothedUpperReadoutFixed i ha) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)

@[simp] theorem smoothedUpperReadoutReferenceCommonScale_base :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base =
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).restrictScale
        (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le) := rfl

@[simp] theorem smoothedUpperReadoutReferenceCommonScale_completedMap (b : ℝ) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.completedMap b =
      (F.smoothedUpperReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b := rfl

/-- The fixed region is the exact closed shell, including both bounding spheres. -/
theorem smoothedUpperReadoutReferenceCommonScale_region_image :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (fun x : F.SmoothedUpperReadoutSource i a ha L => x.val) ''
      (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.region =
      {x : Ambient d | L-regularCompatibleTameRadius d a ≤ dist x F.outerBallCenter ∧
        dist x F.outerBallCenter ≤ L} := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_region_image (F.isCompact_upperPatch i) (F.upperPatch_nonempty i)
    (F.upperPatch_subset_image i) (F.upperPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)

/-- The full closed common-scale collar is the same original source occurrence. -/
theorem smoothedUpperReadoutReferenceCommonScale_collar_eq
    (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (regularCompatibleTameRadius d a)) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.upperPatch i) a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t) =
      F.upperReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth
        (n,⟨t.val,t.property.1,t.property.2.trans (regularCompatibleTameRadius_le_readoutScale d ha.le)⟩) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.smoothedUpperReadoutReference_collar_eq i htame hΓ ha haR hL hdepth hcover hmargin n
    ⟨t.val,t.property.1,t.property.2.trans (regularCompatibleTameRadius_le_readoutScale d ha.le)⟩

/-- The actual lower readout at precisely the compatible host's tame radius. -/
def smoothedLowerReadoutReferenceCommonScale :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    TameRelative.Reference
      (F.smoothedLowerReadoutImmersion i htame hΓ ha haR hL hdepth hcover).boundary
      (regularCompatibleTameRadius d a) (F.smoothedLowerReadoutFixed i ha) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)

@[simp] theorem smoothedLowerReadoutReferenceCommonScale_base :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base =
      (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).restrictScale
        (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le) := rfl

@[simp] theorem smoothedLowerReadoutReferenceCommonScale_completedMap (b : ℝ) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).base.completedMap b =
      (F.smoothedLowerReadoutPoint i htame hΓ ha haR hL hdepth hcover hmargin).completedMap b := rfl

/-- The fixed region is the exact closed shell, including both bounding spheres. -/
theorem smoothedLowerReadoutReferenceCommonScale_region_image :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (fun x : F.SmoothedLowerReadoutSource i a ha L => x.val) ''
      (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.region =
      {x : Ambient d | L-regularCompatibleTameRadius d a ≤ dist x F.outerBallCenter ∧
        dist x F.outerBallCenter ≤ L} := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_region_image (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i)
    (F.lowerPatch_subset_image i) (F.lowerPatch_hasReach i htame hΓ)
    ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le)

/-- The full closed common-scale collar is the same original source occurrence. -/
theorem smoothedLowerReadoutReferenceCommonScale_collar_eq
    (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (regularCompatibleTameRadius d a)) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    (F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.lowerPatch i) a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t) =
      F.lowerReadoutClosedCollar ha hcover hmargin i htame hΓ haR hL hdepth
        (n,⟨t.val,t.property.1,t.property.2.trans (regularCompatibleTameRadius_le_readoutScale d ha.le)⟩) := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.smoothedLowerReadoutReference_collar_eq i htame hΓ ha haR hL hdepth hcover hmargin n
    ⟨t.val,t.property.1,t.property.2.trans (regularCompatibleTameRadius_le_readoutScale d ha.le)⟩

/-- The actual common-scale reference has the full closed radial formula. -/
theorem smoothedUpperReadoutReferenceCommonScale_collar_radial
    (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (regularCompatibleTameRadius d a)) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ((F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.upperPatch i) a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t)).val =
      F.outerBallCenter+(L-t.val) • n.val := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_collar_radial
    (F.isCompact_upperPatch i) (F.upperPatch_nonempty i) (F.upperPatch_subset_image i)
    (F.upperPatch_hasReach i htame hΓ) ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le) n t

/-- The actual common-scale reference has the full closed radial formula. -/
theorem smoothedLowerReadoutReferenceCommonScale_collar_radial
    (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (regularCompatibleTameRadius d a)) :
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    ((F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
      (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.lowerPatch i) a ha)
        (w := 2*a/4) (c := F.outerBallCenter) hL n,t)).val =
      F.outerBallCenter+(L-t.val) • n.val := by
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.patchReadoutReferenceAtScale_collar_radial
    (F.isCompact_lowerPatch i) (F.lowerPatch_nonempty i) (F.lowerPatch_subset_image i)
    (F.lowerPatch_hasReach i htame hΓ) ha haR hL hdepth hcover hmargin
    (regularCompatibleTameRadius_pos d ha) (regularCompatibleTameRadius_le_readoutScale d ha.le) n t

/-- Upper and lower closed common-scale collars agree as source occurrences
in the original double, retaining the complete endpoint at the common radius. -/
theorem smoothedReadoutReferenceCommonScale_collars_intoDouble_eq
    (n : RoundBall.Boundary d) (t : Icc (0 : ℝ) (regularCompatibleTameRadius d a)) :
    letI := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
    letI := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
    F.smoothedUpperReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover
      ((F.smoothedUpperReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
        (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.upperPatch i) a ha)
          (w := 2*a/4) (c := F.outerBallCenter) hL n,t)) =
    F.smoothedLowerReadoutIntoDouble i htame hΓ ha haR hL hdepth hcover
      ((F.smoothedLowerReadoutReferenceCommonScale i htame hΓ ha haR hL hdepth hcover hmargin).collar.map
        (SmoothHoledBall.outerBoundaryParameter (g := patchReadoutFunction (F.lowerPatch i) a ha)
          (w := 2*a/4) (c := F.outerBallCenter) hL n,t)) := by
  let := F.smoothedUpperReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedUpperReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutSourceChartedSpace i htame hΓ ha haR hL hdepth hcover
  let := F.smoothedLowerReadoutBoundaryChartedSpace i htame hΓ ha haR hL hdepth hcover
  exact F.smoothedReadoutReference_collars_intoDouble_eq i htame hΓ ha haR hL hdepth hcover hmargin n
    ⟨t.val,t.property.1,t.property.2.trans (regularCompatibleTameRadius_le_readoutScale d ha.le)⟩

end CommonScale
end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.regularCompatibleTameRadius_le_readoutScale,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale_base,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale_completedMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale_collar_radial,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale_collar_val,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchReadoutReferenceAtScale_region_image,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_base,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_base,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_completedMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_completedMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_region_image,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_region_image,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_collar_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_collar_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedUpperReadoutReferenceCommonScale_collar_radial,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedLowerReadoutReferenceCommonScale_collar_radial,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothedReadoutReferenceCommonScale_collars_intoDouble_eq] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
