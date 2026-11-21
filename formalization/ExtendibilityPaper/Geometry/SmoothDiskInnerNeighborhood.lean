import ExtendibilityPaper.Geometry.SmoothDiskSmoothOuterMotion
import ExtendibilityPaper.Geometry.SmoothDiskRecipe

/-!
# The actual inward core of an embedded disk

The complement of the open boundary neighborhood inside the physical disk
is an actual closed ball. The homeomorphism is a negative normal-height
motion and exists for every depth strictly below the proved tube radius.
At depths at most one quarter of that radius it also has a genuine smooth
disk parametrization.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- The literal closed inward core, retaining points at exactly the given depth. -/
def innerCore (a : ℝ) : Set (Ambient d) :=
  F.image \ thickening a (frontier F.image)

theorem innerCore_eq_interior_sdiff {a : ℝ} (ha : 0 < a) :
    F.innerCore a = interior F.image \ thickening a (range F.boundaryMap) := by
  rw [F.boundaryMap_range_eq_frontier]
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    refine ⟨?_,hn⟩
    by_contra hi
    have hf : z ∈ frontier F.image := by
      rw [frontier, F.isCompact_image.isClosed.closure_eq]
      exact ⟨hz,hi⟩
    exact hn (self_subset_thickening ha _ hf)
  · rintro ⟨hz,hn⟩
    exact ⟨interior_subset hz,hn⟩

theorem configuration_C_eq_innerCore (i : Fin d) {a : ℝ} (ha : 0 < a) :
    (F.configuration i a).C = F.innerCore a := by
  rw [F.configuration_C, F.innerCore_eq_interior_sdiff ha]

variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

theorem normalRay_mem_innerCore_iff {a : ℝ} (ha : 0 < a)
    (x : RoundBall.Boundary d) (t : ℝ) (ht : |t| < R) :
    F.normalRay (F.outwardNormal normal hR hTube) x t ∈ F.innerCore a ↔ t ≤ -a := by
  change (_ ∈ F.image ∧ _ ∉ thickening a (frontier F.image)) ↔ _
  rw [F.outwardNormal_mem_image_iff normal hR hTube x ht,
    ← F.boundaryMap_range_eq_frontier,
    mem_thickening_iff_infDist_lt (show (range F.boundaryMap).Nonempty from ⟨_,x,rfl⟩)]
  have hd := F.toImmersedRegion.normalTube_infDist (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube) x t ht
  change infDist (F.normalRay (F.outwardNormal normal hR hTube) x t)
    (range F.boundaryMap) = |t| at hd
  rw [hd,not_lt]
  constructor
  · rintro ⟨ht0,hat⟩
    rw [abs_of_nonpos ht0] at hat
    linarith
  · intro hta
    have ht0 : t ≤ 0 := by linarith
    exact ⟨ht0,by rw [abs_of_nonpos ht0]; linarith⟩

section Band
variable {b a : ℝ} (hb : 0 < b) (hbR : b < R) (ha : 0 < a) (hab : |-a| < b)

include ha in
/-- The negative tent motion has exactly the inward core as the image of K. -/
theorem inwardBandMotion_mem_innerCore_iff (z : Ambient d) :
    F.outwardBandMotion normal hR hTube hb hbR hab z ∈ F.innerCore a ↔ z ∈ F.image := by
  by_cases hzR : z ∈ thickening R (range F.boundaryMap)
  · let e := F.outwardTubeProductHomeomorph normal hR hTube
    let p := e.symm ⟨z,hzR⟩
    let q := NormalGraph.fiberHomeomorph hb (by linarith : -R ≤ -b) hbR.le
      (fun _ : RoundBall.Boundary d => -a) continuous_const (fun _ => hab) p
    have hpz : F.normalRay (F.outwardNormal normal hR hTube) p.1 p.2.val = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z,hzR⟩)
    have hH : F.outwardBandMotion normal hR hTube hb hbR hab z =
        F.normalRay (F.outwardNormal normal hR hTube) p.1 q.2.val := by
      rw [F.outwardBandMotion_apply_mem normal hR hTube hb hbR hab hzR,
        F.outwardTubeMotion_apply]
      rfl
    have hK : z ∈ F.image ↔ p.2.val ≤ 0 := by
      rw [← hpz]
      exact F.outwardNormal_mem_image_iff normal hR hTube p.1 (abs_lt.mpr p.2.property)
    rw [hH,F.normalRay_mem_innerCore_iff normal hR hTube ha p.1 q.2.val
      (abs_lt.mpr q.2.property),hK]
    exact NormalGraphReparametrization.reparametrize_le_height_iff hb hab p.2.val
  · have hzB : z ∉ cthickening b (range F.boundaryMap) :=
      fun h => hzR (cthickening_subset_thickening' hR hbR _ h)
    rw [F.outwardBandMotion_fixed normal hR hTube hb hbR hab hzB]
    have haR : a < R := by
      rw [abs_neg,abs_of_pos ha] at hab
      exact hab.trans hbR
    have hn : z ∉ thickening a (frontier F.image) := by
      rw [← F.boundaryMap_range_eq_frontier]
      exact fun h => hzR (thickening_mono haR.le _ h)
    exact and_iff_left hn

include ha in
theorem inwardBandMotion_image :
    F.outwardBandMotion normal hR hTube hb hbR hab '' F.image = F.innerCore a := by
  let H := F.outwardBandMotion normal hR hTube hb hbR hab
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.inwardBandMotion_mem_innerCore_iff normal hR hTube hb hbR ha hab x).mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (F.inwardBandMotion_mem_innerCore_iff normal hR hTube hb hbR ha hab (H.symm z)).mp
    change H (H.symm z) ∈ F.innerCore a
    rwa [H.apply_symm_apply]
end Band

/-- A concrete ambient homeomorphism onto the exact inward core. -/
def innerNeighborhoodMotion {a : ℝ} (ha : 0 < a) (haR : a < R) : Ambient d ≃ₜ Ambient d :=
  F.outwardBandMotion normal hR hTube
    (show 0 < (a+R)/2 by linarith) (show (a+R)/2 < R by linarith)
    (show |-a| < (a+R)/2 by rw [abs_neg,abs_of_pos ha]; linarith)

theorem innerNeighborhoodMotion_image {a : ℝ} (ha : 0 < a) (haR : a < R) :
    F.innerNeighborhoodMotion normal hR hTube ha haR '' F.image = F.innerCore a :=
  F.inwardBandMotion_image normal hR hTube _ _ ha _

/-- The manuscript's actual closed C region has closed-ball topology at every
positive depth below the normal-tube radius. -/
def innerNeighborhoodBallHomeomorph {a : ℝ} (ha : 0 < a) (haR : a < R) :
    RoundBall.Source d ≃ₜ F.innerCore a :=
  F.imageHomeomorph.trans (((F.innerNeighborhoodMotion normal hR hTube ha haR).image F.image).trans
    (Homeomorph.setCongr (F.innerNeighborhoodMotion_image normal hR hTube ha haR)))

@[simp] theorem innerNeighborhoodBallHomeomorph_apply {a : ℝ} (ha : 0 < a) (haR : a < R)
    (x : RoundBall.Source d) :
    (F.innerNeighborhoodBallHomeomorph normal hR hTube ha haR x).val =
      F.innerNeighborhoodMotion normal hR hTube ha haR (F.map x) := rfl

/-- Exact frontend for the C field of the literal four-region recipe. -/
def configurationCBallHomeomorph (i : Fin d) {a : ℝ} (ha : 0 < a) (haR : a < R) :
    RoundBall.Source d ≃ₜ (F.configuration i a).C :=
  (F.innerNeighborhoodBallHomeomorph normal hR hTube ha haR).trans
    (Homeomorph.setCongr (F.configuration_C_eq_innerCore i ha).symm)


section Smooth
variable {a : ℝ} (ha : 0 < a) (haR : a ≤ R/4)

include ha haR in
private theorem neg_depth_bound : |-a| ≤ R/4 := by
  rwa [abs_neg,abs_of_pos ha]

/-- The smooth negative motion has the same exact inward-core image. -/
theorem smoothInwardMotion_mem_innerCore_iff (z : Ambient d) :
    F.smoothOutwardMotion normal hR hTube (-a) (neg_depth_bound ha haR) z ∈ F.innerCore a ↔
      z ∈ F.image := by
  let hab := neg_depth_bound ha haR
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · let e := F.outwardTubeProductHomeomorph normal hR hTube
    let p := e.symm ⟨z,hz⟩
    have hpz : F.normalRay (F.outwardNormal normal hR hTube) p.1 p.2.val = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
    have hshift : |outwardScalarMotion hR (-a) hab p.2.val| < R :=
      (SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le
        (half_pos hR) (-a) (by linarith [neg_depth_bound ha haR])
        (by linarith : 5*(R/2)/4 ≤ R) p.2.val).mpr (abs_lt.mpr p.2.property)
    have hH : F.smoothOutwardMotion normal hR hTube (-a) hab z =
        F.normalRay (F.outwardNormal normal hR hTube) p.1
          (outwardScalarMotion hR (-a) hab p.2.val) := by
      rw [F.smoothOutwardMotion_apply_mem normal hR hTube (-a) hab hz,
        F.smoothOutwardTubeMotion_apply]
    have hK : z ∈ F.image ↔ p.2.val ≤ 0 := by
      rw [← hpz]
      exact F.outwardNormal_mem_image_iff normal hR hTube p.1 (abs_lt.mpr p.2.property)
    rw [hH,F.normalRay_mem_innerCore_iff normal hR hTube ha p.1 _ hshift,
      hK,outwardScalarMotion_apply]
    exact SmoothNormalReparametrization.reparametrize_le_height_iff
      (half_pos hR) (-a) (by linarith [neg_depth_bound ha haR]) _
  · have hzB : z ∉ cthickening (5*R/8) (range F.boundaryMap) :=
      fun h => hz (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _ h)
    rw [F.smoothOutwardMotion_fixed normal hR hTube (-a) hab hzB]
    have hn : z ∉ thickening a (frontier F.image) := by
      rw [← F.boundaryMap_range_eq_frontier]
      exact fun h => hz (thickening_mono (by linarith : a ≤ R) _ h)
    exact and_iff_left hn

theorem smoothInwardMotion_image :
    F.smoothOutwardMotion normal hR hTube (-a) (neg_depth_bound ha haR) '' F.image =
      F.innerCore a := by
  let H := F.smoothOutwardMotion normal hR hTube (-a) (neg_depth_bound ha haR)
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.smoothInwardMotion_mem_innerCore_iff normal hR hTube ha haR x).mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (F.smoothInwardMotion_mem_innerCore_iff normal hR hTube ha haR (H.symm z)).mp
    change H (H.symm z) ∈ F.innerCore a
    rwa [H.apply_symm_apply]

variable (hc : F.toImmersedRegion.CurvatureBound normal R)

/-- A genuine smooth disk parametrizing precisely the closed inward core. -/
def smoothInnerDisk : SmoothDiskEmbedding d :=
  F.smoothOuterDisk normal hR hTube (-a) (neg_depth_bound ha haR) hc

@[simp] theorem smoothInnerDisk_map (x : RoundBall.Source d) :
    (F.smoothInnerDisk normal hR hTube ha haR hc).map x =
      F.smoothOutwardMotion normal hR hTube (-a) (neg_depth_bound ha haR) (F.map x) := rfl

theorem smoothInnerDisk_image :
    (F.smoothInnerDisk normal hR hTube ha haR hc).image = F.innerCore a := by
  rw [smoothInnerDisk,smoothOuterDisk,postcompose_image]
  exact F.smoothInwardMotion_image normal hR hTube ha haR

theorem smoothInnerDisk_image_configuration (i : Fin d) :
    (F.smoothInnerDisk normal hR hTube ha haR hc).image = (F.configuration i a).C := by
  rw [F.smoothInnerDisk_image normal hR hTube ha haR hc,F.configuration_C_eq_innerCore i ha]

theorem smoothInnerDisk_boundaryMap (x : RoundBall.Boundary d) :
    (F.smoothInnerDisk normal hR hTube ha haR hc).boundaryMap x =
      F.boundaryMap x - a • (F.outwardNormal normal hR hTube).map x := by
  rw [smoothInnerDisk,F.smoothOuterDisk_boundaryMap,neg_smul,sub_eq_add_neg]
end Smooth

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.innerCore_eq_interior_sdiff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_C_eq_innerCore,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_mem_innerCore_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inwardBandMotion_mem_innerCore_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inwardBandMotion_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.innerNeighborhoodMotion_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.innerNeighborhoodBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configurationCBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInwardMotion_mem_innerCore_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInwardMotion_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInnerDisk,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInnerDisk_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInnerDisk_image_configuration,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInnerDisk_boundaryMap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
