import ExtendibilityPaper.Geometry.SmoothDiskOuterNeighborhood
import ExtendibilityPaper.Geometry.SmoothDiskNormalFootRegularity
import ExtendibilityPaper.Geometry.SmoothNormalReparametrization
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph

/-!
# Smooth ambient motions onto the actual outer neighborhood of a disk

The concrete scalar mollified-tent diffeomorphism acts in the actual outward
normal tube and is extended by the identity. Both ambient directions are
proved smooth. The resulting raw smooth disk parametrizes the literal closed
metric buffer, rather than a chosen topologically equivalent replacement.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (a : ℝ) (ha : |a| ≤ R/4)

def outwardScalarMotion : ℝ ≃ₜ ℝ :=
  SmoothNormalReparametrization.homeomorph (half_pos hR) a (by linarith)

@[simp] theorem outwardScalarMotion_apply (t : ℝ) : outwardScalarMotion hR a ha t =
    SmoothNormalReparametrization.reparametrize (half_pos hR) a t := rfl

private theorem outwardScalarMotion_abs_lt_iff (t : ℝ) :
    |outwardScalarMotion hR a ha t| < R ↔ |t| < R :=
  SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le
    (half_pos hR) a (by linarith) (by linarith : 5*(R/2)/4 ≤ R) t

private def scalarStripMotion : Ioo (-R) R ≃ₜ Ioo (-R) R := by
  have hf : ∀ t : Ioo (-R) R, outwardScalarMotion hR a ha t.val ∈ Ioo (-R) R := by
    intro t
    exact abs_lt.mp ((outwardScalarMotion_abs_lt_iff hR a ha t.val).mpr (abs_lt.mpr t.property))
  have hi : ∀ t : Ioo (-R) R, (outwardScalarMotion hR a ha).symm t.val ∈ Ioo (-R) R := by
    intro t
    apply abs_lt.mp
    apply (outwardScalarMotion_abs_lt_iff hR a ha _).mp
    rw [Homeomorph.apply_symm_apply]
    exact abs_lt.mpr t.property
  exact {
    toFun := fun t => ⟨outwardScalarMotion hR a ha t.val,hf t⟩
    invFun := fun t => ⟨(outwardScalarMotion hR a ha).symm t.val,hi t⟩
    left_inv := fun t => Subtype.ext ((outwardScalarMotion hR a ha).symm_apply_apply t.val)
    right_inv := fun t => Subtype.ext ((outwardScalarMotion hR a ha).apply_symm_apply t.val)
    continuous_toFun := ((outwardScalarMotion hR a ha).continuous.comp continuous_subtype_val).subtype_mk hf
    continuous_invFun := ((outwardScalarMotion hR a ha).symm.continuous.comp continuous_subtype_val).subtype_mk hi }

/-- The actual smooth scalar motion in the original outward normal tube. -/
def smoothOutwardTubeMotion : thickening R (range F.boundaryMap) ≃ₜ
    thickening R (range F.boundaryMap) :=
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  e.symm.trans (((Homeomorph.refl (RoundBall.Boundary d)).prodCongr
    (scalarStripMotion hR a ha)).trans e)

theorem smoothOutwardTubeMotion_apply (z : thickening R (range F.boundaryMap)) :
    (F.smoothOutwardTubeMotion normal hR hTube a ha z).val =
      let p := (F.outwardTubeProductHomeomorph normal hR hTube).symm z
      F.normalRay (F.outwardNormal normal hR hTube) p.1 (outwardScalarMotion hR a ha p.2.val) := rfl

theorem smoothOutwardTubeMotion_fixed (z : thickening R (range F.boundaryMap))
    (hz : z.val ∉ cthickening (5*R/8) (range F.boundaryMap)) :
    F.smoothOutwardTubeMotion normal hR hTube a ha z = z := by
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  let p := e.symm z
  have he : F.normalRay (F.outwardNormal normal hR hTube) p.1 p.2.val = z.val :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have hp : 5*R/8 ≤ |p.2.val| := by
    by_contra hn
    apply hz
    apply thickening_subset_cthickening
    rw [← he]
    exact mem_thickening_iff.mpr ⟨F.boundaryMap p.1,⟨p.1,rfl⟩,
      (F.toImmersedRegion.normalTube_dist _ _ _).trans_lt (lt_of_not_ge hn)⟩
  apply Subtype.ext
  rw [F.smoothOutwardTubeMotion_apply]
  change F.normalRay (F.outwardNormal normal hR hTube) p.1
    (SmoothNormalReparametrization.reparametrize (half_pos hR) a p.2.val) = _
  rw [SmoothNormalReparametrization.reparametrize_eq_self (half_pos hR) a (by linarith)]
  exact he

/-- The actual ambient homeomorphism is supported in the closed 5R/8 tube. -/
def smoothOutwardMotion : Ambient d ≃ₜ Ambient d :=
  NormalGraph.extendByIdentityHomeomorph isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _)
    (F.smoothOutwardTubeMotion normal hR hTube a ha)
    (F.smoothOutwardTubeMotion_fixed normal hR hTube a ha)

theorem smoothOutwardMotion_apply_mem {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.smoothOutwardMotion normal hR hTube a ha z =
      (F.smoothOutwardTubeMotion normal hR hTube a ha ⟨z,hz⟩).val :=
  NormalGraph.extendByIdentityHomeomorph_apply_mem _ _ _ _ _ hz

theorem smoothOutwardMotion_fixed {z : Ambient d}
    (hz : z ∉ cthickening (5*R/8) (range F.boundaryMap)) :
    F.smoothOutwardMotion normal hR hTube a ha z = z := by
  by_cases hzR : z ∈ thickening R (range F.boundaryMap)
  · rw [F.smoothOutwardMotion_apply_mem normal hR hTube a ha hzR,
      F.smoothOutwardTubeMotion_fixed normal hR hTube a ha ⟨z,hzR⟩ hz]
  · exact NormalGraph.extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ hzR

theorem smoothOutwardMotion_symm_fixed {z : Ambient d}
    (hz : z ∉ cthickening (5*R/8) (range F.boundaryMap)) :
    (F.smoothOutwardMotion normal hR hTube a ha).symm z = z := by
  apply (F.smoothOutwardMotion normal hR hTube a ha).injective
  rw [Homeomorph.apply_symm_apply,F.smoothOutwardMotion_fixed normal hR hTube a ha hz]

theorem smoothOutwardMotion_apply_normalRay (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    F.smoothOutwardMotion normal hR hTube a ha
      (F.normalRay (F.outwardNormal normal hR hTube) x t) =
      F.normalRay (F.outwardNormal normal hR hTube) x (outwardScalarMotion hR a ha t) := by
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  let p : RoundBall.Boundary d × Ioo (-R) R := (x,⟨t,abs_lt.mp ht⟩)
  have hp : (e p).val = F.normalRay (F.outwardNormal normal hR hTube) x t := rfl
  rw [← hp,F.smoothOutwardMotion_apply_mem normal hR hTube a ha (e p).property,
    F.smoothOutwardTubeMotion_apply]
  change F.normalRay (F.outwardNormal normal hR hTube) (e.symm (e p)).1
    (outwardScalarMotion hR a ha (e.symm (e p)).2.val) = _
  rw [e.symm_apply_apply]

theorem smoothOutwardMotion_symm_apply_normalRay (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    (F.smoothOutwardMotion normal hR hTube a ha).symm
      (F.normalRay (F.outwardNormal normal hR hTube) x t) =
      F.normalRay (F.outwardNormal normal hR hTube) x ((outwardScalarMotion hR a ha).symm t) := by
  have hs : |(outwardScalarMotion hR a ha).symm t| < R := by
    apply (outwardScalarMotion_abs_lt_iff hR a ha _).mp
    rwa [Homeomorph.apply_symm_apply]
  apply (F.smoothOutwardMotion normal hR hTube a ha).injective
  rw [Homeomorph.apply_symm_apply,F.smoothOutwardMotion_apply_normalRay normal hR hTube a ha x _ hs,
    Homeomorph.apply_symm_apply]

private theorem height_abs_lt {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    |F.signedNormalHeight (F.outwardNormal normal hR hTube)
      (F.outwardNormal_normalTube_injOn normal hR hTube) z| < R := by
  rw [F.signedNormalHeight_eq_coordinate _ _ hz]
  exact abs_lt.mpr (F.toImmersedRegion.normalTubeCoordinates _ _ ⟨z,hz⟩).property.2

/-- The literal forward formula in the actual smooth source-foot coordinates. -/
theorem smoothOutwardMotion_formula {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.smoothOutwardMotion normal hR hTube a ha z =
      F.normalRay (F.outwardNormal normal hR hTube)
        (F.normalSourceFoot (F.outwardNormal normal hR hTube)
          (F.outwardNormal_normalTube_injOn normal hR hTube) z)
        (outwardScalarMotion hR a ha (F.signedNormalHeight (F.outwardNormal normal hR hTube)
          (F.outwardNormal_normalTube_injOn normal hR hTube) z)) := by
  have he := F.normalSourceFoot_signedHeight_reconstruct (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube) hz
  exact (congrArg (F.smoothOutwardMotion normal hR hTube a ha) he.symm).trans
    (F.smoothOutwardMotion_apply_normalRay normal hR hTube a ha _ _ (F.height_abs_lt normal hR hTube hz))

theorem smoothOutwardMotion_symm_formula {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    (F.smoothOutwardMotion normal hR hTube a ha).symm z =
      F.normalRay (F.outwardNormal normal hR hTube)
        (F.normalSourceFoot (F.outwardNormal normal hR hTube)
          (F.outwardNormal_normalTube_injOn normal hR hTube) z)
        ((outwardScalarMotion hR a ha).symm (F.signedNormalHeight (F.outwardNormal normal hR hTube)
          (F.outwardNormal_normalTube_injOn normal hR hTube) z)) := by
  have he := F.normalSourceFoot_signedHeight_reconstruct (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube) hz
  exact (congrArg (F.smoothOutwardMotion normal hR hTube a ha).symm he.symm).trans
    (F.smoothOutwardMotion_symm_apply_normalRay normal hR hTube a ha _ _ (F.height_abs_lt normal hR hTube hz))

variable (hc : F.toImmersedRegion.CurvatureBound normal R)

include hc in
private theorem contDiffAt_ray_formula {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap)) :
    ContDiffAt ℝ ∞ (fun y => F.normalRay (F.outwardNormal normal hR hTube)
      (F.normalSourceFoot (F.outwardNormal normal hR hTube)
        (F.outwardNormal_normalTube_injOn normal hR hTube) y)
      (g (F.signedNormalHeight (F.outwardNormal normal hR hTube)
        (F.outwardNormal_normalTube_injOn normal hR hTube) y))) z := by
  let ν := F.outwardNormal normal hR hTube
  have hcν := F.outwardNormal_curvatureBound normal hR hTube hc
  have hf := F.contMDiffAt_normalSourceFoot ν
    (F.outwardNormal_normalTube_injOn normal hR hTube) hcν hz
  have ht := F.contDiffAt_signedNormalHeight ν
    (F.outwardNormal_normalTube_injOn normal hR hTube) hcν hz
  have hbase := (F.boundaryMap.contMDiff.contMDiffAt.comp z hf).contDiffAt
  have hnormal := (ν.map.contMDiff.contMDiffAt.comp z hf).contDiffAt
  exact hbase.add ((hg.contDiffAt.comp z ht).smul hnormal)

include hc in
theorem contDiff_smoothOutwardMotion : ContDiff ℝ ∞ (F.smoothOutwardMotion normal hR hTube a ha) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · have hg : ContDiff ℝ ∞ (outwardScalarMotion hR a ha) :=
      SmoothNormalReparametrization.contDiff_reparametrize_height (half_pos hR) a
    apply (F.contDiffAt_ray_formula normal hR hTube hc hg hz).congr_of_eventuallyEq
    filter_upwards [isOpen_thickening.mem_nhds hz] with y hy
    exact F.smoothOutwardMotion_formula normal hR hTube a ha hy
  · have hzK : z ∉ cthickening (5*R/8) (range F.boundaryMap) :=
      fun h => hz (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _ h)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hzK] with y hy
    exact F.smoothOutwardMotion_fixed normal hR hTube a ha hy

include hc in
theorem contDiff_smoothOutwardMotion_symm :
    ContDiff ℝ ∞ (F.smoothOutwardMotion normal hR hTube a ha).symm := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · have hg : ContDiff ℝ ∞ (outwardScalarMotion hR a ha).symm :=
      SmoothNormalReparametrization.contDiff_homeomorph_symm (half_pos hR) a (by linarith)
    apply (F.contDiffAt_ray_formula normal hR hTube hc hg hz).congr_of_eventuallyEq
    filter_upwards [isOpen_thickening.mem_nhds hz] with y hy
    exact F.smoothOutwardMotion_symm_formula normal hR hTube a ha hy
  · have hzK : z ∉ cthickening (5*R/8) (range F.boundaryMap) :=
      fun h => hz (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _ h)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hzK] with y hy
    exact F.smoothOutwardMotion_symm_fixed normal hR hTube a ha hy

/-- The genuine ambient C∞ diffeomorphism, retaining the same actual formula. -/
def smoothOutwardDiffeomorph : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ where
  toEquiv := (F.smoothOutwardMotion normal hR hTube a ha).toEquiv
  contMDiff_toFun := (F.contDiff_smoothOutwardMotion normal hR hTube a ha hc).contMDiff
  contMDiff_invFun := (F.contDiff_smoothOutwardMotion_symm normal hR hTube a ha hc).contMDiff

@[simp] theorem smoothOutwardDiffeomorph_apply (z : Ambient d) :
    F.smoothOutwardDiffeomorph normal hR hTube a ha hc z =
      F.smoothOutwardMotion normal hR hTube a ha z := rfl

private theorem mem_cthickening_whole_iff {s : ℝ} (hs : 0 ≤ s) (z : Ambient d) :
    z ∈ cthickening s F.image ↔ infDist z F.image ≤ s :=
  ENNReal.le_ofReal_iff_toReal_le
    (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) hs

/-- The smooth motion carries exactly the original disk into the actual
closed metric buffer; no replacement neighborhood is introduced. -/
theorem smoothOutwardMotion_mem_cthickening_iff (ha0 : 0 ≤ a) (z : Ambient d) :
    F.smoothOutwardMotion normal hR hTube a ha z ∈ cthickening a F.image ↔ z ∈ F.image := by
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · let e := F.outwardTubeProductHomeomorph normal hR hTube
    let p := e.symm ⟨z,hz⟩
    have hpz : F.normalRay (F.outwardNormal normal hR hTube) p.1 p.2.val = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
    have hshift : |outwardScalarMotion hR a ha p.2.val| < R :=
      (outwardScalarMotion_abs_lt_iff hR a ha _).mpr (abs_lt.mpr p.2.property)
    have hH : F.smoothOutwardMotion normal hR hTube a ha z =
        F.normalRay (F.outwardNormal normal hR hTube) p.1
          (outwardScalarMotion hR a ha p.2.val) := by
      rw [F.smoothOutwardMotion_apply_mem normal hR hTube a ha hz,
        F.smoothOutwardTubeMotion_apply]
    have hK : z ∈ F.image ↔ p.2.val ≤ 0 := by
      rw [← hpz]
      exact F.outwardNormal_mem_image_iff normal hR hTube p.1 (abs_lt.mpr p.2.property)
    rw [hH,F.mem_cthickening_whole_iff ha0,
      F.infDist_image_normalRay normal hR hTube p.1 _ hshift,
      max_le_iff,and_iff_right ha0,hK,outwardScalarMotion_apply]
    exact SmoothNormalReparametrization.reparametrize_le_height_iff (half_pos hR) a (by linarith) _
  · have hzB : z ∉ cthickening (5*R/8) (range F.boundaryMap) :=
      fun h => hz (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _ h)
    rw [F.smoothOutwardMotion_fixed normal hR hTube a ha hzB]
    constructor
    · intro hbuf
      by_contra hzK
      have haR : a < R := by linarith [le_abs_self a]
      have hnear := cthickening_subset_thickening' hR haR F.image hbuf
      rw [thickening_eq_interior_union_frontier F.isCompact_image hR] at hnear
      rcases hnear with hi | hf
      · exact hzK (interior_subset hi)
      · exact hz (by simpa only [F.boundaryMap_range_eq_frontier] using hf)
    · intro hzK
      exact self_subset_cthickening F.image hzK

theorem smoothOutwardMotion_image (ha0 : 0 ≤ a) :
    F.smoothOutwardMotion normal hR hTube a ha '' F.image = cthickening a F.image := by
  let H := F.smoothOutwardMotion normal hR hTube a ha
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.smoothOutwardMotion_mem_cthickening_iff normal hR hTube a ha ha0 x).mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (F.smoothOutwardMotion_mem_cthickening_iff normal hR hTube a ha ha0 (H.symm z)).mp
    change H (H.symm z) ∈ cthickening a F.image
    rwa [H.apply_symm_apply]

/-- A genuine smooth embedding of the original closed parameter disk onto
the full outer neighborhood, including its injective boundary differential. -/
def smoothOuterDisk : SmoothDiskEmbedding d :=
  F.postcompose (F.smoothOutwardDiffeomorph normal hR hTube a ha hc)

@[simp] theorem smoothOuterDisk_map (x : RoundBall.Source d) :
    (F.smoothOuterDisk normal hR hTube a ha hc).map x =
      F.smoothOutwardMotion normal hR hTube a ha (F.map x) := rfl

theorem smoothOuterDisk_image (ha0 : 0 ≤ a) :
    (F.smoothOuterDisk normal hR hTube a ha hc).image = cthickening a F.image := by
  rw [smoothOuterDisk,postcompose_image]
  exact F.smoothOutwardMotion_image normal hR hTube a ha ha0

/-- The new boundary is the exact outward parallel hypersurface at depth a. -/
theorem smoothOuterDisk_boundaryMap (x : RoundBall.Boundary d) :
    (F.smoothOuterDisk normal hR hTube a ha hc).boundaryMap x =
      F.boundaryMap x + a • (F.outwardNormal normal hR hTube).map x := by
  change F.smoothOutwardMotion normal hR hTube a ha (F.boundaryMap x) = _
  rw [← F.normalRay_zero (F.outwardNormal normal hR hTube) x,
    F.smoothOutwardMotion_apply_normalRay normal hR hTube a ha x 0 (by simpa using hR),
    outwardScalarMotion_apply,SmoothNormalReparametrization.reparametrize_zero]
  rw [F.normalRay_zero]
  rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion_apply_normalRay,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion_symm_apply_normalRay,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_smoothOutwardMotion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_smoothOutwardMotion_symm,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardDiffeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion_mem_cthickening_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOuterDisk,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOuterDisk_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOuterDisk_boundaryMap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
