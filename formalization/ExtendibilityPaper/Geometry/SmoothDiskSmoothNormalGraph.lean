import ExtendibilityPaper.Geometry.SmoothDiskSmoothOuterMotion
import ExtendibilityPaper.Geometry.SmoothNormalGraphFiber
import ExtendibilityPaper.Geometry.SmoothNormalReparametrizationInverse

/-!
# Actual ambient smooth motions to variable normal graphs

A smooth height on the actual boundary, of absolute size at most R/4, is
implemented by the concrete mollified scalar normal shift. Both ambient
directions are smooth and agree with the identity outside the closed 5R/8
boundary tube. Postcomposition supplies a genuine smooth disk embedding
with exactly the prescribed boundary graph. No curvature or reach bound is
asserted for the deformed disk.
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
variable (h : RoundBall.Boundary d → ℝ)
  (hh : ContMDiff (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ h) (hbound : ∀ x, |h x| ≤ R/4)

omit [NeZero d] in
include hbound in
private theorem graph_scalar_abs_lt_iff (x : RoundBall.Boundary d) (t : ℝ) :
    |SmoothNormalReparametrization.reparametrize (half_pos hR) (h x) t| < R ↔ |t| < R :=
  SmoothNormalReparametrization.abs_reparametrize_lt_iff_of_support_le
    (half_pos hR) (h x) (by linarith [hbound x]) (by linarith : 5*(R/2)/4 ≤ R) t

/-- The actual variable-height fiber motion, conjugated by the original outward tube. -/
def smoothNormalGraphTubeMotion : thickening R (range F.boundaryMap) ≃ₜ
    thickening R (range F.boundaryMap) :=
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  e.symm.trans ((SmoothNormalReparametrization.graphFiberHomeomorph (half_pos hR) h hh.continuous
    (fun x => by linarith [hbound x]) R (by linarith)).trans e)

theorem smoothNormalGraphTubeMotion_apply (z : thickening R (range F.boundaryMap)) :
    (F.smoothNormalGraphTubeMotion normal hR hTube h hh hbound z).val =
      let p := (F.outwardTubeProductHomeomorph normal hR hTube).symm z
      F.normalRay (F.outwardNormal normal hR hTube) p.1
        (SmoothNormalReparametrization.reparametrize (half_pos hR) (h p.1) p.2.val) := rfl

theorem smoothNormalGraphTubeMotion_fixed (z : thickening R (range F.boundaryMap))
    (hz : z.val ∉ cthickening (5*R/8) (range F.boundaryMap)) :
    F.smoothNormalGraphTubeMotion normal hR hTube h hh hbound z = z := by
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
  rw [F.smoothNormalGraphTubeMotion_apply]
  change F.normalRay (F.outwardNormal normal hR hTube) p.1
    (SmoothNormalReparametrization.reparametrize (half_pos hR) (h p.1) p.2.val) = _
  rw [SmoothNormalReparametrization.reparametrize_eq_self (half_pos hR) (h p.1) (by linarith)]
  exact he

/-- The actual ambient homeomorphism, obtained by the identity extension. -/
def smoothNormalGraphMotion : Ambient d ≃ₜ Ambient d :=
  NormalGraph.extendByIdentityHomeomorph isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _)
    (F.smoothNormalGraphTubeMotion normal hR hTube h hh hbound)
    (F.smoothNormalGraphTubeMotion_fixed normal hR hTube h hh hbound)

theorem smoothNormalGraphMotion_apply_mem {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.smoothNormalGraphMotion normal hR hTube h hh hbound z =
      (F.smoothNormalGraphTubeMotion normal hR hTube h hh hbound ⟨z,hz⟩).val :=
  NormalGraph.extendByIdentityHomeomorph_apply_mem _ _ _ _ _ hz

theorem smoothNormalGraphMotion_fixed {z : Ambient d}
    (hz : z ∉ cthickening (5*R/8) (range F.boundaryMap)) :
    F.smoothNormalGraphMotion normal hR hTube h hh hbound z = z := by
  by_cases hzR : z ∈ thickening R (range F.boundaryMap)
  · rw [F.smoothNormalGraphMotion_apply_mem normal hR hTube h hh hbound hzR,
      F.smoothNormalGraphTubeMotion_fixed normal hR hTube h hh hbound ⟨z,hzR⟩ hz]
  · exact NormalGraph.extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ hzR

theorem smoothNormalGraphMotion_symm_fixed {z : Ambient d}
    (hz : z ∉ cthickening (5*R/8) (range F.boundaryMap)) :
    (F.smoothNormalGraphMotion normal hR hTube h hh hbound).symm z = z := by
  apply (F.smoothNormalGraphMotion normal hR hTube h hh hbound).injective
  rw [Homeomorph.apply_symm_apply,F.smoothNormalGraphMotion_fixed normal hR hTube h hh hbound hz]

theorem smoothNormalGraphMotion_apply_normalRay (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    F.smoothNormalGraphMotion normal hR hTube h hh hbound
      (F.normalRay (F.outwardNormal normal hR hTube) x t) =
      F.normalRay (F.outwardNormal normal hR hTube) x
        (SmoothNormalReparametrization.reparametrize (half_pos hR) (h x) t) := by
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  let p : RoundBall.Boundary d × Ioo (-R) R := (x,⟨t,abs_lt.mp ht⟩)
  have hp : (e p).val = F.normalRay (F.outwardNormal normal hR hTube) x t := rfl
  rw [← hp,F.smoothNormalGraphMotion_apply_mem normal hR hTube h hh hbound (e p).property,
    F.smoothNormalGraphTubeMotion_apply]
  change F.normalRay (F.outwardNormal normal hR hTube) (e.symm (e p)).1
    (SmoothNormalReparametrization.reparametrize (half_pos hR)
      (h (e.symm (e p)).1) (e.symm (e p)).2.val) = _
  rw [e.symm_apply_apply]

theorem smoothNormalGraphMotion_symm_apply_normalRay (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    (F.smoothNormalGraphMotion normal hR hTube h hh hbound).symm
      (F.normalRay (F.outwardNormal normal hR hTube) x t) =
      F.normalRay (F.outwardNormal normal hR hTube) x
        ((SmoothNormalReparametrization.homeomorph (half_pos hR) (h x)
          (by linarith [hbound x])).symm t) := by
  let e := SmoothNormalReparametrization.homeomorph (half_pos hR) (h x)
    (by linarith [hbound x])
  have hs : |e.symm t| < R := by
    apply (graph_scalar_abs_lt_iff hR h hbound x _).mp
    change |e (e.symm t)| < R
    rwa [Homeomorph.apply_symm_apply]
  apply (F.smoothNormalGraphMotion normal hR hTube h hh hbound).injective
  rw [Homeomorph.apply_symm_apply,
    F.smoothNormalGraphMotion_apply_normalRay normal hR hTube h hh hbound x _ hs]
  exact congrArg (F.normalRay (F.outwardNormal normal hR hTube) x) (e.apply_symm_apply t).symm

private theorem graph_height_abs_lt {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    |F.signedNormalHeight (F.outwardNormal normal hR hTube)
      (F.outwardNormal_normalTube_injOn normal hR hTube) z| < R := by
  rw [F.signedNormalHeight_eq_coordinate _ _ hz]
  exact abs_lt.mpr (F.toImmersedRegion.normalTubeCoordinates _ _ ⟨z,hz⟩).property.2

/-- The forward formula uses the actual smooth foot and signed height. -/
theorem smoothNormalGraphMotion_formula {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.smoothNormalGraphMotion normal hR hTube h hh hbound z =
      let ν := F.outwardNormal normal hR hTube
      let hi := F.outwardNormal_normalTube_injOn normal hR hTube
      let x := F.normalSourceFoot ν hi z
      F.normalRay ν x (SmoothNormalReparametrization.reparametrize (half_pos hR)
        (h x) (F.signedNormalHeight ν hi z)) := by
  have he := F.normalSourceFoot_signedHeight_reconstruct (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube) hz
  exact (congrArg (F.smoothNormalGraphMotion normal hR hTube h hh hbound) he.symm).trans
    (F.smoothNormalGraphMotion_apply_normalRay normal hR hTube h hh hbound _ _
      (F.graph_height_abs_lt normal hR hTube hz))

/-- The exact inverse scalar formula retains the same source foot. -/
theorem smoothNormalGraphMotion_symm_formula {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    (F.smoothNormalGraphMotion normal hR hTube h hh hbound).symm z =
      let ν := F.outwardNormal normal hR hTube
      let hi := F.outwardNormal_normalTube_injOn normal hR hTube
      let x := F.normalSourceFoot ν hi z
      F.normalRay ν x ((SmoothNormalReparametrization.homeomorph (half_pos hR)
        (h x) (by linarith [hbound x])).symm (F.signedNormalHeight ν hi z)) := by
  have he := F.normalSourceFoot_signedHeight_reconstruct (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube) hz
  exact (congrArg (F.smoothNormalGraphMotion normal hR hTube h hh hbound).symm he.symm).trans
    (F.smoothNormalGraphMotion_symm_apply_normalRay normal hR hTube h hh hbound _ _
      (F.graph_height_abs_lt normal hR hTube hz))

variable (hc : F.toImmersedRegion.CurvatureBound normal R)

include hc hh in
private theorem contDiffAt_graph_ray_formula {g : ℝ × ℝ → ℝ}
    {z : Ambient d} (hz : z ∈ thickening R (range F.boundaryMap))
    (hg : ContDiffAt ℝ ∞ g
      (h (F.normalSourceFoot (F.outwardNormal normal hR hTube)
        (F.outwardNormal_normalTube_injOn normal hR hTube) z),
      F.signedNormalHeight (F.outwardNormal normal hR hTube)
        (F.outwardNormal_normalTube_injOn normal hR hTube) z)) :
    ContDiffAt ℝ ∞ (fun y =>
      let ν := F.outwardNormal normal hR hTube
      let hi := F.outwardNormal_normalTube_injOn normal hR hTube
      let x := F.normalSourceFoot ν hi y
      F.normalRay ν x (g (h x,F.signedNormalHeight ν hi y))) z := by
  let ν := F.outwardNormal normal hR hTube
  have hcν := F.outwardNormal_curvatureBound normal hR hTube hc
  have hf := F.contMDiffAt_normalSourceFoot ν
    (F.outwardNormal_normalTube_injOn normal hR hTube) hcν hz
  have ht := F.contDiffAt_signedNormalHeight ν
    (F.outwardNormal_normalTube_injOn normal hR hTube) hcν hz
  have hbase := (F.boundaryMap.contMDiff.contMDiffAt.comp z hf).contDiffAt
  have hnormal := (ν.map.contMDiff.contMDiffAt.comp z hf).contDiffAt
  have hheight := (hh.contMDiffAt.comp z hf).contDiffAt
  exact hbase.add ((hg.comp z (hheight.prodMk ht)).smul hnormal)

include hc in
theorem contDiff_smoothNormalGraphMotion :
    ContDiff ℝ ∞ (F.smoothNormalGraphMotion normal hR hTube h hh hbound) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · apply (F.contDiffAt_graph_ray_formula normal hR hTube h hh hc hz
      (SmoothNormalReparametrization.contDiff_reparametrize (half_pos hR)).contDiffAt).congr_of_eventuallyEq
    filter_upwards [isOpen_thickening.mem_nhds hz] with y hy
    exact F.smoothNormalGraphMotion_formula normal hR hTube h hh hbound hy
  · have hzK : z ∉ cthickening (5*R/8) (range F.boundaryMap) :=
      fun hz' => hz (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _ hz')
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hzK] with y hy
    exact F.smoothNormalGraphMotion_fixed normal hR hTube h hh hbound hy

/-- Along the actual outward normal tube, membership in the deformed closed
region is exactly the prescribed height inequality. -/
theorem normalRay_mem_smoothNormalGraphMotion_image_iff (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    F.normalRay (F.outwardNormal normal hR hTube) x t ∈
      F.smoothNormalGraphMotion normal hR hTube h hh hbound '' F.image ↔ t ≤ h x := by
  let e := SmoothNormalReparametrization.homeomorph (half_pos hR) (h x)
    (by linarith [hbound x])
  have hs : |e.symm t| < R := by
    apply (graph_scalar_abs_lt_iff hR h hbound x _).mp
    change |e (e.symm t)| < R
    rwa [Homeomorph.apply_symm_apply]
  rw [Homeomorph.image_eq_preimage_symm,mem_preimage,
    F.smoothNormalGraphMotion_symm_apply_normalRay normal hR hTube h hh hbound x t ht,
    F.outwardNormal_mem_image_iff normal hR hTube x hs]
  have hh' := SmoothNormalReparametrization.reparametrize_le_height_iff
    (half_pos hR) (h x) (by linarith [hbound x]) (e.symm t)
  change e (e.symm t) ≤ h x ↔ e.symm t ≤ 0 at hh'
  rw [e.apply_symm_apply] at hh'
  exact hh'.symm

include hc in
theorem contDiff_smoothNormalGraphMotion_symm :
    ContDiff ℝ ∞ (F.smoothNormalGraphMotion normal hR hTube h hh hbound).symm := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · let ν := F.outwardNormal normal hR hTube
    let hi := F.outwardNormal_normalTube_injOn normal hR hTube
    have hg : ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => SmoothNormalReparametrization.inverse (half_pos hR) p.1 p.2)
        (h (F.normalSourceFoot ν hi z), F.signedNormalHeight ν hi z) :=
      SmoothNormalReparametrization.contDiffAt_inverse (half_pos hR)
        (by dsimp; linarith [hbound (F.normalSourceFoot ν hi z)])
    apply (F.contDiffAt_graph_ray_formula normal hR hTube h hh hc hz hg).congr_of_eventuallyEq
    filter_upwards [isOpen_thickening.mem_nhds hz] with y hy
    rw [F.smoothNormalGraphMotion_symm_formula normal hR hTube h hh hbound hy]
    dsimp only
    exact congrArg (F.normalRay ν (F.normalSourceFoot ν hi y))
      (SmoothNormalReparametrization.inverse_eq_homeomorph (half_pos hR)
        (h (F.normalSourceFoot ν hi y))
        (by linarith [hbound (F.normalSourceFoot ν hi y)])
        (F.signedNormalHeight ν hi y)).symm
  · have hzK : z ∉ cthickening (5*R/8) (range F.boundaryMap) :=
      fun hz' => hz (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _ hz')
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hzK] with y hy
    exact F.smoothNormalGraphMotion_symm_fixed normal hR hTube h hh hbound hy

/-- The variable normal graph is produced by this actual ambient C∞ diffeomorphism. -/
def smoothNormalGraphDiffeomorph :
    Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞ where
  toEquiv := (F.smoothNormalGraphMotion normal hR hTube h hh hbound).toEquiv
  contMDiff_toFun := (F.contDiff_smoothNormalGraphMotion normal hR hTube h hh hbound hc).contMDiff
  contMDiff_invFun := (F.contDiff_smoothNormalGraphMotion_symm normal hR hTube h hh hbound hc).contMDiff

@[simp] theorem smoothNormalGraphDiffeomorph_apply (z : Ambient d) :
    F.smoothNormalGraphDiffeomorph normal hR hTube h hh hbound hc z =
      F.smoothNormalGraphMotion normal hR hTube h hh hbound z := rfl

/-- The source is the original genuine smooth closed ball, postcomposed with
an actual ambient diffeomorphism. No new embedding certificate is assumed. -/
def smoothNormalGraphDisk : SmoothDiskEmbedding d :=
  F.postcompose (F.smoothNormalGraphDiffeomorph normal hR hTube h hh hbound hc)

@[simp] theorem smoothNormalGraphDisk_map (x : RoundBall.Source d) :
    (F.smoothNormalGraphDisk normal hR hTube h hh hbound hc).map x =
      F.smoothNormalGraphMotion normal hR hTube h hh hbound (F.map x) := rfl

theorem smoothNormalGraphDisk_image :
    (F.smoothNormalGraphDisk normal hR hTube h hh hbound hc).image =
      F.smoothNormalGraphMotion normal hR hTube h hh hbound '' F.image :=
  F.postcompose_image _

/-- The prescribed variable-height normal graph is literally the new boundary. -/
theorem smoothNormalGraphDisk_boundaryMap (x : RoundBall.Boundary d) :
    (F.smoothNormalGraphDisk normal hR hTube h hh hbound hc).boundaryMap x =
      F.boundaryMap x + h x • (F.outwardNormal normal hR hTube).map x := by
  change F.smoothNormalGraphMotion normal hR hTube h hh hbound (F.boundaryMap x) = _
  rw [← F.normalRay_zero (F.outwardNormal normal hR hTube) x,
    F.smoothNormalGraphMotion_apply_normalRay normal hR hTube h hh hbound x 0 (by simpa using hR),
    SmoothNormalReparametrization.reparametrize_zero]
  rw [F.normalRay_zero]
  rfl

theorem normalRay_mem_smoothNormalGraphDisk_iff (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    F.normalRay (F.outwardNormal normal hR hTube) x t ∈
      (F.smoothNormalGraphDisk normal hR hTube h hh hbound hc).image ↔ t ≤ h x := by
  rw [F.smoothNormalGraphDisk_image normal hR hTube h hh hbound hc]
  exact F.normalRay_mem_smoothNormalGraphMotion_image_iff normal hR hTube h hh hbound x t ht

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphTubeMotion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphTubeMotion_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphTubeMotion_fixed,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion_apply_mem,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion_fixed,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion_symm_fixed,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion_apply_normalRay,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion_symm_apply_normalRay,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion_formula,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphMotion_symm_formula,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_smoothNormalGraphMotion,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_mem_smoothNormalGraphMotion_image_iff,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_smoothNormalGraphMotion_symm,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphDiffeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphDiffeomorph_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphDisk,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphDisk_map,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphDisk_image,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothNormalGraphDisk_boundaryMap,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.normalRay_mem_smoothNormalGraphDisk_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
