import ExtendibilityPaper.Geometry.SmoothDiskSignedDistance
import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed
import ExtendibilityPaper.Geometry.NormalGraphAmbientHomeomorph

/-!
# Actual outward motions of a raw embedded disk

A scalar normal-height reparametrization is transported through the proved
normal coordinates and extended by the identity. It moves the physical disk
to its genuine closed outer metric neighborhood. This proves ball topology;
the tent motion is only asserted to be a homeomorphism.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- Product form of the actual outward normal-tube homeomorphism. -/
def outwardTubeProductHomeomorph :
    (RoundBall.Boundary d × Ioo (-R) R) ≃ₜ thickening R (range F.boundaryMap) :=
  let e : ↥((univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-R) R) ≃ₜ
      (RoundBall.Boundary d × Ioo (-R) R) :=
    (Homeomorph.Set.prod _ _).trans
      ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))
  e.symm.trans (F.toImmersedRegion.normalTubeHomeomorph
    (F.outwardNormal normal hR hTube)
    (F.outwardNormal_normalTube_injOn normal hR hTube) hR)

@[simp] theorem outwardTubeProductHomeomorph_apply
    (p : RoundBall.Boundary d × Ioo (-R) R) :
    (F.outwardTubeProductHomeomorph normal hR hTube p).val =
      F.normalRay (F.outwardNormal normal hR hTube) p.1 p.2.val := rfl

section Band
variable {b a : ℝ} (hb : 0 < b) (hbR : b < R) (hab : |a| < b)

/-- The constant normal-height shift inside the actual open tube. -/
def outwardTubeMotion : thickening R (range F.boundaryMap) ≃ₜ
    thickening R (range F.boundaryMap) :=
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  e.symm.trans ((NormalGraph.fiberHomeomorph hb (by linarith : -R ≤ -b) hbR.le
    (fun _ : RoundBall.Boundary d => a) continuous_const (fun _ => hab)).trans e)

theorem outwardTubeMotion_apply (z : thickening R (range F.boundaryMap)) :
    (F.outwardTubeMotion normal hR hTube hb hbR hab z).val =
      let p := (F.outwardTubeProductHomeomorph normal hR hTube).symm z
      F.normalRay (F.outwardNormal normal hR hTube) p.1
        (NormalGraphReparametrization.reparametrize b a p.2.val) := rfl

theorem outwardTubeMotion_fixed (z : thickening R (range F.boundaryMap))
    (hz : z.val ∉ cthickening b (range F.boundaryMap)) :
    F.outwardTubeMotion normal hR hTube hb hbR hab z = z := by
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  let p := e.symm z
  have he : F.normalRay (F.outwardNormal normal hR hTube) p.1 p.2.val = z.val :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have hp : b ≤ |p.2.val| := by
    by_contra hn
    apply hz
    apply thickening_subset_cthickening b _
    rw [← he]
    exact mem_thickening_iff.mpr ⟨F.boundaryMap p.1,⟨p.1,rfl⟩,
      (F.toImmersedRegion.normalTube_dist _ _ _).trans_lt (lt_of_not_ge hn)⟩
  change e (NormalGraph.fiberHomeomorph hb (by linarith) hbR.le
    (fun _ : RoundBall.Boundary d => a) continuous_const (fun _ => hab) (e.symm z)) = z
  rw [NormalGraph.fiberHomeomorph_eq_self _ _ _ _ _ _ (e.symm z) hp]
  exact e.apply_symm_apply z

/-- The genuine ambient homeomorphism, supported in the closed b-band. -/
def outwardBandMotion : Ambient d ≃ₜ Ambient d :=
  NormalGraph.extendByIdentityHomeomorph isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' hR hbR _)
    (F.outwardTubeMotion normal hR hTube hb hbR hab)
    (F.outwardTubeMotion_fixed normal hR hTube hb hbR hab)

theorem outwardBandMotion_apply_mem {z : Ambient d}
    (hz : z ∈ thickening R (range F.boundaryMap)) :
    F.outwardBandMotion normal hR hTube hb hbR hab z =
      (F.outwardTubeMotion normal hR hTube hb hbR hab ⟨z,hz⟩).val :=
  NormalGraph.extendByIdentityHomeomorph_apply_mem _ _ _ _ _ hz

theorem outwardBandMotion_fixed {z : Ambient d}
    (hz : z ∉ cthickening b (range F.boundaryMap)) :
    F.outwardBandMotion normal hR hTube hb hbR hab z = z := by
  by_cases hzR : z ∈ thickening R (range F.boundaryMap)
  · rw [F.outwardBandMotion_apply_mem normal hR hTube hb hbR hab hzR,
      F.outwardTubeMotion_fixed normal hR hTube hb hbR hab ⟨z,hzR⟩ hz]
  · exact NormalGraph.extendByIdentityHomeomorph_apply_not_mem _ _ _ _ _ hzR

theorem outwardBandMotion_apply_normalRay (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    F.outwardBandMotion normal hR hTube hb hbR hab
      (F.normalRay (F.outwardNormal normal hR hTube) x t) =
      F.normalRay (F.outwardNormal normal hR hTube) x
        (NormalGraphReparametrization.reparametrize b a t) := by
  let e := F.outwardTubeProductHomeomorph normal hR hTube
  let p : RoundBall.Boundary d × Ioo (-R) R := (x,⟨t,abs_lt.mp ht⟩)
  have hp : (e p).val = F.normalRay (F.outwardNormal normal hR hTube) x t := rfl
  rw [← hp,F.outwardBandMotion_apply_mem normal hR hTube hb hbR hab (e p).property,
    F.outwardTubeMotion_apply]
  change F.normalRay (F.outwardNormal normal hR hTube) (e.symm (e p)).1
    (NormalGraphReparametrization.reparametrize b a (e.symm (e p)).2.val) = _
  rw [e.symm_apply_apply]

private theorem mem_cthickening_image_iff {s : ℝ} (hs : 0 ≤ s) (z : Ambient d) :
    z ∈ cthickening s F.image ↔ infDist z F.image ≤ s :=
  ENNReal.le_ofReal_iff_toReal_le
    (infEDist_ne_top (F.interior_image_nonempty.mono interior_subset)) hs

/-- The normal shift carries precisely the original closed disk into the
actual closed metric buffer. -/
theorem outwardBandMotion_mem_cthickening_iff (ha : 0 ≤ a) (z : Ambient d) :
    F.outwardBandMotion normal hR hTube hb hbR hab z ∈ cthickening a F.image ↔
      z ∈ F.image := by
  by_cases hzR : z ∈ thickening R (range F.boundaryMap)
  · let e := F.outwardTubeProductHomeomorph normal hR hTube
    let p := e.symm ⟨z,hzR⟩
    let q := NormalGraph.fiberHomeomorph hb (by linarith : -R ≤ -b) hbR.le
      (fun _ : RoundBall.Boundary d => a) continuous_const (fun _ => hab) p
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
    rw [hH,F.mem_cthickening_image_iff ha,
      F.infDist_image_normalRay normal hR hTube p.1 q.2.val (abs_lt.mpr q.2.property),
      max_le_iff,and_iff_right ha,hK]
    exact NormalGraphReparametrization.reparametrize_le_height_iff hb hab p.2.val
  · have hzB : z ∉ cthickening b (range F.boundaryMap) :=
      fun h => hzR (cthickening_subset_thickening' hR hbR _ h)
    rw [F.outwardBandMotion_fixed normal hR hTube hb hbR hab hzB]
    constructor
    · intro hz
      by_contra hzK
      have haR : a < R := (le_abs_self a).trans_lt (hab.trans hbR)
      have hzKR := cthickening_subset_thickening' hR haR F.image hz
      rw [thickening_eq_interior_union_frontier F.isCompact_image hR] at hzKR
      rcases hzKR with hi | hf
      · exact hzK (interior_subset hi)
      · exact hzR (by simpa only [F.boundaryMap_range_eq_frontier] using hf)
    · intro hz
      exact self_subset_cthickening F.image hz

theorem outwardBandMotion_image (ha : 0 ≤ a) :
    F.outwardBandMotion normal hR hTube hb hbR hab '' F.image = cthickening a F.image := by
  let H := F.outwardBandMotion normal hR hTube hb hbR hab
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.outwardBandMotion_mem_cthickening_iff normal hR hTube hb hbR hab ha x).mpr hx
  · intro hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    apply (F.outwardBandMotion_mem_cthickening_iff normal hR hTube hb hbR hab ha (H.symm z)).mp
    change H (H.symm z) ∈ cthickening a F.image
    rw [H.apply_symm_apply]
    exact hz

end Band

/-- An explicit ambient homeomorphism sends K onto its a-neighborhood for
every nonnegative a strictly below the actual boundary-tube radius. -/
def outerNeighborhoodMotion {s : ℝ} (hs : 0 ≤ s) (hsR : s < R) : Ambient d ≃ₜ Ambient d :=
  F.outwardBandMotion normal hR hTube
    (show 0 < (s+R)/2 by linarith) (show (s+R)/2 < R by linarith)
    (show |s| < (s+R)/2 by rw [abs_of_nonneg hs]; linarith)

theorem outerNeighborhoodMotion_image {s : ℝ} (hs : 0 ≤ s) (hsR : s < R) :
    F.outerNeighborhoodMotion normal hR hTube hs hsR '' F.image = cthickening s F.image :=
  F.outwardBandMotion_image normal hR hTube _ _ _ hs

/-- The full closed metric neighborhood of the whole disk is an actual
topological closed ball, using its original parameter ball. -/
def outerNeighborhoodBallHomeomorph {s : ℝ} (hs : 0 ≤ s) (hsR : s < R) :
    RoundBall.Source d ≃ₜ cthickening s F.image :=
  F.imageHomeomorph.trans (((F.outerNeighborhoodMotion normal hR hTube hs hsR).image F.image).trans
    (Homeomorph.setCongr (F.outerNeighborhoodMotion_image normal hR hTube hs hsR)))

@[simp] theorem outerNeighborhoodBallHomeomorph_apply {s : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    (x : RoundBall.Source d) :
    (F.outerNeighborhoodBallHomeomorph normal hR hTube hs hsR x).val =
      F.outerNeighborhoodMotion normal hR hTube hs hsR (F.map x) := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardTubeProductHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardTubeProductHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardTubeMotion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardTubeMotion_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardTubeMotion_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardBandMotion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardBandMotion_apply_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardBandMotion_fixed,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardBandMotion_apply_normalRay,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardBandMotion_mem_cthickening_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardBandMotion_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerNeighborhoodMotion,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerNeighborhoodMotion_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerNeighborhoodBallHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerNeighborhoodBallHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
