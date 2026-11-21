import ExtendibilityPaper.SectionNine.MergingTwoCutRelativeFaces
import ExtendibilityPaper.SectionNine.MergingMarkedPhysicalFaceRound
import ExtendibilityPaper.SectionNine.MergingRoundedMaterialParam
import ExtendibilityPaper.Geometry.ConfinedOuterEnlargement

/-!
# The rounded middle disk relative to its two cut faces

The rounded middle of the merging tube, `loweredBody χ (b/16)`, is a smooth
disk. Its two flat cut faces `cutFace false`, `cutFace true` are labeled by
the caps, lie in its boundary and are disjoint
(`MergingTwoCutRelativeFaces`). Here they are placed simultaneously.

* `cutFace_smooth_disk`: each face is the image of the closed unit ball of
  the stereographic hyperplane of its cap under a `C∞` injective immersion
  into the ambient space.
* `loweredBody_marked_cut_faces`: for any smooth disk `D` with image the
  rounded middle, the two faces are the images under `D.boundaryMap` of two
  injective smooth regular maps of the standard closed ball into the
  boundary sphere of the source, with disjoint ranges.
* `loweredBody_round_cut_faces`: the rounded middle has a parametrization by
  the standard closed ball for which `cutFace false` and `cutFace true` are
  exactly the images of the two opposite round caps of a prescribed height
  around a prescribed pole.
* `exists_middle_disk_with_round_cut_faces`: one smooth disk which is a
  `MiddleRounding` of the cut tube, has the two faces as its two round caps,
  meets the closed ends of the cut tube exactly in the two faces, and has at
  each cut an adapted collar in which the face is the central slice over
  `{V_j ≤ -c·b}`, the product of the face with `(-b/48, 0]` lies in the disk
  and no collar point above the cut does.

The placement of the two faces is the library result on two disjoint marked
disks in the boundary sphere of a smooth disk; nothing about a cylinder is
assumed. The labels are kept: the cap of the first pole is the face of cap
`false`.

Not proved here: any statement about the rounded end shells, the handles
between the pieces, or the glued bridge.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

section General
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

set_option synthInstance.maxHeartbeats 400000 in
/-- **Each flat cut face is a smooth closed disk.** -/
theorem cutFace_smooth_disk (hc : c ≤ 1/128) (j : Bool) :
    ∃ ι : normalHyperplane (capAxis i j) → Ambient d,
      ContDiff ℝ ∞ ι ∧ Injective ι ∧ (∀ v, Injective (fderiv ℝ ι v)) ∧
      ι '' closedBall (0 : normalHyperplane (capAxis i j)) 1 =
        cutFace F i ν hs tube j b c := by
  have hb := H.hb
  have hbs := H.hbs
  obtain ⟨r,hr,e,se,inje,rege,img⟩ := exists_smooth_disk_attachingDisk F i ν hs tube H.curv
    H.dim j (H.reach j) (b := 7*b/8) (c := cutFaceDepth c) (by positivity) (by linarith)
    (cutFaceDepth_pos H.hc0) (cutFaceDepth_le hc)
  let S := ConfinedOuterEnlargement.centeredDilation (0 : normalHyperplane (capAxis i j)) r hr
  have hS : S '' closedBall 0 1 = closedBall 0 r := by
    have eq : (⇑S) = fun x => r • x := by
      funext x
      simp [S]
    rw [eq, Metric.smul_image_closedBall hr.ne']
    simp [Real.norm_of_nonneg hr.le]
  refine ⟨fun v => e (S v),se.comp S.contDiff,inje.comp S.injective,?_,?_⟩
  · intro v
    have hSd : HasFDerivAt S (fderiv ℝ S v) v :=
      (S.contDiff.differentiable (by simp) v).hasFDerivAt
    have he : HasFDerivAt e (fderiv ℝ e (S v)) (S v) :=
      (se.differentiable (by simp) (S v)).hasFDerivAt
    have hd := HasFDerivAt.comp (g := e) (f := S) v he hSd
    change Injective (fderiv ℝ (e ∘ S) v)
    rw [hd.fderiv]
    exact (rege (S v)).comp (Seed.fderiv_diffeomorph_injective S v)
  · change (e ∘ S) '' closedBall 0 1 = attachingDisk F i ν hs tube j (7*b/8) (cutFaceDepth c)
    rw [Set.image_comp,hS,img]

end General

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- **The rounded middle with its two marked cut faces.** For every smooth
disk whose image is the rounded middle, the two flat cut faces are the
images of two disjoint marked faces in the boundary sphere of the source. -/
theorem loweredBody_marked_cut_faces (hc : c ≤ 1/128) {χ : Ambient (m+1) → ℝ}
    (bound : ∀ y,χ y ∈ Icc 0 1) (sel : SelectsCutCaps F i ν hs tube b χ)
    (D : SmoothDiskEmbedding (m+1))
    (hD : D.image = loweredBody F i ν hs tube b c χ (b/16)) :
    ∃ f : Bool → RoundBall.Source m → Sph, (∀ j, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f j)) ∧
      (∀ j, Injective (f j)) ∧ (∀ j x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f j) x)) ∧
      (∀ j, D.boundaryMap '' range (f j) = cutFace F i ν hs tube j b c) ∧
      Disjoint (range (f false)) (range (f true)) := by
  have nonzero (j : Bool) : capAxis i j ≠ 0 := fun zero => by
    have := capAxis_norm i j
    rw [zero,norm_zero] at this
    exact zero_ne_one this
  apply marked_faces_of_attaching_faces D (capAxis i) nonzero
    (fun j => cutFace F i ν hs tube j b c) ?_ (disjoint_cutFace F i ν hs tube H)
  intro j
  obtain ⟨ι,sι,inj,reg,img⟩ := cutFace_smooth_disk F i ν hs tube H hc j
  refine ⟨ι,sι,inj,reg,img,?_⟩
  rw [D.boundaryMap_range_eq_frontier,hD]
  exact cutFace_subset_frontier F i ν hs tube H bound sel j

/-- **The rounded middle as a disk with its two cut faces as round caps.** -/
theorem loweredBody_round_cut_faces (hc : c ≤ 1/128) {χ : Ambient (m+1) → ℝ}
    (bound : ∀ y,χ y ∈ Icc 0 1) (sel : SelectsCutCaps F i ν hs tube b χ)
    (D : SmoothDiskEmbedding (m+1))
    (hD : D.image = loweredBody F i ν hs tube b c χ (b/16)) {a : ℝ} (ha : 0 < a)
    (ha₁ : a < 1) (pole : Sph) :
    ∃ D' : SmoothDiskEmbedding (m+1), D'.image = loweredBody F i ν hs tube b c χ (b/16) ∧
      D'.boundaryMap '' {n : Sph | a ≤ ⟪pole.val,n.val⟫_ℝ} =
        cutFace F i ν hs tube false b c ∧
      D'.boundaryMap '' {n : Sph | ⟪pole.val,n.val⟫_ℝ ≤ -a} =
        cutFace F i ν hs tube true b c := by
  obtain ⟨f,sm,inj,regular,image,apart⟩ :=
    loweredBody_marked_cut_faces F i ν hs tube H hc bound sel D hD
  obtain ⟨D',same,first,second⟩ :=
    MarkedFace.round_faces_of_marked_faces D f sm inj regular apart ha ha₁ pole
  exact ⟨D',same.trans hD,first.trans (image false),second.trans (image true)⟩

/-- **The two-face relative disk theorem for the rounded middle.** One
smooth disk rounds the middle of the cut tube, has the two flat cut faces as
its two opposite round caps, meets the ends of the cut tube exactly in those
faces, and has an adapted product collar below each face. -/
theorem exists_middle_disk_with_round_cut_faces (hb8 : b ≤ s/8) (hc : c ≤ 1/128) {a : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (pole : Sph) :
    ∃ D : SmoothDiskEmbedding (m+1), MiddleRounding F i ν hs tube b c D.image ∧
      D.boundaryMap '' {n : Sph | a ≤ ⟪pole.val,n.val⟫_ℝ} = cutFace F i ν hs tube false b c ∧
      D.boundaryMap '' {n : Sph | ⟪pole.val,n.val⟫_ℝ ≤ -a} = cutFace F i ν hs tube true b c ∧
      (∀ j, cutFace F i ν hs tube j b c =
        D.image ∩ (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j)) ∧
      D.image ∩ raisedEndCaps F i ν hs tube b = ⋃ j, cutFace F i ν hs tube j b c ∧
      Disjoint (cutFace F i ν hs tube false b c) (cutFace F i ν hs tube true b c) ∧
      ∀ j : Bool, ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1),
        ContDiff ℝ ∞ Φ ∧ CutCollar F i ν hs tube j b c (b/48) R Φ ∧
        WallConstant F i ν hs tube j b (b/48) (b/24) R Φ ∧
        (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
          (Φ (v,0) ∈ cutFace F i ν hs tube j b c ↔
            seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b))) ∧
        (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
          seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b) →
          ∀ t ∈ Ioc (-(b/48)) 0, Φ (v,t) ∈ D.image) ∧
        (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (0:ℝ) (b/48),
          Φ (v,t) ∉ D.image) := by
  obtain ⟨χ,-,bound,sel,D₀,hD₀⟩ := loweredBody_smooth_disk F i ν hs tube H hb8 hc
  obtain ⟨D,hD,first,second⟩ :=
    loweredBody_round_cut_faces F i ν hs tube H hc bound sel D₀ hD₀ ha ha₁ pole
  have MR : MiddleRounding F i ν hs tube b c (loweredBody F i ν hs tube b c χ (b/16)) :=
    ⟨lowered_subset_middle F i ν hs tube H bound sel,
      fun _ hx => middle_diff_lowered F i ν hs tube H bound sel hc hx.1 hx.2,
      fun j q hq edge => rounding_at_cut F i ν hs tube H bound sel j q hq edge⟩
  refine ⟨D,by rw [hD]; exact MR,first,second,?_,?_,disjoint_cutFace F i ν hs tube H,?_⟩
  · intro j
    rw [hD]
    exact cutFace_eq_lowered_inter F i ν hs tube H bound sel j
  · rw [hD]
    exact lowered_inter_ends F i ν hs tube H bound sel
  · intro j
    obtain ⟨R,hR,Φ,hΦ,C,A⟩ := exists_adapted_cut_collar F i ν hs tube H j
    refine ⟨R,hR,Φ,hΦ,C,A,fun v hv => mem_cutFace_collar F i ν hs tube H C hv,?_,?_⟩
    · intro v hv hw t ht
      rw [hD]
      exact lowered_of_face_collar F i ν hs tube H C hc A bound sel hv hw ht
    · intro v hv t ht
      rw [hD]
      exact not_lowered_above F i ν hs tube H C bound sel hv ht

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutFace_smooth_disk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.loweredBody_marked_cut_faces,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.loweredBody_round_cut_faces,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_middle_disk_with_round_cut_faces] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_middle_disk_with_round_cut_faces
