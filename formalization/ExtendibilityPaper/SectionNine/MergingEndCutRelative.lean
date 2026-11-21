import ExtendibilityPaper.SectionNine.MergingEndCutRelativeSeam
import ExtendibilityPaper.SectionNine.MergingTwoCutRelative

/-!
# The two rounded end shells relative to their contact faces

The rounded filling `D j` of end `j` is a smooth disk, and the shell of that
end is `O j \ interior (D j)`. Its contact with the rounded middle is the
flat face `cutFace j`, which lies in the frontier of the filling, the inner
boundary of the shell, and in the interior of the outer disk.

* `disk_with_face_hemisphere`: a smooth disk with the flat face in its
  frontier has a parametrization by the standard closed ball, with the same
  image, for which the face is exactly the image of a closed hemisphere of
  the boundary sphere.
* `exists_marked_middle_and_end_shells`: for the actual tube and any pair of
  original fillings with the physical buffer, there are
  - the rounded middle disk `Dm`, a `MiddleRounding`, with `cutFace false`
    and `cutFace true` as its two opposite round caps of prescribed height;
  - rounded fillings `D j`, each an `EndRounding` with the exact description
    `EndExact`, parametrized so that `cutFace j` is a closed hemisphere of
    the boundary sphere of `D j`;
  - the faces in the interior of the outer disks;
  - in every cut collar of width `b/32`, and in every cut collar of width
    `b/48`, the two exact profiles `SeamProfile` of `Dm` and of the shell.

By the lemmas of `MergingEndCutRelativeSeam` the profiles give the contact
set, the rim strip which is in neither rounded piece, its cover by the
cylinder of half-height `c·b`, the residual product slabs, and the product
germs of both pieces along the common face in an adapted collar.

Not proved here: a parametrization of the shell by the standard round
annulus with the contact face at a round cap of its inner sphere; a collar
chart of the face with the closed unit ball of the model space as its cross
section; any statement on the native source; the glued bridge.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
variable {b c ρ : ℝ} (H : TubeData F i ν s b c)
include H

/-- **The flat face as a hemisphere of the boundary sphere.** A smooth disk
with the flat face of cap `j` in its frontier has a parametrization with the
same image for which the face is the image of a closed hemisphere. -/
theorem disk_with_face_hemisphere (hc : c ≤ 1/128) (j : Bool) (D : SmoothDiskEmbedding (m+1))
    (hface : cutFace F i ν hs tube j b c ⊆ frontier D.image) :
    ∃ (pole : Sph) (D' : SmoothDiskEmbedding (m+1)), D'.image = D.image ∧
      D'.boundaryMap '' {n : Sph | 0 ≤ ⟪pole.val,n.val⟫_ℝ} = cutFace F i ν hs tube j b c := by
  let : Fact (Module.finrank ℝ (Ambient (m+1)) = m+1) := ⟨by simp [Ambient]⟩
  have nonzero : capAxis i j ≠ 0 := fun zero => by
    have := capAxis_norm i j
    rw [zero,norm_zero] at this
    exact zero_ne_one this
  obtain ⟨ι,sι,inj,reg,img⟩ := cutFace_smooth_disk F i ν hs tube H hc j
  let L : Ambient m ≃ₗᵢ[ℝ] normalHyperplane (capAxis i j) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton m nonzero).repr.symm
  have onD : ι '' closedBall (0 : normalHyperplane (capAxis i j)) 1 ⊆ range D.boundaryMap := by
    rw [img,D.boundaryMap_range_eq_frontier]
    exact hface
  obtain ⟨f,sf,injf,regf,-,rangef⟩ := MarkedFace.marked_face_of_immersion D L sι inj.injOn
    (fun w _ => reg w) onD
  obtain ⟨pole,A,φ,normA,-,collar,himg⟩ := BridgeSpine.straighten_attaching_disk f sf injf regf
  obtain ⟨D',same,-,boundary⟩ := MarkedFace.reparametrize_disk D A φ normA collar
  refine ⟨pole,D',same,?_⟩
  rw [← himg,← img,← rangef]
  apply Subset.antisymm
  · rintro _ ⟨_,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨n,hn,by rw [boundary,φ.symm_apply_apply]⟩
  · rintro _ ⟨n,hn,rfl⟩
    exact ⟨φ n,⟨n,hn,rfl⟩,by rw [boundary,φ.symm_apply_apply]⟩

/-- **The rounded middle and the two rounded end shells with their contact
faces.** -/
theorem exists_marked_middle_and_end_shells (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384) (O I : Bool → SmoothDiskEmbedding (m+1))
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph) :
    ∃ (Dm : SmoothDiskEmbedding (m+1)) (D : Bool → SmoothDiskEmbedding (m+1))
      (pole : Bool → Sph),
      MiddleRounding F i ν hs tube b c Dm.image ∧
      Dm.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} =
        cutFace F i ν hs tube false b c ∧
      Dm.boundaryMap '' {n : Sph | ⟪pole₀.val,n.val⟫_ℝ ≤ -a} =
        cutFace F i ν hs tube true b c ∧
      (∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) ∧
      (∀ j, EndExact F i ν hs tube j b c (faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
        (D j).image) ∧
      (∀ j, (D j).boundaryMap '' {n : Sph | 0 ≤ ⟪(pole j).val,n.val⟫_ℝ} =
        cutFace F i ν hs tube j b c) ∧
      (∀ j, cutFace F i ν hs tube j b c ⊆ interior (O j).image) ∧
      (∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
        CutCollar F i ν hs tube j b c (b/32) R Φ →
        SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image
          ((O j).image \ interior (D j).image)) ∧
      (∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
        CutCollar F i ν hs tube j b c (b/48) R Φ →
        SeamProfile F i ν hs tube j b c (b/48) R Φ Dm.image
          ((O j).image \ interior (D j).image)) := by
  have hb := H.hb
  obtain ⟨χ,-,bound,sel,D₀,hD₀⟩ := loweredBody_smooth_disk F i ν hs tube H hb8 hc
  obtain ⟨Dm,hDm,first,second⟩ :=
    loweredBody_round_cut_faces F i ν hs tube H hc bound sel D₀ hD₀ ha ha₁ pole₀
  have MR : MiddleRounding F i ν hs tube b c (loweredBody F i ν hs tube b c χ (b/16)) :=
    ⟨lowered_subset_middle F i ν hs tube H bound sel,
      fun _ hx => middle_diff_lowered F i ν hs tube H bound sel hc hx.1 hx.2,
      fun j q hq edge => rounding_at_cut F i ν hs tube H bound sel j q hq edge⟩
  have each (j : Bool) : ∃ (p : Sph) (D : SmoothDiskEmbedding (m+1)),
      EndRounding F i ν hs tube j b c (O j).image (I j).image D.image ∧
      EndExact F i ν hs tube j b c (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) D.image ∧
      D.boundaryMap '' {n : Sph | 0 ≤ ⟪p.val,n.val⟫_ℝ} = cutFace F i ν hs tube j b c := by
    obtain ⟨D₁,hR,hE⟩ := exists_end_rounding_exact F i ν hs tube H j hρ small hc (I j) (image j)
      (buf j) (image j ▸ front j)
    obtain ⟨R,-,Φ,-,C⟩ := exists_fixed_cut_collar F i ν hs tube H j
    have hfr := cutFace_subset_frontier_filling F i ν hs tube H C (by linarith) le_rfl hc
      (buf j) hE
    obtain ⟨p,D',same,cap⟩ := disk_with_face_hemisphere F i ν hs tube H hc j D₁ hfr
    refine ⟨p,D',?_,?_,cap⟩
    · rw [same]
      exact hR
    · rw [same]
      exact hE
  choose pole D hR hE hcap using each
  refine ⟨Dm,D,pole,by rw [hDm]; exact MR,first,second,hR,hE,hcap,
    fun j => cutFace_subset_interior_outer F i ν hs tube H (buf j),?_,?_⟩
  · intro j R Φ C
    rw [hDm]
    exact seamProfile_of_roundings F i ν hs tube H C hc bound sel (buf j) (hE j)
  · intro j R Φ C
    rw [hDm]
    exact seamProfile_of_roundings_narrow F i ν hs tube H C hc bound sel (buf j) (hE j)

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disk_with_face_hemisphere,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_marked_middle_and_end_shells] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_marked_middle_and_end_shells
