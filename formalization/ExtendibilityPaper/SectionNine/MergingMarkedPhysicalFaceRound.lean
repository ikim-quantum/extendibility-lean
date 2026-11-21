import ExtendibilityPaper.SectionNine.MergingMarkedPhysicalFace
import ExtendibilityPaper.SectionNine.BridgeCapTubeFaces

/-! Both marked faces of the rounded tube body straightened at once.

A smooth disk with two disjoint marked faces in its boundary sphere is
reparametrized by a diffeomorphism of the closed ball which preserves
radial levels, so that the two faces become the two opposite round caps of
a prescribed height around a prescribed pole. The image of the disk and
the two physical faces are unchanged. For the rounded tube body this gives
one smooth disk whose two round caps are the two physical attaching
disks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.MarkedFace
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine
variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

/-- Precompose a smooth disk with the inverse of a diffeomorphism of the
ambient space which preserves the norm and is a product with one sphere
diffeomorphism near the unit sphere. The image is unchanged, and the
boundary map is precomposed with the inverse sphere diffeomorphism. -/
theorem reparametrize_disk (D : SmoothDiskEmbedding (m+1)) (A : V ≃ₘ[ℝ] V) (φ : SphereMark (m+1))
    (normA : ∀ x, ‖A x‖=‖x‖)
    (collar : ∀ (n : Sph) {r : ℝ}, 3/4≤r → A (r • n.val)=r • (φ n : V)) :
    ∃ D' : SmoothDiskEmbedding (m+1), D'.image=D.image ∧
      (∀ x : RoundBall.Source (m+1), D'.map x=D.ambientMap (A.symm x.val)) ∧
      ∀ n : Sph, D'.boundaryMap n=D.boundaryMap (φ.symm n) := by
  have normS (x : V) : ‖A.symm x‖=‖x‖ := by
    rw [←normA (A.symm x),A.apply_symm_apply]
  let K (x : RoundBall.Source (m+1)) : RoundBall.Source (m+1) :=
    ⟨A.symm x.val,mem_closedBall_zero_iff.mpr ((normS _).trans_le (mem_closedBall_zero_iff.mp x.property))⟩
  let K' (x : RoundBall.Source (m+1)) : RoundBall.Source (m+1) :=
    ⟨A x.val,mem_closedBall_zero_iff.mpr ((normA _).trans_le (mem_closedBall_zero_iff.mp x.property))⟩
  have sK : ContMDiff (𝓡∂ (m+1)) (𝓡∂ (m+1)) ∞ K :=
    (RoundBall.contMDiff_iff_coe (m+1)).mpr (A.symm.contMDiff.comp (RoundBall.contMDiff_coe (m+1)))
  have sK' : ContMDiff (𝓡∂ (m+1)) (𝓡∂ (m+1)) ∞ K' :=
    (RoundBall.contMDiff_iff_coe (m+1)).mpr (A.contMDiff.comp (RoundBall.contMDiff_coe (m+1)))
  have left (x : RoundBall.Source (m+1)) : K' (K x)=x := Subtype.ext (A.apply_symm_apply x.val)
  have right (x : RoundBall.Source (m+1)) : K (K' x)=x := Subtype.ext (A.symm_apply_apply x.val)
  have regK (x : RoundBall.Source (m+1)) : Injective (mfderiv (𝓡∂ (m+1)) (𝓡∂ (m+1)) K x) := by
    have eq : K' ∘ K=id := funext left
    have chain := mfderiv_comp x (sK'.mdifferentiableAt (x := K x) (by simp))
      (sK.mdifferentiableAt (x := x) (by simp))
    rw [eq,mfderiv_id] at chain
    intro v w same
    have hv := congrArg (fun T => T v) chain
    have hw := congrArg (fun T => T w) chain
    exact hv.trans ((congrArg (mfderiv (𝓡∂ (m+1)) (𝓡∂ (m+1)) K' (K x)) same).trans hw.symm)
  let D' : SmoothDiskEmbedding (m+1) := {
    map := ⟨D.map ∘ K,D.map.contMDiff.comp sK⟩
    injective := fun x y same => by
      have h := congrArg K' (D.injective same)
      rwa [left,left] at h
    differential_injective := fun x => by
      change Injective (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) (D.map ∘ K) x)
      rw [mfderiv_comp x (D.map.contMDiff.mdifferentiableAt (by simp))
        (sK.mdifferentiableAt (by simp))]
      exact (D.differential_injective _).comp (regK x) }
  refine ⟨D',?_,fun x => (D.ambientMap_coe (K x)).symm,fun n => ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨K x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨K' x,congrArg D.map (right x)⟩
  · change D.map (K (RoundBall.boundaryInclusion (m+1) n))=
      D.map (RoundBall.boundaryInclusion (m+1) (φ.symm n))
    congr 1
    apply Subtype.ext
    have h := TubeFaces.collar_symm A φ collar n (by norm_num : (3/4:ℝ)≤1)
    rwa [one_smul,one_smul] at h

/-- **Both marked faces become round caps.** A smooth disk with two
disjoint marked faces in the boundary sphere of its source has another
parametrization with the same image for which the two physical faces are
the images of the two opposite round caps of height `a` around a
prescribed pole. -/
theorem round_faces_of_marked_faces (D : SmoothDiskEmbedding (m+1))
    (f : Bool → RoundBall.Source m → Sph) (sm : ∀ j, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f j))
    (inj : ∀ j, Injective (f j)) (regular : ∀ j x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f j) x))
    (apart : Disjoint (range (f false)) (range (f true))) {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (pole : Sph) :
    ∃ D' : SmoothDiskEmbedding (m+1), D'.image=D.image ∧
      D'.boundaryMap '' {n : Sph | a≤⟪pole.val,n.val⟫_ℝ}=D.boundaryMap '' range (f false) ∧
      D'.boundaryMap '' {n : Sph | ⟪pole.val,n.val⟫_ℝ≤-a}=D.boundaryMap '' range (f true) := by
  obtain ⟨A,φ,normA,-,collar,first,second⟩ :=
    TubeFaces.straighten_face_pair_at f sm inj regular apart ha ha₁ pole
  obtain ⟨D',image,-,boundary⟩ := reparametrize_disk D A φ normA collar
  have move {X T : Set Sph} (h : φ '' X=T) : D'.boundaryMap '' T=D.boundaryMap '' X := by
    rw [←h]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨n,hn,rfl⟩,rfl⟩
      exact ⟨n,hn,by rw [boundary,φ.symm_apply_apply]⟩
    · rintro _ ⟨n,hn,rfl⟩
      exact ⟨φ n,⟨n,hn,rfl⟩,by rw [boundary,φ.symm_apply_apply]⟩
  exact ⟨D',image,move first,move second⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MarkedFace

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall
variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- **The rounded tube body as a disk with two round attaching caps.**
Under the curvature, reach, and separation hypotheses, the
rounded tube body is the image of a smooth disk for which the two physical
attaching disks are exactly the images of the two opposite round caps of
height `a` around a prescribed pole of the boundary sphere. -/
theorem roundedTubeBody_disk_with_round_faces
    (curv : F.toImmersedRegion.CurvatureBound ν s) {b c : ℝ} (hb : 0 < b) (hb8 : b ≤ s/8)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s)
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole : Sph) :
    ∃ D : SmoothDiskEmbedding (m+1), D.image = roundedTubeBody F i ν hs tube b c ∧
      D.boundaryMap '' {n : Sph | a ≤ ⟪pole.val,n.val⟫_ℝ} =
        attachingDisk F i ν hs tube false b c ∧
      D.boundaryMap '' {n : Sph | ⟪pole.val,n.val⟫_ℝ ≤ -a} =
        attachingDisk F i ν hs tube true b c := by
  obtain ⟨D,hD,f,sm,inj,regular,image,apart⟩ := roundedTubeBody_disk_with_marked_faces F i ν hs
    tube curv hb hb8 hc0 hc1 hsep hΓ
  obtain ⟨D',same,first,second⟩ :=
    MarkedFace.round_faces_of_marked_faces D f sm inj regular apart ha ha₁ pole
  exact ⟨D',same.trans hD,first.trans (image false),second.trans (image true)⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
