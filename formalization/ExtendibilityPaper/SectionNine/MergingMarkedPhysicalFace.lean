import ExtendibilityPaper.SectionNine.MergingMarkedPhysicalFaceGerm
import ExtendibilityPaper.SectionNine.MergingPhysicalMarkedHandle

/-! The two marked faces of the rounded tube body.

The two physical attaching disks of the rounded tube body are given as
images of round closed unit balls under smooth injective immersions of
hyperplanes into the ambient space, and they lie on the boundary of the
smooth disk `D` whose image is the rounded tube body. Here they become two
injective smooth regular maps of the standard closed ball into the boundary
sphere of the source of `D`, with exactly the physical attaching disks as
images under `D.boundaryMap`, and with disjoint ranges. Only the values of
the immersions on the closed unit balls are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall
variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

/-- Two disjoint faces on the boundary of a smooth disk, each the image of
the closed unit ball of a hyperplane under a smooth injective immersion
into the ambient space, are two marked faces: injective smooth regular
maps of the standard closed ball into the boundary sphere of the source,
with disjoint ranges and the given physical images. -/
theorem marked_faces_of_attaching_faces (D : SmoothDiskEmbedding (m+1)) (axis : Bool → V)
    (nonzero : ∀ j, axis j≠0) (K : Bool → Set V)
    (faces : ∀ j : Bool, ∃ ι : normalHyperplane (axis j) → V,
      ContDiff ℝ ∞ ι ∧ Injective ι ∧ (∀ v, Injective (fderiv ℝ ι v)) ∧
      ι '' closedBall (0 : normalHyperplane (axis j)) 1=K j ∧ K j ⊆ range D.boundaryMap)
    (apart : Disjoint (K false) (K true)) :
    ∃ f : Bool → RoundBall.Source m → Sph, (∀ j, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f j)) ∧
      (∀ j, Injective (f j)) ∧ (∀ j x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f j) x)) ∧
      (∀ j, D.boundaryMap '' range (f j)=K j) ∧ Disjoint (range (f false)) (range (f true)) := by
  let : Fact (Module.finrank ℝ (Ambient (m+1))=m+1) := ⟨by simp [Ambient]⟩
  have one (j : Bool) : ∃ f : RoundBall.Source m → Sph, ContMDiff (𝓡∂ m) (𝓡 m) ∞ f ∧
      Injective f ∧ (∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) ∧
      D.boundaryMap '' range f=K j := by
    obtain ⟨ι,sι,inj,reg,image,onD⟩ := faces j
    let L : Ambient m ≃ₗᵢ[ℝ] normalHyperplane (axis j) :=
      (OrthonormalBasis.fromOrthogonalSpanSingleton m (nonzero j)).repr.symm
    obtain ⟨f,sf,injf,regf,-,range⟩ := MarkedFace.marked_face_of_immersion D L sι inj.injOn
      (fun w _ => reg w) (image ▸ onD)
    exact ⟨f,sf,injf,regf,range.trans image⟩
  choose f sf injf regf image using one
  refine ⟨f,sf,injf,regf,image,?_⟩
  rw [Set.disjoint_left]
  intro n left right
  exact Set.disjoint_left.mp apart (image false ▸ mem_image_of_mem D.boundaryMap left)
    (image true ▸ mem_image_of_mem D.boundaryMap right)

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- **The rounded tube body with its two marked faces.** Under the
curvature, reach, and separation hypotheses, the rounded tube body is the image
of a smooth disk `D`, and its two attaching disks are the images under
`D.boundaryMap` of two injective smooth regular maps of the standard
closed ball into the boundary sphere of the source of `D`. The two maps
have disjoint ranges. -/
theorem roundedTubeBody_disk_with_marked_faces
    (curv : F.toImmersedRegion.CurvatureBound ν s) {b c : ℝ} (hb : 0 < b) (hb8 : b ≤ s/8)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s) :
    ∃ D : SmoothDiskEmbedding (m+1), D.image = roundedTubeBody F i ν hs tube b c ∧
      ∃ f : Bool → RoundBall.Source m → Sph, (∀ j, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f j)) ∧
        (∀ j, Injective (f j)) ∧ (∀ j x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f j) x)) ∧
        (∀ j, D.boundaryMap '' range (f j) = attachingDisk F i ν hs tube j b c) ∧
        Disjoint (range (f false)) (range (f true)) := by
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  obtain ⟨D,hD,faces,apart⟩ := exists_rounded_handle_with_physical_faces F i ν hs tube hd curv
    hb hb8 hc0 hc1 hsep hΓ
  have nonzero (j : Bool) : capAxis i j≠0 := fun zero => by
    have := capAxis_norm i j
    rw [zero,norm_zero] at this
    exact zero_ne_one this
  exact ⟨D,hD,marked_faces_of_attaching_faces D (capAxis i) nonzero
    (fun j => attachingDisk F i ν hs tube j b c) faces apart⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
