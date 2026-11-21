import ExtendibilityPaper.SectionNine.BridgeExchangeFreeFace

/-! Changing the choice of exterior in a smooth embedding of the material
source as a compact disk with two holes. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
local notation "V" => Ambient d

/-- An unmarked embedded presentation of the material, without any
requirement on the images of the physical ends. -/
structure PuncturedPresentation (d : ℕ) [NeZero d] (M N : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] where
  j : ImmersedRegion d M N
  injective : Injective j.map
  body : SmoothDiskEmbedding d
  hole : Bool → SmoothDiskEmbedding d
  inside : ∀ i, (hole i).image ⊆ interior body.image
  apart : Disjoint (hole false).image (hole true).image
  occupied : range j.map = body.image \ (interior (hole false).image ∪ interior (hole true).image)

namespace PuncturedPresentation
variable (P : PuncturedPresentation d M N)

def reverseHoles : PuncturedPresentation d M N where
  j := P.j
  injective := P.injective
  body := P.body
  hole i := P.hole (!i)
  inside i := P.inside (!i)
  apart := P.apart.symm
  occupied := P.occupied.trans (by rw [union_comm]; rfl)

theorem exchange :
    ∃ Q : PuncturedPresentation d M N,
      (∀ S : Set M, P.j.map '' S=frontier P.body.image →
        Q.j.map '' S=frontier (Q.hole false).image) ∧
      (∀ S : Set M, P.j.map '' S=frontier (P.hole true).image →
        Q.j.map '' S=frontier (Q.hole true).image) ∧
      ∀ S : Set M, P.j.map '' S=frontier (P.hole false).image →
        Q.j.map '' S=frontier Q.body.image := by
  obtain ⟨e,D,se,si,src,subD,sepD,occ,bdy,h₀,h₁⟩ :=
    exchange_free_face P.body (P.hole false) (P.hole true) (P.inside false) (P.inside true) P.apart
  have dom (x : M) : P.j.map x ∈ e.source := by
    have hx := P.occupied ▸ mem_range_self (f:=P.j.map) x
    exact src ⟨hx.1,fun h => hx.2 (Or.inl h)⟩
  have sm := se.contMDiffOn.comp_contMDiff P.j.map.contMDiff dom
  let k : ImmersedRegion d M N := {
    boundary := P.j.boundary
    map := ⟨e ∘ P.j.map,sm⟩
    differential_injective := by
      intro x
      have eq : e.symm ∘ (e ∘ P.j.map) = P.j.map := funext fun y => e.left_inv (dom y)
      have reg := P.j.differential_injective x
      have ds := (si.contDiffAt (e.open_target.mem_nhds (e.map_source (dom x)))).contMDiffAt
      rw [←eq,mfderiv_comp x (ds.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))] at reg
      exact fun v w h => reg (congrArg (mfderiv (𝓡 d) (𝓡 d) e.symm _) h) }
  let B := SmoothDiskEmbedding.round (0:V) 1 zero_lt_one
  let H := SmoothDiskEmbedding.round (0:V) (1/2) (by norm_num)
  have b : B.image = closedBall 0 1 := SmoothDiskEmbedding.round_image _ _ _
  have h : H.image = closedBall 0 (1/2) := SmoothDiskEmbedding.round_image _ _ _
  let holes (i : Bool) := if i then D else H
  let Q : PuncturedPresentation d M N := {
    j := k
    injective := fun x y eq => P.injective (e.injOn (dom x) (dom y) eq)
    body := B
    hole := holes
    inside := by
      intro i
      rw [b,interior_closedBall _ one_ne_zero]
      cases i with
      | false => change H.image ⊆ ball 0 1; rw [h]; exact closedBall_subset_ball (by norm_num)
      | true => exact subD
    apart := h.symm ▸ sepD
    occupied := by
      change range (e ∘ P.j.map) = B.image \ (interior H.image ∪ interior D.image)
      rw [range_comp,P.occupied,occ,b,h,interior_closedBall _ (by norm_num : (1/2:ℝ)≠0)] }
  have image (S : Set M) : Q.j.map '' S = e '' (P.j.map '' S) :=
    image_comp e P.j.map S
  refine ⟨Q,?_,?_,?_⟩
  · intro S lab
    rw [image,lab,bdy]
    change _ = frontier H.image
    rw [h,frontier_closedBall _ (by norm_num : (1/2:ℝ)≠0)]
  · intro S lab
    rw [image,lab,h₁]
    rfl
  · intro S lab
    rw [image,lab,h₀]
    change _ = frontier B.image
    rw [b,frontier_closedBall _ one_ne_zero]

end PuncturedPresentation
end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.PuncturedPresentation.exchange
