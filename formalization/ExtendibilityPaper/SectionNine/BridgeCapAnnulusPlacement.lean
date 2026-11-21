import ExtendibilityPaper.SectionNine.BridgeCapAnnulusCoordinates
import ExtendibilityPaper.SectionNine.BridgeCapInteriorPlacement

/-! Place the given physical annulus in a filled material end, with
its outer sphere labeling the hole and its inner sphere carrying the handle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "V" => Ambient (m+1)
local notation "E" => Ambient m
local notation "P" => ℝ × E

/-- Prescribe the actual collar along the inner sphere of an embedded
annulus of two nested disks. The disk representing the original outer sphere
lies beyond the rounding band. -/
theorem place_physical_annulus (F G : SmoothDiskEmbedding (m+1)) (nested : G.image ⊆ interior F.image)
    (c : OpenPartialHomeomorph P V) (sc : ContDiffOn ℝ ∞ c c.source)
    (sic : ContDiffOn ℝ ∞ c.symm c.target) (cover : {0} ×ˢ closedBall (0:E) 1 ⊆ c.source)
    (face : ∀ x∈closedBall (0:E) 1, c (0,x)∈frontier G.image)
    (side : ∀ p∈c.source, c p∉G.image ↔ 0<p.1) (s : ℝ) (hs : |s|=1) :
    ∃ (j : OpenPartialHomeomorph V P) (A : V ≃ₘ[ℝ] P) (W : Set P),
      ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
      F.image \ interior G.image ⊆ j.source ∧
      j '' (F.image \ interior G.image)= A '' closedBall 0 1 \ interior (A '' closedBall 0 (1/2)) ∧
      j '' frontier F.image=frontier (A '' closedBall 0 (1/2)) ∧
      j '' frontier G.image=frontier (A '' closedBall 0 1) ∧
      A '' closedBall 0 (1/2) ⊆ distalCapPatch s ∧
      (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2≤1 ↔ z∈closedBall 0 1) ∧
      IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧ W ⊆ c.source ∧
      ∀ p∈W, c p∈j.source ∧ j (c p)=physicalHandle (s*(1+p.1),p.2) := by
  obtain ⟨e,se,sie,dom,shell,outer,inner,sign⟩ := reversed_annulus_chart F G nested
  let a := c.trans e
  have within : frontier G.image ⊆ F.image \ interior G.image := by
    intro z hz
    have closed : IsClosed G.image := (isCompact_range G.map.contMDiff.continuous).isClosed
    exact ⟨interior_subset (nested (closed.closure_eq ▸ hz.1)),hz.2⟩
  have ca : {0} ×ˢ closedBall (0:E) 1 ⊆ a.source := by
    rintro ⟨t,x⟩ h
    have ht : t=0 := h.1
    subst t
    exact ⟨cover h,dom (within (face x h.2))⟩
  have sa : ContDiffOn ℝ ∞ a a.source := se.comp (sc.mono (fun _ h => h.1)) (fun _ h => h.2)
  have sia : ContDiffOn ℝ ∞ a.symm a.target := sic.comp (sie.mono (fun _ h => h.1)) (fun _ h => h.2)
  have pos (p : P) (hp : p∈a.source) : ‖a p‖<1 ↔ 0<p.1 := (sign _ hp.2).trans (side p hp.1)
  obtain ⟨A,W,op,full,sub,cap,seam,away⟩ := place_collar_with_interior_hole a ca sa sia pos s hs
    (isCompact_closedBall (0:V) (1/2)) (closedBall_subset_ball (by norm_num))
  let j := e.trans A.toHomeomorph.toOpenPartialHomeomorph
  have source : j.source=e.source := by ext z; exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
  have im (K : Set V) : j '' K = A '' (e '' K) := (image_comp (⇑A) (⇑e) K)
  have intA : interior (A '' closedBall 0 (1/2))=A '' ball 0 (1/2) := by
    change interior (A.toHomeomorph '' _) = A.toHomeomorph '' _
    rw [←A.toHomeomorph.image_interior,interior_closedBall _ (by norm_num : (1/2:ℝ)≠0)]
  have edgeA (r : ℝ) (hr : 0<r) : frontier (A '' closedBall 0 r)=A '' sphere 0 r := by
    change frontier (A.toHomeomorph '' _) = A.toHomeomorph '' _
    rw [←A.toHomeomorph.image_frontier,frontier_closedBall _ hr.ne']
  refine ⟨j,A,W,A.contDiff.contDiffOn.comp (se.mono (fun _ h => h.1)) (mapsTo_univ _ _),
    sie.comp A.symm.contDiff.contDiffOn (fun _ h => h.2),source ▸ dom,?_,?_,?_,away,cap,op,full,
    fun _ h => (sub h).1,fun p hp => ⟨source ▸ (sub hp).2,seam p hp⟩⟩
  · rw [im,shell,intA]; exact image_sdiff (f:=⇑A) A.injective _ _
  · rw [im,outer,edgeA _ (by norm_num)]
  · rw [im,inner,edgeA _ zero_lt_one]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
