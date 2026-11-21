import ExtendibilityPaper.SectionNine.BridgeCapCollarFace
import ExtendibilityPaper.SectionNine.BridgeCapCollarGermExtension
import ExtendibilityPaper.SectionNine.BridgeCapCollarSewing
import ExtendibilityPaper.SectionNine.BridgeCapRealizedAttachment

/-! Global cap placement in the collar coordinates specified by the attachment. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

/-- Place a cap while prescribing its full smooth parametrization on an open
neighborhood of the closed attaching face. -/
theorem place_material_collar_at_port (a : OpenPartialHomeomorph P V)
    (ca : {0} ×ˢ closedBall (0:E) 1 ⊆ a.source)
    (sa : ContDiffOn ℝ ∞ a a.source) (sia : ContDiffOn ℝ ∞ a.symm a.target)
    (side : ∀ p∈a.source, ‖a p‖<1 ↔ 0<p.1) (s : ℝ) (hs : |s|=1) :
    ∃ (A : V ≃ₘ[ℝ] P) (W : Set P), IsOpen W ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W ∧
      W ⊆ a.source ∧
      (∀ z, ((A z).1-3*s)^2+‖(A z).2‖^2≤1 ↔ z∈closedBall 0 1) ∧
      ∀ p∈W, A (a p)=physicalHandle (s*(1+p.1),p.2) := by
  obtain ⟨h,src,sh,sih,hmap⟩ := face_chart_of_material_collar a sa sia side
  have cover : closedBall (0:E) 1 ⊆ h.source := by
    intro x hx; rw [src]; exact ca ⟨rfl,hx⟩
  obtain ⟨A,b,shape,cb,sb,sib,sideB,placed,U,op,faceU,subU,sC,plane,pos,same⟩ :=
    prescribed_collar_transition h cover sh sih a ca sa sia (fun x _ hx => (hmap x hx).symm) side s hs
  let face := ({0} : Set ℝ) ×ˢ closedBall (0:E) 1
  have compactFace : IsCompact face := isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,inside⟩ := compactFace.exists_cthickening_subset_open b.open_source cb
  obtain ⟨D,⟨W,openW,faceW,subW,agrees⟩,fixPlane,fixOutside⟩ :=
    extend_collar_germ_supported op (show IsOpen (thickening δ face) from isOpen_thickening) faceU
      (self_subset_thickening hδ face) sC plane pos
  have useB := (subW.trans inter_subset_right).trans ((thickening_subset_cthickening δ face).trans inside)
  obtain ⟨F,preserve,_,matchW⟩ := sew_supported_collar_germ a b sb sib sideB D
    (show IsCompact (cthickening δ face) from compactFace.cthickening) inside
    (fun p hp => fixOutside p (fun h => hp (thickening_subset_cthickening δ face h))) fixPlane useB
    (fun p hp => by rw [agrees hp]; exact same p (subW hp).1)
  refine ⟨F.trans A,W,openW,faceW,fun _ hp => (subU (subW hp).1).1,?_,?_⟩
  · intro z
    change ((A (F z)).1-3*s)^2+‖(A (F z)).2‖^2≤1 ↔ _
    have square := sq_le_sq₀ (norm_nonneg (F z)) (zero_le_one : (0:ℝ)≤1)
    simp only [one_pow] at square
    rw [shape,square,←mem_closedBall_zero_iff]
    constructor
    · intro hz
      rw [←preserve] at hz
      obtain ⟨y,hy,eq⟩ := hz
      exact F.injective eq ▸ hy
    · intro hz
      rw [←preserve]
      exact ⟨z,hz,rfl⟩
  · intro p hp
    exact (congrArg A (matchW p hp)).trans (placed p (useB hp))

/-- The homeomorphism from the actual attachment has cap maps that agree
with the handle parametrization on both prescribed open collars. -/
theorem realize_material_collar_attachment
    (f : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
    (a : Bool → OpenPartialHomeomorph P V)
    (ca : ∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (a i).source)
    (sa : ∀ i, ContDiffOn ℝ ∞ (a i) (a i).source)
    (sia : ∀ i, ContDiffOn ℝ ∞ (a i).symm (a i).target)
    (side : ∀ i p, p∈(a i).source → (‖a i p‖<1 ↔ 0<p.1))
    (labels : ∀ i (x : RoundBall.Source m), a i (0,x.val)=(f i x).val) :
    ∃ (H : Body f ≃ₜ handleBody m) (A : Bool → V ≃ₘ[ℝ] P) (W : Bool → Set P),
      (∀ i, IsOpen (W i) ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W i ∧ W i ⊆ (a i).source) ∧
      (∀ i p, p∈W i → A i (a i p)=physicalHandle (portSign i*(1+p.1),p.2)) ∧
      (∀ i (x : RoundBall.Source (m+1)), (H (Quot.mk _ (endPiece i x))).val=A i x.val) ∧
      ∀ p : unitInterval × RoundBall.Source m,
        (H (Quot.mk _ (handlePiece p))).val=physicalHandle (handleCoords p) := by
  have one (i : Bool) : |portSign i|=1 := by cases i <;> norm_num [portSign]
  choose A W op covers inside caps placed using fun i =>
    place_material_collar_at_port (a i) (ca i) (sa i) (sia i) (side i) (portSign i) (one i)
  have ports (i : Bool) (x : RoundBall.Source m) :
      A i (f i x).val=physicalHandle (portSign i,x.val) := by
    rw [←labels]
    simpa using placed i (0,x.val) (covers i ⟨rfl,x.property⟩)
  obtain ⟨H,ends,tube⟩ := realize_placed_attachment f A caps ports
  exact ⟨H,A,W,fun i => ⟨op i,covers i,inside i⟩,placed,ends,tube⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
