import ExtendibilityPaper.SectionNine.BridgeUnmarkedFaces
import ExtendibilityPaper.SectionNine.BridgeCappedDiskRecognition
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The open chamber between the three faces of an unmarked bridge.
Removing a smoothly embedded closed disk from an open connected
neighborhood preserves connectedness in dimension at least two. -/
noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
local notation "V" => Ambient d

private theorem delete_with_open_collar {X : Type*} [TopologicalSpace X] {U D C : Set X}
    (conn : IsPreconnected U) (op : IsOpen U) (cl : IsClosed D) (oc : IsOpen C)
    (dc : D⊆C) (cu : C⊆U) (collar : IsPreconnected (C \ D)) : IsPreconnected (U \ D) := by
  intro A B oa ob cover meetA meetB
  by_contra fail
  have concl (A B : Set X) (oa : IsOpen A) (ob : IsOpen B)
      (meetA : ((U \ D) ∩ A).Nonempty) (meetB : ((U \ D) ∩ B).Nonempty)
      (cov : U \ D ⊆ A ∪ B) (no : ¬ ((U \ D) ∩ (A ∩ B)).Nonempty)
      (side : C \ D ⊆ A) : False := by
    let X₁ := ((U \ D) ∩ A) ∪ C
    let X₂ := (U \ D) ∩ B
    have cc : U ⊆ X₁ ∪ X₂ := by
      intro x hx
      by_cases hd : x∈D
      · exact Or.inl (Or.inr (dc hd))
      · rcases cov ⟨hx,hd⟩ with h|h
        · exact Or.inl (Or.inl ⟨⟨hx,hd⟩,h⟩)
        · exact Or.inr ⟨⟨hx,hd⟩,h⟩
    obtain ⟨x,hx,⟨hx₁,hx₂⟩⟩ := conn X₁ X₂ (((op.sdiff cl).inter oa).union oc)
      ((op.sdiff cl).inter ob) cc (by obtain ⟨x,hx⟩ := meetA; exact ⟨x,hx.1.1,Or.inl hx⟩)
      (by obtain ⟨x,hx⟩ := meetB; exact ⟨x,hx.1.1,hx⟩)
    exact no ⟨x,hx₂.1,hx₁.elim (fun h => h.2) (fun h => side ⟨h,hx₂.1.2⟩),hx₂.2⟩
  have csub : C \ D ⊆ U \ D := sdiff_subset_sdiff_left cu
  by_cases both : ((C \ D) ∩ A).Nonempty ∧ ((C \ D) ∩ B).Nonempty
  · obtain ⟨x,hx,h⟩ := collar A B oa ob (csub.trans cover) both.1 both.2
    exact fail ⟨x,csub hx,h⟩
  · by_cases hit : ((C \ D) ∩ A).Nonempty
    · apply concl A B oa ob meetA meetB cover fail
      intro x hx
      exact (cover (csub hx)).resolve_right (fun h => both ⟨hit,⟨x,hx,h⟩⟩)
    · apply concl B A ob oa meetB meetA (by rwa [union_comm]) (by rwa [inter_comm B A])
      intro x hx
      exact (cover (csub hx)).resolve_left (fun h => hit ⟨x,hx,h⟩)

omit [NeZero d] in
private theorem radial_collar (hd : 2≤d) (e : ℝ) :
    IsPreconnected (ball (0:V) (1+e) \ closedBall 0 1) := by
  have dim : 1 < Module.rank ℝ V := Module.one_lt_rank_of_one_lt_finrank
    (by simpa [Ambient] using (show 1<d by omega))
  let f (p : V × ℝ) := p.2 • p.1
  have cf : Continuous f := continuous_snd.smul continuous_fst
  have eq : f '' (sphere (0:V) 1 ×ˢ Ioo 1 (1+e))=ball 0 (1+e) \ closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
      have nv := mem_sphere_zero_iff_norm.mp hv
      have pos : 0≤t := by linarith [ht.1]
      simpa only [mem_sdiff,mem_ball_zero_iff,mem_closedBall_zero_iff,f,norm_smul,
        Real.norm_of_nonneg pos,nv,mul_one,not_le] using And.intro ht.2 ht.1
    · intro hx
      obtain ⟨lt,gt⟩ : ‖x‖<1+e ∧ 1<‖x‖ := by simpa [mem_closedBall_zero_iff,mem_ball_zero_iff] using hx
      have pos : 0<‖x‖ := by linarith
      refine ⟨(‖x‖⁻¹ • x,‖x‖),⟨?_,gt,lt⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
      · simp [f,smul_smul,pos.ne']
  rw [←eq]
  exact ((isPreconnected_sphere dim 0 1).prod isPreconnected_Ioo).image _ cf.continuousOn

theorem open_complement_disk_preconnected (hd : 2≤d) (H : SmoothDiskEmbedding d)
    {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) (sub : H.image⊆U) :
    IsPreconnected (U \ H.image) := by
  obtain ⟨_,_,_,A,_,_,_,_,eq,_⟩ := ((FilledDiskExterior.roundifiable H).change_center 0).exists_prescribed_radius zero_lt_one
  let h := (A 1).toHomeomorph
  have move : h '' H.image=closedBall (0:V) 1 := eq
  let U' := h '' U
  have ou : IsOpen U' := h.isOpenMap _ op
  have contain : closedBall (0:V) 1⊆U' := move ▸ image_mono sub
  obtain ⟨e,he,hU⟩ := (isCompact_closedBall (0:V) 1).exists_cthickening_subset_open ou contain
  have band : ball (0:V) (1+e) ⊆ U' := by
    intro z hz
    apply hU
    rw [cthickening_closedBall he.le zero_le_one,add_comm]
    exact ball_subset_closedBall hz
  have full := delete_with_open_collar (conn.image _ h.continuous.continuousOn)
    ou (isClosed_closedBall (x:=(0:V)) (ε:=1)) isOpen_ball
    (closedBall_subset_ball (by linarith : (1:ℝ)<1+e)) band (radial_collar hd e)
  have Himage : h '' (U \ H.image)=U' \ closedBall (0:V) 1 := by rw [image_sdiff h.injective,move]
  rw [←Himage] at full
  simpa only [preimage_image_eq _ h.injective] using full.preimage_of_isOpenMap h.injective h.isOpenMap (by rw [h.surjective.range_eq]; exact subset_univ _)

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.open_complement_disk_preconnected
