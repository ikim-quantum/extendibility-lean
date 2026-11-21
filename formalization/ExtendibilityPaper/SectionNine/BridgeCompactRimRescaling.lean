import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChange
import ExtendibilityPaper.Geometry.CompactRadialShrink

/-! Rescaling the rounding along an entire compact attaching rim in its own
normal disk coordinates. The base of the tubular chart is a compact manifold,
so a spherical rim needs no single Euclidean coordinate patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry

variable {Y EY HY E P : Type*}
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {I : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [CompactSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Iₙ" => I.prod 𝓘(ℝ,E)

/-- Confine a rounding to an arbitrary neighborhood of the compact rim.
All normal disks use the same factor. The diffeomorphism is the identity
outside the specified tubular chart and preserves the unrounded corner. -/
theorem compact_rim_rescaling (κ : OpenPartialHomeomorph (Y × E) P)
    (smooth : ContMDiffOn Iₙ 𝓘(ℝ,P) ∞ κ κ.source)
    (inv : ContMDiffOn 𝓘(ℝ,P) Iₙ ∞ κ.symm κ.target)
    (box : (univ : Set Y) ×ˢ closedBall (0:E) 2 ⊆ κ.source)
    (raw rounded : Set P)
    (cone : ∀ y z, ‖z‖≤2 → ∀ t:ℝ, 0<t → t≤1 → (κ (y,t • z)∈raw ↔ κ (y,z)∈raw))
    (agree : ∀ p ∉ κ '' (univ ×ˢ closedBall (0:E) 1), p∈rounded ↔ p∈raw)
    {U : Set P} (op : IsOpen U) (rim : ∀ y, κ (y,0)∈U) :
    ∃ (k:ℝ) (H : P ≃ₘ[ℝ] P), 0<k ∧ k≤1 ∧ κ '' (univ ×ˢ closedBall (0:E) k) ⊆ U ∧
      (∀ p ∉ κ '' (univ ×ˢ closedBall (0:E) 2), H p=p) ∧ H '' raw=raw ∧
      (∀ y z, ‖z‖≤1 → H (κ (y,z))=κ (y,k • z)) ∧
      (∀ y z, ‖z‖≤1 → (κ (y,k • z)∈H '' rounded ↔ κ (y,z)∈rounded)) ∧
      ∀ p ∉ κ '' (univ ×ˢ closedBall (0:E) k), p∈H '' rounded ↔ p∈raw := by
  classical
  have start : (univ:Set Y) ×ˢ ({0}:Set E) ⊆ κ.source ∩ κ ⁻¹' U := by
    rintro ⟨y,z⟩ ⟨_,hz⟩
    obtain rfl : z=0 := hz
    exact ⟨box ⟨mem_univ _,by simp⟩,rim y⟩
  obtain ⟨B,T,_,openT,allB,zeroT,inside⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (κ.isOpen_inter_preimage op) start
  obtain ⟨δ,pos,ballT⟩ := Metric.mem_nhds_iff.mp (openT.mem_nhds (zeroT (mem_singleton 0)))
  let k := min 1 (δ/2)
  have hk : 0<k := lt_min zero_lt_one (half_pos pos)
  have small : k≤1 := min_le_left _ _
  have fits : κ '' (univ ×ˢ closedBall (0:E) k) ⊆ U := by
    rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
    exact (inside ⟨allB hy,ballT (closedBall_subset_ball
      ((min_le_right _ _).trans_lt (half_lt_self pos)) hz)⟩).2
  let D := (Diffeomorph.refl I Y ∞).prodCongr (CompactRadialShrink.diffeomorph (E:=E) hk small)
  have Dapply (p : Y × E) : D p=(p.1,CompactRadialShrink.radialMap k p.2) := by
    change (p.1,CompactRadialShrink.diffeomorph hk small p.2)=_
    rw [CompactRadialShrink.diffeomorph_apply]
  have fix (p : Y × E) (hp : p∉univ ×ˢ closedBall (0:E) 2) : D p=p := by
    have hz : 2 ≤ ‖p.2‖ := le_of_lt (lt_of_not_ge fun h => hp ⟨mem_univ _,mem_closedBall_zero_iff.mpr h⟩)
    rw [Dapply,CompactRadialShrink.radialMap_large _ hz]
  obtain ⟨H,conj,off⟩ := exists_transplant_manifold_diffeomorph κ smooth inv
    (isCompact_univ.prod (isCompact_closedBall (0:E) 2)) box D fix
  have scale (y : Y) (z : E) (hz : ‖z‖≤1) : H (κ (y,z))=κ (y,k • z) := by
    rw [conj _ (box ⟨mem_univ _,mem_closedBall_zero_iff.mpr (by linarith)⟩),Dapply,
      CompactRadialShrink.radialMap_small k hz]
  have rawIff (p : P) : H p∈raw ↔ p∈raw := by
    by_cases h : p∈κ '' (univ ×ˢ closedBall (0:E) 2)
    · obtain ⟨⟨y,z⟩,mem,rfl⟩ := h
      rw [conj _ (box mem),Dapply]
      let t := CompactRadialShrink.coefficient k z
      have ht : 0<t ∧ t≤1 := by
        dsimp [t,CompactRadialShrink.coefficient]
        have lo := Real.smoothTransition.nonneg (‖z‖^2-1)
        have hi := Real.smoothTransition.le_one (‖z‖^2-1)
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr small) lo,
          mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hi)]
      exact cone y z (mem_closedBall_zero_iff.mp mem.2) t ht.1 ht.2
    · rw [off p h]
  have image (S : Set P) (p : P) : p∈H '' S ↔ H.symm p∈S := by
    change p∈H.toEquiv '' S ↔ _
    rw [H.toEquiv.image_eq_preimage_symm]
    rfl
  have rawBack (p : P) : H.symm p∈raw ↔ p∈raw := by
    simpa using (rawIff (H.symm p)).symm
  refine ⟨k,H,hk,small,fits,off,Set.ext (fun p => (image _ p).trans (rawBack p)),scale,?_,?_⟩
  · intro y z hz
    rw [← scale y z hz]
    exact H.injective.mem_set_image
  · intro p hp
    have outside : H.symm p∉κ '' (univ ×ˢ closedBall (0:E) 1) := by
      rintro ⟨⟨y,z⟩,mem,eq⟩
      have hz := mem_closedBall_zero_iff.mp mem.2
      have eq' := congrArg H eq
      rw [scale y z hz,H.apply_symm_apply] at eq'
      apply hp
      refine ⟨(y,k • z),⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩,eq'⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      nlinarith
    exact (image _ p).trans ((agree _ outside).trans (rawBack p))

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.compact_rim_rescaling do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in compact rim rescaling"
