import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChange
import ExtendibilityPaper.Geometry.CompactRadialShrink
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! Shrinking the support of an existing corner rounding in its own smooth coordinates.
The raw body is invariant under positive normal dilations in the corner chart.
The rounded body only has to agree with the raw one off the unit normal disks.
No radial condition on the rounded frontier is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry

variable {Y E P : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- In a corner chart, any rounding supported in unit normal disks can be confined
to arbitrarily small normal disks by an ambient diffeomorphism. On the original
defect the map is exactly multiplication by the prescribed factor in the normal
coordinates. The diffeomorphism preserves the raw corner. -/
theorem exists_shrink_corner_rounding (κ : OpenPartialHomeomorph (Y × E) P)
    (smooth : ContDiffOn ℝ ∞ κ κ.source) (inv : ContDiffOn ℝ ∞ κ.symm κ.target)
    {C V : Set Y} (compact : IsCompact C) (op : IsOpen V) (CV : C ⊆ V)
    (bounded : IsCompact (closure V))
    (box : closure V ×ˢ closedBall (0:E) 2 ⊆ κ.source)
    (raw rounded : Set P)
    (cone : ∀ y ∈ closure V, ∀ z ∈ closedBall (0:E) 2, ∀ t : ℝ, 0<t → t≤1 →
      (κ (y,t • z) ∈ raw ↔ κ (y,z) ∈ raw))
    (agree : ∀ p ∉ κ '' (C ×ˢ closedBall (0:E) 1), p ∈ rounded ↔ p ∈ raw)
    {k : ℝ} (hk : 0 < k) (small : k ≤ 1) :
    ∃ H : P ≃ₘ[ℝ] P,
      (∀ p ∉ κ '' (closure V ×ˢ closedBall (0:E) 2), H p=p) ∧
      (∀ y∈C, ∀ z∈closedBall (0:E) 1, H (κ (y,z))=κ (y,k • z)) ∧
      H '' raw = raw ∧
      ∀ p ∉ κ '' (C ×ˢ closedBall (0:E) k), p∈H '' rounded ↔ p∈raw := by
  classical
  obtain ⟨χ,off,one,rangeχ⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (I:=𝓘(ℝ,Y)) (n:=⊤) op.isClosed_compl compact.isClosed (disjoint_compl_left_iff_subset.mpr CV)
  let factor (y : Y) := 1-(1-k)*χ y
  have bounds (y : Y) : k ≤ factor y ∧ factor y ≤ 1 := by
    have h := rangeχ y
    change k ≤ 1-(1-k)*χ y ∧ 1-(1-k)*χ y ≤ 1
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr small) h.1,
      mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr h.2)]
  let F (y : Y) : E ≃ₘ[ℝ] E :=
    CompactRadialShrink.diffeomorph (hk.trans_le (bounds y).1) (bounds y).2
  have joint : ContDiff ℝ ∞ (fun p : Y × E => F p.1 p.2) := by
    have sf : ContDiff ℝ ∞ factor := contDiff_const.sub
      (contDiff_const.mul χ.contMDiff.contDiff)
    simpa only [F,CompactRadialShrink.diffeomorph_apply,Function.comp_def] using
      CompactRadialShrink.contDiff_radialMap_joint.comp ((sf.comp contDiff_fst).prodMk contDiff_snd)
  let D := SmoothDiffeomorphFamilyInverse.totalDiffeomorph F joint
  have Dapply (y : Y) (z : E) : D (y,z)=(y,CompactRadialShrink.radialMap (factor y) z) := by
    simp [D,F]
  have fix (p : Y × E) (hp : p ∉ closure V ×ˢ closedBall (0:E) 2) : D p=p := by
    rcases p with ⟨y,z⟩
    rw [Dapply]
    by_cases hy : y∈closure V
    · have hz : z∉closedBall (0:E) 2 := fun hz => hp ⟨hy,hz⟩
      rw [CompactRadialShrink.radialMap_large _ (le_of_lt (lt_of_not_ge (hz ∘ mem_closedBall_zero_iff.mpr)))]
    · have hχ : χ y=0 := off (fun h => hy (subset_closure h))
      simp [factor,hχ,CompactRadialShrink.radialMap,CompactRadialShrink.coefficient]
  obtain ⟨H,conj,idOff⟩ := exists_transplant_diffeomorph κ smooth inv
    (bounded.prod (isCompact_closedBall (0:E) 2)) box D fix
  have inner {y : Y} (hy : y∈C) {z : E} (hz : z∈closedBall (0:E) 1) :
      H (κ (y,z))=κ (y,k • z) := by
    rw [conj _ (box ⟨subset_closure (CV hy),closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) hz⟩),
      Dapply,CompactRadialShrink.radialMap_small _ (mem_closedBall_zero_iff.mp hz)]
    simp [factor,one hy]
  have rawIff (p : P) : H p∈raw ↔ p∈raw := by
    by_cases h : p∈κ '' (closure V ×ˢ closedBall (0:E) 2)
    · obtain ⟨⟨y,z⟩,mem,rfl⟩ := h
      rw [conj _ (box mem),Dapply]
      let t := CompactRadialShrink.coefficient (factor y) z
      have ht : 0<t ∧ t≤1 := by
        dsimp [t,CompactRadialShrink.coefficient]
        have tr := Real.smoothTransition.nonneg (‖z‖^2-1)
        have upper := Real.smoothTransition.le_one (‖z‖^2-1)
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr (bounds y).2) tr,
          mul_nonneg (sub_nonneg.mpr (bounds y).2) (sub_nonneg.mpr upper), (bounds y).1]
      exact cone y mem.1 z mem.2 t ht.1 ht.2
    · rw [idOff p h]
  refine ⟨H,idOff,fun _ hy _ hz => inner hy hz,?_,?_⟩
  · ext p
    change p ∈ H.toEquiv '' raw ↔ _
    rw [H.toEquiv.image_eq_preimage_symm]
    exact (rawIff (H.symm p)).symm.trans (by rw [H.apply_symm_apply])
  · intro p hp
    have outside : H.symm p ∉ κ '' (C ×ˢ closedBall (0:E) 1) := by
      rintro ⟨⟨y,z⟩,mem,eq⟩
      have eq' := congrArg H eq
      rw [inner mem.1 mem.2,H.apply_symm_apply] at eq'
      apply hp
      refine ⟨(y,k • z),⟨mem.1,mem_closedBall_zero_iff.mpr ?_⟩,eq'⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      nlinarith [mem_closedBall_zero_iff.mp mem.2]
    change p ∈ H.toEquiv '' rounded ↔ _
    rw [H.toEquiv.image_eq_preimage_symm]
    exact (agree _ outside).trans ((rawIff (H.symm p)).symm.trans (by rw [H.apply_symm_apply]))

/-- A single rescaling of the normal coordinates confines all changes to any
prescribed open neighborhood of the compact rim. On the shrunken disks the
rounded body's membership test is exactly the original test in rescaled
coordinates. Thus a sign condition known only near the rim can be used after
shrinking, even when the given rounding extends beyond that neighborhood. -/
theorem shrink_corner_rounding_into (κ : OpenPartialHomeomorph (Y × E) P)
    (smooth : ContDiffOn ℝ ∞ κ κ.source) (inv : ContDiffOn ℝ ∞ κ.symm κ.target)
    {C V : Set Y} (compact : IsCompact C) (op : IsOpen V) (CV : C ⊆ V)
    (bounded : IsCompact (closure V)) (box : closure V ×ˢ closedBall (0:E) 2 ⊆ κ.source)
    (raw rounded : Set P)
    (cone : ∀ y ∈ closure V, ∀ z ∈ closedBall (0:E) 2, ∀ t : ℝ, 0<t → t≤1 →
      (κ (y,t • z) ∈ raw ↔ κ (y,z) ∈ raw))
    (agree : ∀ p ∉ κ '' (C ×ˢ closedBall (0:E) 1), p ∈ rounded ↔ p ∈ raw)
    {U : Set P} (openU : IsOpen U) (rim : ∀ y∈C, κ (y,0)∈U) :
    ∃ (k : ℝ) (H : P ≃ₘ[ℝ] P), 0<k ∧ k≤1 ∧
      κ '' (C ×ˢ closedBall (0:E) k) ⊆ U ∧
      (∀ p ∉ κ '' (closure V ×ˢ closedBall (0:E) 2), H p=p) ∧
      H '' raw=raw ∧
      (∀ y∈C, ∀ z∈closedBall (0:E) 1, κ (y,k • z)∈H '' rounded ↔ κ (y,z)∈rounded) ∧
      (∀ p ∉ κ '' (C ×ˢ closedBall (0:E) k), p∈H '' rounded ↔ p∈raw) := by
  have rimSub : C ×ˢ ({0}:Set E) ⊆ κ.source ∩ κ ⁻¹' U := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    obtain rfl : z=0 := hz
    exact ⟨box ⟨subset_closure (CV hy),by simp⟩,rim y hy⟩
  obtain ⟨B,T,_,openT,CB,zeroT,inside⟩ := generalized_tube_lemma compact isCompact_singleton
    (κ.isOpen_inter_preimage openU) rimSub
  obtain ⟨δ,pos,ballT⟩ := Metric.mem_nhds_iff.mp (openT.mem_nhds (zeroT (mem_singleton 0)))
  let k := min 1 (δ/2)
  have hk : 0<k := lt_min zero_lt_one (half_pos pos)
  have small : k≤1 := min_le_left _ _
  obtain ⟨H,off,scale,rawEq,out⟩ := exists_shrink_corner_rounding κ smooth inv compact op CV
    bounded box raw rounded cone agree hk small
  refine ⟨k,H,hk,small,?_,off,rawEq,?_,out⟩
  · rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
    have lt : k<δ := (min_le_right _ _).trans_lt (half_lt_self pos)
    exact (inside ⟨CB hy,ballT (closedBall_subset_ball lt hz)⟩).2
  · intro y hy z hz
    rw [← scale y hy z hz]
    exact H.injective.mem_set_image

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.exists_shrink_corner_rounding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.shrink_corner_rounding_into] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
