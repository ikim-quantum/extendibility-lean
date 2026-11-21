import ExtendibilityPaper.SectionNine.MergingNativeLinkEvert

/-!
# The everted exterior of a smooth disk

For an eversion with parameters `EvertParams q g₀ g₁ δ` in the ambient
space:

* `EvertParams.norm_pushOut_ge`, `EvertParams.pushOut_surjective`: the push
  is proper, hence a bijection of the ambient space.
* `EvertParams.everted_exterior_eq`: the image by `sphereInv ∘ squeeze` of
  the inverted complement of `pushOut '' S`, with the origin, is the image
  of the complement of `S` by the eversion, with one point.
* `EvertParams.exists_everted_exterior`: for a smooth disk `K₀` whose
  frontier is pushed out of the open unit ball and one of whose interior
  points is pushed into it, the eversion of the complement of the interior
  of `K₀`, with that point, is a smooth disk. This is the construction of
  the holes of `MergingNativeRoundSourceHole` for any such disk.
* `EvertParams.evert_height_pos`, `EvertParams.pushOut_le_of_evert_le`,
  `EvertParams.pole_point`, `EvertParams.evert_ne_pole_point`: the position
  of everted points.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

section Position
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {q : X} {g₀ g₁ δ : ℝ}
  (P : EvertParams q g₀ g₁ δ)
include P

/-- An everted point not pushed into the open ball is on the side of the
pole. -/
theorem EvertParams.evert_height_pos {x : X} (h : 1 ≤ ‖pushOut q g₀ g₁ δ x‖) :
    0 < ⟪q,evert q g₀ g₁ δ x⟫_ℝ := by
  have inv : ‖sphereInv (pushOut q g₀ g₁ δ x)‖ ≤ 1 := by
    rw [norm_sphereInv]
    exact inv_le_one_of_one_le₀ h
  have ne := P.squeeze_ne_zero inv
  unfold evert
  rw [inner_sphereInv]
  exact div_pos (P.squeeze_ball inv).1 (pow_pos (norm_pos_iff.mpr ne) 2)

/-- An everted point in the closed unit ball is the eversion of a point
pushed into the closed unit ball. -/
theorem EvertParams.pushOut_le_of_evert_le {x : X} (h : ‖evert q g₀ g₁ δ x‖ ≤ 1) :
    ‖pushOut q g₀ g₁ δ x‖ ≤ 1 := by
  by_contra lt
  linarith [(P.evert_outside (lt_of_not_ge lt)).1]

/-- The image of the point at infinity is outside the closed unit ball, on
the side of the pole. -/
theorem EvertParams.pole_point :
    1 < ‖sphereInv (squeeze q g₀ g₁ (0 : X))‖ ∧
      0 < ⟪q,sphereInv (squeeze q g₀ g₁ (0 : X))⟫_ℝ := by
  have zero : ‖(0 : X)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have lt : ‖(0 : X)‖ < 1 := by rw [norm_zero]; exact one_pos
  have ne := P.squeeze_ne_zero zero
  constructor
  · rw [norm_sphereInv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ne)).mpr ((P.squeeze_ball zero).2 lt)
  · rw [inner_sphereInv]
    exact div_pos (P.squeeze_ball zero).1 (pow_pos (norm_pos_iff.mpr ne) 2)

/-- An everted point not pushed into the open ball is not the image of the
point at infinity. -/
theorem EvertParams.evert_ne_pole_point {x : X} (h : 1 ≤ ‖pushOut q g₀ g₁ δ x‖) :
    evert q g₀ g₁ δ x ≠ sphereInv (squeeze q g₀ g₁ (0 : X)) := by
  have hp : pushOut q g₀ g₁ δ x ≠ 0 := P.pushOut_ne_zero h
  have inv : ‖sphereInv (pushOut q g₀ g₁ δ x)‖ ≤ 1 := by
    rw [norm_sphereInv]
    exact inv_le_one_of_one_le₀ h
  have zero : ‖(0 : X)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  intro eq
  unfold evert at eq
  have sq := sphereInv_inj (P.squeeze_ne_zero inv) (P.squeeze_ne_zero zero) eq
  exact sphereInv_ne_zero hp (P.squeeze_injective sq)

/-- The push grows at least linearly. -/
theorem EvertParams.norm_pushOut_ge (x : X) : g₀ * ‖x‖ - 2 ≤ ‖pushOut q g₀ g₁ δ x‖ := by
  have wb := P.weight_bounds (‖x‖^2)
  have ny : g₀ * ‖x‖ ≤ ‖radialScale (radialWeight g₀ δ) x‖ := by
    rw [norm_radialScale x (P.pos.le.trans wb.1)]
    exact mul_le_mul_of_nonneg_right wb.1 (norm_nonneg x)
  have one := P.one_le_pushFactor ⟪q,radialScale (radialWeight g₀ δ) x⟫_ℝ
  have val : pushFactor g₀ g₁ ⟪q,radialScale (radialWeight g₀ δ) x⟫_ℝ •
      (radialScale (radialWeight g₀ δ) x - q) = pushOut q g₀ g₁ δ x - q := by
    unfold pushOut poleScale
    abel
  have h1 : ‖pushFactor g₀ g₁ ⟪q,radialScale (radialWeight g₀ δ) x⟫_ℝ •
      (radialScale (radialWeight g₀ δ) x - q)‖ ≤ ‖pushOut q g₀ g₁ δ x‖ + ‖q‖ := by
    rw [val]
    exact norm_sub_le _ _
  rw [norm_smul,Real.norm_of_nonneg (by linarith),P.unit] at h1
  have h2 : ‖radialScale (radialWeight g₀ δ) x‖ - 1 ≤ ‖radialScale (radialWeight g₀ δ) x - q‖ := by
    have := norm_sub_norm_le (radialScale (radialWeight g₀ δ) x) q
    rw [P.unit] at this
    exact this
  have h3 : ‖radialScale (radialWeight g₀ δ) x - q‖ ≤
      pushFactor g₀ g₁ ⟪q,radialScale (radialWeight g₀ δ) x⟫_ℝ *
        ‖radialScale (radialWeight g₀ δ) x - q‖ := le_mul_of_one_le_left (norm_nonneg _) one
  linarith

end Position

section Disk
variable {d : ℕ} {q : Ambient d} {g₀ g₁ δ : ℝ} (P : EvertParams q g₀ g₁ δ)
include P

/-- **The push is onto.** -/
theorem EvertParams.pushOut_surjective : Surjective (pushOut q g₀ g₁ δ) := by
  have cont : Continuous (pushOut q g₀ g₁ δ) := P.contDiff_pushOut.continuous
  have openR : IsOpen (range (pushOut q g₀ g₁ δ)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,rfl⟩
    have strict : HasStrictFDerivAt (pushOut q g₀ g₁ δ) (fderiv ℝ (pushOut q g₀ g₁ δ) x) x :=
      P.contDiff_pushOut.contDiffAt.hasStrictFDerivAt (by simp)
    have surj : Surjective (fderiv ℝ (pushOut q g₀ g₁ δ) x) :=
      (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (pushOut q g₀ g₁ δ) x).toLinearMap)).mp (P.pushOut_regular x)
    have nh := strict.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)
    rw [← nh,← image_univ]
    exact image_mem_map univ_mem
  have closedR : IsClosed (range (pushOut q g₀ g₁ δ)) := by
    apply isClosed_of_closure_subset
    intro z hz
    have compactImg : IsCompact (pushOut q g₀ g₁ δ '' closedBall 0 ((‖z‖ + 3)/g₀)) :=
      (isCompact_closedBall 0 _).image cont
    have mem : z ∈ closure (pushOut q g₀ g₁ δ '' closedBall 0 ((‖z‖ + 3)/g₀)) := by
      rw [Metric.mem_closure_iff] at hz ⊢
      intro ε hε
      obtain ⟨_,⟨x,rfl⟩,hx⟩ := hz (min ε 1) (lt_min hε one_pos)
      refine ⟨pushOut q g₀ g₁ δ x,⟨x,?_,rfl⟩,hx.trans_le (min_le_left _ _)⟩
      have near : dist z (pushOut q g₀ g₁ δ x) < 1 := hx.trans_le (min_le_right _ _)
      have bound : ‖pushOut q g₀ g₁ δ x‖ ≤ ‖z‖ + 1 := by
        have tri := norm_sub_le z (z - pushOut q g₀ g₁ δ x)
        rw [sub_sub_cancel,← dist_eq_norm] at tri
        linarith
      have low := P.norm_pushOut_ge x
      rw [mem_closedBall_zero_iff,le_div_iff₀ P.pos]
      linarith
    rw [compactImg.isClosed.closure_eq] at mem
    exact image_subset_range _ _ mem
  have all := IsClopen.eq_univ ⟨closedR,openR⟩ (range_nonempty (pushOut q g₀ g₁ δ))
  intro z
  have : z ∈ range (pushOut q g₀ g₁ δ) := by
    rw [all]
    exact mem_univ z
  exact this

/-- **The everted complement of a set.** -/
theorem EvertParams.everted_exterior_eq (S : Set (Ambient d)) :
    (sphereInv (X := Ambient d) ∘ squeeze q g₀ g₁) ''
        (sphereInv '' (pushOut q g₀ g₁ δ '' S)ᶜ ∪ {0}) =
      evert q g₀ g₁ δ '' Sᶜ ∪ {sphereInv (squeeze q g₀ g₁ (0 : Ambient d))} := by
  have bij : Bijective (pushOut q g₀ g₁ δ) := ⟨P.pushOut_injective,P.pushOut_surjective⟩
  rw [← image_compl_eq bij,image_union,image_singleton,image_image,image_image]
  rfl

variable [NeZero d]

/-- **The everted exterior of a smooth disk is a smooth disk**, when the
frontier of the disk is pushed out of the open unit ball and one interior
point is pushed into it. -/
theorem EvertParams.exists_everted_exterior (K₀ : SmoothDiskEmbedding d)
    (front : ∀ p ∈ frontier K₀.image, 1 ≤ ‖pushOut q g₀ g₁ δ p‖)
    (inner : ∃ p ∈ interior K₀.image, ‖pushOut q g₀ g₁ δ p‖ < 1) :
    ∃ E : SmoothDiskEmbedding d,
      E.image = evert q g₀ g₁ δ '' (interior K₀.image)ᶜ ∪
        {sphereInv (squeeze q g₀ g₁ (0 : Ambient d))} := by
  obtain ⟨K,hK⟩ := exists_disk_comp K₀ (pushOut q g₀ g₁ δ)
    (fun y _ => P.contDiff_pushOut.contDiffAt) (fun y _ => P.pushOut_regular y)
    P.pushOut_injective.injOn
  have Kfront : frontier K.image = pushOut q g₀ g₁ δ '' frontier K₀.image :=
    disk_comp_frontier hK
  have Kint : interior K.image = pushOut q g₀ g₁ δ '' interior K₀.image :=
    disk_comp_interior hK P.pushOut_injective.injOn
  have ballIn : ball (0 : Ambient d) 1 ⊆ interior K.image := by
    have conn : IsPreconnected (ball (0 : Ambient d) 1) := (convex_ball _ _).isPreconnected
    have cover : ball (0 : Ambient d) 1 ⊆ interior K.image ∪ K.imageᶜ := by
      intro z hz
      by_cases zk : z ∈ K.image
      · left
        by_contra out
        have onF : z ∈ frontier K.image := ⟨subset_closure zk,out⟩
        rw [Kfront] at onF
        obtain ⟨p,hp,rfl⟩ := onF
        have := front p hp
        rw [mem_ball_zero_iff] at hz
        linarith
      · exact Or.inr zk
    rcases conn.subset_or_subset isOpen_interior K.isClosed_image.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) cover with all|none
    · exact all
    · obtain ⟨p,hp,lt⟩ := inner
      have mem : pushOut q g₀ g₁ δ p ∈ interior K.image := by
        rw [Kint]
        exact mem_image_of_mem _ hp
      exact (none (mem_ball_zero_iff.mpr lt) (interior_subset mem)).elim
  obtain ⟨E,Eimage,-,-⟩ := exists_inverted_exterior K (ballIn (mem_ball_self one_pos))
  have Esub : E.image ⊆ closedBall (0 : Ambient d) 1 := by
    intro z hz
    rw [Eimage] at hz
    rw [mem_closedBall_zero_iff]
    rcases hz with ⟨u,hu,rfl⟩|hz
    · rw [norm_sphereInv]
      have big : 1 ≤ ‖u‖ := by
        by_contra lt
        exact hu (ballIn (mem_ball_zero_iff.mpr (lt_of_not_ge lt)))
      exact inv_le_one_of_one_le₀ big
    · rw [mem_singleton_iff.mp hz,norm_zero]
      exact zero_le_one
  have hfInj : InjOn (sphereInv (X := Ambient d) ∘ squeeze q g₀ g₁)
      (closedBall (0 : Ambient d) 1) := by
    intro z hz z' hz' eq
    exact P.squeeze_injective (sphereInv_inj
      (P.squeeze_ne_zero (mem_closedBall_zero_iff.mp hz))
      (P.squeeze_ne_zero (mem_closedBall_zero_iff.mp hz')) eq)
  have hfSmooth : ∀ z ∈ E.image,
      ContDiffAt ℝ ∞ (sphereInv (X := Ambient d) ∘ squeeze q g₀ g₁) z := fun z hz =>
    ContDiffAt.comp (g := sphereInv (X := Ambient d)) (f := squeeze q g₀ g₁) z
      (contDiffAt_sphereInv (P.squeeze_ne_zero (mem_closedBall_zero_iff.mp (Esub hz))))
      P.contDiff_squeeze.contDiffAt
  have hfRegular : ∀ z ∈ E.image,
      Injective (fderiv ℝ (sphereInv (X := Ambient d) ∘ squeeze q g₀ g₁) z) := fun z hz =>
    injective_fderiv_comp
      ((contDiffAt_sphereInv
        (P.squeeze_ne_zero (mem_closedBall_zero_iff.mp (Esub hz)))).differentiableAt (by simp))
      ((P.contDiff_squeeze.differentiable (by simp)) z)
      (sphereInv_fderiv_injective (P.squeeze_ne_zero (mem_closedBall_zero_iff.mp (Esub hz))))
      (P.squeeze_regular z)
  obtain ⟨Ed,hEd⟩ := exists_disk_comp E (sphereInv (X := Ambient d) ∘ squeeze q g₀ g₁)
    hfSmooth hfRegular (hfInj.mono Esub)
  refine ⟨Ed,?_⟩
  rw [disk_comp_image hEd,Eimage,Kint]
  exact P.everted_exterior_eq _

end Disk

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_height_pos,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.pushOut_le_of_evert_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.pole_point,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.evert_ne_pole_point,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.pushOut_surjective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.everted_exterior_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.EvertParams.exists_everted_exterior] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
