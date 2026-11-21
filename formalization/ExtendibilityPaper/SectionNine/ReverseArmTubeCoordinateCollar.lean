import ExtendibilityPaper.SectionNine.ReverseArmTubeCoordinateModel

/-! # The two face collars in normal form

The lower cut ball about a pole `e` and the upper cut ball about `-e` are
both described in the one model `normalHyperplane e × ℝ`. The lower frame
is the orthogonal frame of `e`. The upper frame is the same frame after the
reflection of the height. Membership in the cut body depends only on the
norm of the horizontal part and on the height, so the upper frame carries
the cut body onto the cut ball about `-e`, although that ball is defined
through the hyperplane of `-e`.

For a frame `L`, round coordinates `Θ` of the core and a linear isometry
`co` of the hyperplane with a base space, the collar is

`(s,x) ↦ Θ (L (κ (r co⁻¹ x, a (r co⁻¹ x) - s)))`.

Both collars use the same exit time `a` and the same isometry `co`, so the
transverse coordinates of the two faces agree on the common hyperplane. For
an enlarged hole `I` with material set the image of the cut body under the
frame, the zero slice over the closed unit disk lies on the frontier of
`I`, and small positive parameters stay off the open hole. Only the
relation `CutHole` between the hole and its enlargement is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmTube
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.ReverseArmSourceCut

section Congr
variable {Y Y' : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Y']
  [InnerProductSpace ℝ Y']

/-- Membership in the cut body depends only on the norm of the horizontal
part and on the height. -/
theorem mem_cutBody_congr {c η : ℝ} {q : Y × ℝ} {q' : Y' × ℝ} (h1 : ‖q.1‖ = ‖q'.1‖)
    (h2 : q.2 = q'.2) : q ∈ cutBody c η ↔ q' ∈ cutBody c η := by
  have e1 : (polarInverse q).2 = (polarInverse q').2 := by
    change (‖q.1‖ ^ 2 + (1 + q.2) ^ 2) / (2 * (1 + q.2)) =
      (‖q'.1‖ ^ 2 + (1 + q'.2) ^ 2) / (2 * (1 + q'.2))
    rw [h1, h2]
  have e2 : ‖(polarInverse q).1‖ = ‖(polarInverse q').1‖ := by
    change ‖(1 + q.2)⁻¹ • q.1‖ = ‖(1 + q'.2)⁻¹ • q'.1‖
    rw [norm_smul, norm_smul, h1, h2]
  have key : cutFun c η (polarInverse q) = cutFun c η (polarInverse q') := by
    change smoothMaximum η ((polarInverse q).2 - 1)
      (2 * (polarInverse q).2 / (1 + ‖(polarInverse q).1‖ ^ 2) - 1 + c) =
        smoothMaximum η ((polarInverse q').2 - 1)
          (2 * (polarInverse q').2 / (1 + ‖(polarInverse q').1‖ ^ 2) - 1 + c)
    rw [e1, e2]
  change (‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 ∧ (q.2 ≤ -c - η ∨ cutFun c η (polarInverse q) ≤ 0)) ↔
    (‖q'.1‖ ^ 2 + q'.2 ^ 2 ≤ 1 ∧ (q'.2 ≤ -c - η ∨ cutFun c η (polarInverse q') ≤ 0))
  rw [h1, h2, key]

end Congr

section Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : E) (he : ‖e‖ = 1)

/-- The reflection of the height. -/
def mirror (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : (Y × ℝ) ≃L[ℝ] (Y × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ Y ℝ).prod (-ContinuousLinearMap.snd ℝ Y ℝ))
    ((ContinuousLinearMap.fst ℝ Y ℝ).prod (-ContinuousLinearMap.snd ℝ Y ℝ))
    (fun q => by
      apply Prod.ext
      · rfl
      · change -(-q.2) = q.2
        ring)
    (fun q => by
      apply Prod.ext
      · rfl
      · change -(-q.2) = q.2
        ring)

@[simp] theorem mirror_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (q : Y × ℝ) :
    mirror Y q = (q.1,-q.2) := rfl

/-- The frame of the upper cut ball: the orthogonal frame of the pole after
the reflection of the height. -/
def upperFrame : (normalHyperplane e × ℝ) ≃L[ℝ] E :=
  (mirror (normalHyperplane e)).trans (normalFrame e he)

theorem upperFrame_apply (q : normalHyperplane e × ℝ) :
    upperFrame e he q = normalFrame e he ((q.1,-q.2) : normalHyperplane e × ℝ) := rfl

theorem upperFrame_norm_sq (q : normalHyperplane e × ℝ) :
    ‖upperFrame e he q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
  rw [upperFrame_apply, normalFrame_norm_sq]
  change ‖q.1‖ ^ 2 + (-q.2) ^ 2 = _
  rw [neg_sq]

theorem lowerFrame_mem_cutBall {c η : ℝ} (q : normalHyperplane e × ℝ) :
    normalFrame e he q ∈ cutBall e he c η ↔ q ∈ cutBody c η := by
  change (normalFrame e he).symm (normalFrame e he q) ∈ cutBody c η ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The upper frame carries the cut body onto the cut ball about the
opposite pole. -/
theorem upperFrame_mem_cutBall {c η : ℝ} (hne : ‖-e‖ = 1) (q : normalHyperplane e × ℝ) :
    upperFrame e he q ∈ cutBall (-e) hne c η ↔ q ∈ cutBody c η := by
  have hz : ⟪e,(q.1 : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.1.property
  have value : upperFrame e he q = (q.1 : E) + (-q.2) • e := rfl
  have hin : ⟪-e,upperFrame e he q⟫_ℝ = q.2 := by
    rw [value, inner_neg_left, inner_add_right, inner_smul_right, hz, real_inner_self_eq_norm_sq,
      he]
    ring
  have hproj : ((projectionToHyperplane (-e) hne (upperFrame e he q) : normalHyperplane (-e)) : E) =
      (q.1 : E) := by
    rw [coe_projectionToHyperplane, horizontalProjection_apply, hin, value]
    simp
  have n1 : ‖projectionToHyperplane (-e) hne (upperFrame e he q)‖ = ‖q.1‖ :=
    congrArg norm hproj
  change (normalFrame (-e) hne).symm (upperFrame e he q) ∈ cutBody c η ↔ _
  exact mem_cutBody_congr n1 hin

end Frame

section Chart
variable {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A model collar read through a frame, round coordinates of the core and
a linear isometry of the base. -/
def frameCollar (K : OpenPartialHomeomorph (ℝ × Y) (Y × ℝ)) (L : (Y × ℝ) ≃L[ℝ] E)
    (Θ : E ≃ₘ[ℝ] E) (co : Y ≃ₗᵢ[ℝ] X) : OpenPartialHomeomorph (ℝ × X) E :=
  ((Homeomorph.refl ℝ).prodCongr co.symm.toHomeomorph).toOpenPartialHomeomorph.trans
    (K.trans (L.toHomeomorph.toOpenPartialHomeomorph.trans
      Θ.toHomeomorph.toOpenPartialHomeomorph))

variable (K : OpenPartialHomeomorph (ℝ × Y) (Y × ℝ)) (L : (Y × ℝ) ≃L[ℝ] E) (Θ : E ≃ₘ[ℝ] E)
  (co : Y ≃ₗᵢ[ℝ] X)

theorem frameCollar_apply (p : ℝ × X) :
    frameCollar K L Θ co p = Θ (L (K ((p.1,co.symm p.2) : ℝ × Y))) := rfl

theorem frameCollar_symm_apply (z : E) :
    (frameCollar K L Θ co).symm z =
      (((K.symm (L.symm (Θ.symm z))).1,co (K.symm (L.symm (Θ.symm z))).2) : ℝ × X) := rfl

theorem frameCollar_source :
    (frameCollar K L Θ co).source = {p | ((p.1,co.symm p.2) : ℝ × Y) ∈ K.source} := by
  ext p
  simp [frameCollar]
  rfl

theorem frameCollar_target :
    (frameCollar K L Θ co).target = {z | L.symm (Θ.symm z) ∈ K.target} := by
  ext z
  simp [frameCollar]

theorem contDiffOn_frameCollar (sK : ContDiffOn ℝ ∞ K K.source) :
    ContDiffOn ℝ ∞ (frameCollar K L Θ co) (frameCollar K L Θ co).source := by
  have sA : ContDiff ℝ ∞ fun p : ℝ × X => ((p.1,co.symm p.2) : ℝ × Y) :=
    contDiff_fst.prodMk (co.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  rw [frameCollar_source]
  exact (Θ.contDiff.comp L.contDiff).comp_contDiffOn (sK.comp sA.contDiffOn (fun p hp => hp))

theorem contDiffOn_frameCollar_symm (sK : ContDiffOn ℝ ∞ K.symm K.target) :
    ContDiffOn ℝ ∞ (frameCollar K L Θ co).symm (frameCollar K L Θ co).target := by
  have sA : ContDiff ℝ ∞ fun q : ℝ × Y => ((q.1,co q.2) : ℝ × X) :=
    contDiff_fst.prodMk (co.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  rw [frameCollar_target]
  exact sA.comp_contDiffOn
    (sK.comp (L.symm.contDiff.comp Θ.symm.contDiff).contDiffOn (fun z hz => hz))

end Chart

section Face
variable {d : ℕ} [NeZero d] {Y X : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {G I : SmoothDiskEmbedding d} {Θ : Ambient d ≃ₘ[ℝ] Ambient d} {M : Set (Ambient d)}
  {c η r : ℝ} {a : Y → ℝ} (L : (Y × ℝ) ≃L[ℝ] Ambient d) (co : Y ≃ₗᵢ[ℝ] X)

/-- The collar of a face in normal form. -/
def faceCollar (Θ : Ambient d ≃ₘ[ℝ] Ambient d) (hr : 0 < r) (E : CutExit c η a) :
    OpenPartialHomeomorph (ℝ × X) (Ambient d) :=
  frameCollar (modelCollar r hr a E.smooth) L Θ co

theorem faceCollar_apply (hr : 0 < r) (E : CutExit c η a) (p : ℝ × X) :
    faceCollar L co Θ hr E p =
      Θ (L (polarMap ((r • co.symm p.2,a (r • co.symm p.2) - p.1) : Y × ℝ))) := rfl

/-- A point of the closed unit disk of the base gives an exit direction. -/
theorem base_direction_mem (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η))) (hθ0 : 0 ≤ c + η)
    (hθ : c + η ≤ 1 / 8) {x : X} (hx : x ∈ closedBall (0 : X) 1) :
    r • co.symm x ∈ exitDirections (Y := Y) := by
  rw [mem_exitDirections, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr2, co.symm.norm_map]
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have bound : (1 + (c + η)) / (1 - (c + η)) ≤ 9 / 7 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have pos : 0 ≤ (1 + (c + η)) / (1 - (c + η)) := div_nonneg (by linarith) (by linarith)
  nlinarith

theorem faceCollar_cover (hr : 0 < r) (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η)))
    (hθ0 : 0 ≤ c + η) (hθ : c + η ≤ 1 / 8) (E : CutExit c η a) :
    ({0} : Set ℝ) ×ˢ closedBall (0 : X) 1 ⊆ (faceCollar L co Θ hr E).source := by
  rintro ⟨s,x⟩ ⟨hs,hx⟩
  have s0 : s = 0 := hs
  subst s0
  have dir := base_direction_mem co hr2 hθ0 hθ hx
  change ((0,x) : ℝ × X) ∈ (frameCollar (modelCollar r hr a E.smooth) L Θ co).source
  rw [frameCollar_source]
  change ((0,co.symm x) : ℝ × Y) ∈ (modelCollar r hr a E.smooth).source
  rw [modelCollar_source]
  refine ⟨dir,?_⟩
  change (0 : ℝ) < a (r • co.symm x) - 0
  linarith [(E.range _ dir).1]

theorem contDiffOn_faceCollar (hr : 0 < r) (E : CutExit c η a) :
    ContDiffOn ℝ ∞ (faceCollar L co Θ hr E) (faceCollar L co Θ hr E).source :=
  contDiffOn_frameCollar _ L Θ co (contDiffOn_modelCollar r hr a E.smooth)

theorem contDiffOn_faceCollar_symm (hr : 0 < r) (E : CutExit c η a) :
    ContDiffOn ℝ ∞ (faceCollar L co Θ hr E).symm (faceCollar L co Θ hr E).target :=
  contDiffOn_frameCollar_symm _ L Θ co (contDiffOn_modelCollar_symm r hr a E.smooth)

variable (hnorm : ∀ q : Y × ℝ, ‖L q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2)
  (hM : ∀ q : Y × ℝ, L q ∈ M ↔ q ∈ cutBody c η) (H : CutHole G I Θ M)

include hM H in
/-- Small positive parameters of the collar stay off the open hole. -/
theorem faceCollar_side (hr : 0 < r) (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η)))
    (hθ0 : 0 ≤ c + η) (hθ : c + η ≤ 1 / 8) (E : CutExit c η a) {x : X}
    (hx : x ∈ closedBall (0 : X) 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), faceCollar L co Θ hr E (t,x) ∉ interior I.image := by
  have dir := base_direction_mem co hr2 hθ0 hθ hx
  have ra := E.range _ dir
  have gap : (0 : ℝ) < a (r • co.symm x) - (1 - (c + η)) / 4 := by linarith [ra.1]
  filter_upwards [Ioo_mem_nhdsGT gap] with t ht
  rw [faceCollar_apply]
  intro inInt
  have mem : polarMap ((r • co.symm x,a (r • co.symm x) - t) : Y × ℝ) ∈ cutBody c η :=
    (E.cut _ dir _ ⟨by linarith [ht.2],by linarith [ht.1,ra.2]⟩).mpr (by linarith [ht.1])
  exact disjoint_left.mp H.kept inInt ⟨_,(hM _).mpr mem,rfl⟩

include hnorm hM H in
/-- The zero slice of the collar over the closed unit disk lies on the
frontier of the enlarged hole. -/
theorem faceCollar_face (hr : 0 < r) (hr2 : r ^ 2 = (1 + (c + η)) / (1 - (c + η)))
    (hθ0 : 0 ≤ c + η) (hθ : c + η ≤ 1 / 8) (E : CutExit c η a) {x : X}
    (hx : x ∈ closedBall (0 : X) 1) : faceCollar L co Θ hr E (0,x) ∈ frontier I.image := by
  have ratioPos : 0 < (1 + (c + η)) / (1 - (c + η)) := div_pos (by linarith) (by linarith)
  have inSource : ∀ x' ∈ closedBall (0 : X) 1,
      ((0,x') : ℝ × X) ∈ (faceCollar L co Θ hr E).source := fun x' hx' =>
    faceCollar_cover L co hr hr2 hθ0 hθ E ⟨rfl,hx'⟩
  -- the face is material
  have notInt : faceCollar L co Θ hr E (0,x) ∉ interior I.image := by
    have dir := base_direction_mem co hr2 hθ0 hθ hx
    have ra := E.range _ dir
    rw [faceCollar_apply]
    intro inInt
    have mem : polarMap ((r • co.symm x,a (r • co.symm x) - 0) : Y × ℝ) ∈ cutBody c η :=
      (E.cut _ dir _ ⟨by linarith [ra.1],by linarith [ra.2]⟩).mpr (by linarith)
    exact disjoint_left.mp H.kept inInt ⟨_,(hM _).mpr mem,rfl⟩
  refine ⟨subset_closure ?_,notInt⟩
  -- over the open disk the face is a limit of removed points
  have open_disk : ∀ x' ∈ ball (0 : X) 1, faceCollar L co Θ hr E (0,x') ∈ I.image := by
    intro x' hx'
    have hx'c : x' ∈ closedBall (0 : X) 1 := ball_subset_closedBall hx'
    have dir := base_direction_mem co hr2 hθ0 hθ hx'c
    have ra := E.range _ dir
    have lt1 : a (r • co.symm x') < 1 := by
      apply (E.rim _ dir).mpr
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr2, co.symm.norm_map]
      have h1 : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
      have h2 : ‖x'‖ ^ 2 < 1 := by nlinarith [norm_nonneg x']
      exact mul_lt_of_lt_one_right ratioPos h2
    have contCol : ContinuousAt (fun t : ℝ => faceCollar L co Θ hr E ((t,x') : ℝ × X)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => ((t,x') : ℝ × X))
        ((faceCollar L co Θ hr E).continuousAt (inSource x' hx'c))
        (continuous_id.prodMk continuous_const).continuousAt
    have lim : Tendsto (fun t : ℝ => faceCollar L co Θ hr E ((t,x') : ℝ × X)) (𝓝[<] (0 : ℝ))
        (𝓝 (faceCollar L co Θ hr E (0,x'))) := contCol.tendsto.mono_left nhdsWithin_le_nhds
    have gap : -(1 - a (r • co.symm x')) < (0 : ℝ) := by linarith
    have ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), faceCollar L co Θ hr E ((t,x') : ℝ × X) ∈ I.image := by
      filter_upwards [Ioo_mem_nhdsLT gap] with t ht
      rw [faceCollar_apply]
      apply interior_subset
      apply H.removed
      have τle : a (r • co.symm x') - t ≤ 1 := by linarith [ht.1]
      have τgt : a (r • co.symm x') < a (r • co.symm x') - t := by linarith [ht.2]
      have σpos : 0 < polarScale ((r • co.symm x',a (r • co.symm x') - t) : Y × ℝ) :=
        polarScale_pos (show (0 : ℝ) < a (r • co.symm x') - t by linarith [ra.1])
      refine ⟨_,⟨?_,?_⟩,rfl⟩
      · rw [mem_closedBall_zero_iff]
        have sq : ‖L (polarMap ((r • co.symm x',a (r • co.symm x') - t) : Y × ℝ))‖ ^ 2 ≤ 1 := by
          rw [hnorm, polarMap_norm_sq]
          have : (a (r • co.symm x') - t) - 1 ≤ 0 := by linarith
          change 1 + 2 * polarScale ((r • co.symm x',a (r • co.symm x') - t) : Y × ℝ) *
            ((a (r • co.symm x') - t) - 1) ≤ 1
          nlinarith
        nlinarith [norm_nonneg (L (polarMap ((r • co.symm x',a (r • co.symm x') - t) : Y × ℝ)))]
      · intro inM
        have mem := (hM _).mp inM
        have le := (E.cut _ dir _ ⟨by linarith [ra.1],by linarith⟩).mp mem
        linarith
    exact I.isClosed_image.mem_of_tendsto lim ev
  -- the closed disk is the closure of the open disk
  have inClosure : x ∈ closure (ball (0 : X) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact hx
  have contX : ContinuousWithinAt (fun x' : X => faceCollar L co Θ hr E ((0,x') : ℝ × X))
      (ball (0 : X) 1) x :=
    (ContinuousAt.comp (f := fun x' : X => ((0,x') : ℝ × X))
      ((faceCollar L co Θ hr E).continuousAt (inSource x hx))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have img := contX.mem_closure_image inClosure
  have sub : (fun x' : X => faceCollar L co Θ hr E ((0,x') : ℝ × X)) '' ball (0 : X) 1 ⊆
      I.image := by
    rintro _ ⟨x',hx',rfl⟩
    exact open_disk x' hx'
  exact closure_minimal sub I.isClosed_image img

end Face

end ExtendibilityPaper.SectionNine.ReverseArmTube

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseArmTube.mem_cutBody_congr,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.upperFrame_mem_cutBall,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.frameCollar,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.contDiffOn_frameCollar,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.contDiffOn_frameCollar_symm,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.faceCollar_cover,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.faceCollar_side,
      ``ExtendibilityPaper.SectionNine.ReverseArmTube.faceCollar_face] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmTube.faceCollar_face
