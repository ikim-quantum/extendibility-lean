import ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
import ExtendibilityPaper.SectionNine.ReverseArmMetricTameLevel

/-! # The default hole of a completed arm is a tame smooth disk

The local reach theorem for a smooth-maximum rounding and the local tameness
criterion for a disk bounded by a level are applied to the defining function
of the default hole. On the ball of radius `a/8` about every point of its
zero level the cap functional and the slab functional are `1`-Lipschitz and
their derivatives are Lipschitz with constant `(6 + 4C)/a`, where `C` is the
constant of the smooth maximum. With the ascent rate `1/8` this gives the
normal tube and the curvature bound of the level at the radius
`a/(32*(6 + 20C))`.

Every smooth disk bounded by that level is therefore tame at this radius. In
particular the disk parametrizing the default hole is, and both completed
arms of Theorem 9.13 hold with two tame smooth holes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 80000
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace Manifold NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel RoundBall MicroRecipe
  ReverseParallelCore ReverseCompletedArm ReverseCompletedArmTameness ReverseArmPhysicalDefiners
  ReverseArmHeightWall ReverseArmMetricLevel

/-- The tame radius of the default hole of thickness `a`. -/
def defaultTameRadius (a : ℝ) : ℝ := a/(32*(6 + 20*(smoothMaximumDerivativeConstant : ℝ)))

theorem defaultTameRadius_pos {a : ℝ} (ha : 0 < a) : 0 < defaultTameRadius a := by
  have hC := smoothMaximumDerivativeConstant.coe_nonneg
  unfold defaultTameRadius
  positivity

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (n : Ambient d) (hn : ‖n‖ = 1)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hreach : HasReach (nearPatch F n) R)
variable {a : ℝ} (ha : 0 < a)

section Level

include hn hTube in
/-- Every point of the level of the default hole is at distance between
`15a/16` and `3a/2 + a/1024` from the near patch. -/
theorem default_level_bounds (hR : 12*a ≤ R) {x : Ambient d}
    (hx : defaultFunctional F n a ha x = 0) :
    15*a/16 ≤ infDist x (nearPatch F n) ∧ infDist x (nearPatch F n) ≤ 3*a/2 + a/1024 := by
  have hη := clipWidth_pos ha
  have hσ := capKernel_pos ha
  have hσeq : capKernel a = a/1024 := rfl
  have hηeq : clipWidth a = a/8 := rfl
  have hx' : smoothMaximum (clipWidth a) (capFunctional F n a ha x) (slabFunctional F a x) = 0 := hx
  have hmax := max_le_smoothMaximum hη (capFunctional F n a ha x) (slabFunctional F a x)
  have hupper := smoothMaximum_le_max_add hη (capFunctional F n a ha x) (slabFunctional F a x)
  rw [hx'] at hmax hupper
  have hU0 : capFunctional F n a ha x ≤ 0 := (le_max_left _ _).trans hmax
  have hUeq : capFunctional F n a ha x =
      smoothDistance (nearPatch F n) (capKernel a) hσ x - 3*a/2 := rfl
  obtain ⟨herr1,herr2⟩ := abs_le.mp (smoothDistance_error_le (nearPatch F n) (capKernel a) hσ x)
  have hD : infDist x (nearPatch F n) ≤ 3*a/2 + a/1024 := by linarith
  refine ⟨?_,hD⟩
  rcases le_max_iff.mp (by linarith : -(clipWidth a/2) ≤
    max (capFunctional F n a ha x) (slabFunctional F a x)) with h | h
  · linarith
  · obtain ⟨hbd,hsmall,hlarge⟩ := slabFunctional_near F n hn normal hTube ha hR
      (by linarith : infDist x (nearPatch F n) ≤ 2*a)
    rcases le_total (infDist x (range F.boundaryMap)) (a/2) with h2 | h2
    · linarith [hsmall h2]
    · rw [hlarge h2] at h
      linarith

include hn hTube hc hreach in
/-- Control of the two functionals on the ball of radius `a/8` about a point
of the level. -/
theorem default_ball_control (hR : 12*a ≤ R) {x : Ambient d}
    (hx : defaultFunctional F n a ha x = 0) {z w : Ambient d}
    (hz : z ∈ closedBall x (a/8)) (hw : w ∈ closedBall x (a/8)) :
    (|capFunctional F n a ha z - capFunctional F n a ha w| ≤ 1*‖z - w‖ ∧
      |slabFunctional F a z - slabFunctional F a w| ≤ 1*‖z - w‖) ∧
    (‖fderiv ℝ (capFunctional F n a ha) z - fderiv ℝ (capFunctional F n a ha) w‖ ≤
        (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a*‖z - w‖ ∧
      ‖fderiv ℝ (slabFunctional F a) z - fderiv ℝ (slabFunctional F a) w‖ ≤
        (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a*‖z - w‖) ∧
    (‖fderiv ℝ (capFunctional F n a ha) z‖ ≤ 1 ∧ ‖fderiv ℝ (slabFunctional F a) z‖ ≤ 1) := by
  have hC := smoothMaximumDerivativeConstant.coe_nonneg
  have hσ := capKernel_pos ha
  have hσeq : capKernel a = a/1024 := rfl
  have hR0 : 0 < R := by linarith
  have hS := isCompact_nearPatch F n
  have P := slabProfile_isSlabProfile (η := a) (b₀ := a) (ℓ := 1) ha one_pos
  have hone : ((Real.toNNReal (1:ℝ)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    rw [Real.coe_toNNReal _ (by norm_num)]
    norm_num
  obtain ⟨hlo,hhi⟩ := default_level_bounds F n hn normal hTube ha hR hx
  have hn0 := norm_nonneg (z - w)
  have band (v : Ambient d) (hv : v ∈ closedBall x (a/8)) :
      v ∈ distanceLevelBand (nearPatch F n) (3*a/2) := by
    have h1 := infDist_le_infDist_add_dist (s := nearPatch F n) (x := v) (y := x)
    have h2 := infDist_le_infDist_add_dist (s := nearPatch F n) (x := x) (y := v)
    have h3 : dist v x ≤ a/8 := mem_closedBall.mp hv
    rw [dist_comm x v] at h2
    exact ⟨by linarith,by linarith⟩
  -- values
  have hUL := (lipschitz_smoothDistance (nearPatch F n) (capKernel a) hσ).dist_le_mul z w
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one] at hUL
  have hVL := (lipschitzWith_slabDefiner F P).dist_le_mul z w
  rw [Real.dist_eq, dist_eq_norm, hone] at hVL
  -- derivatives
  have hUD := (lipschitzOnWith_fderiv_smoothDistance_on_band hS R hreach
    (by positivity : (0:ℝ) < 3*a/2) (by linarith) (capKernel a) hσ
    (by rw [hσeq]; linarith)).dist_le_mul z (band z hz) w (band w hw)
  rw [dist_eq_norm, dist_eq_norm] at hUD
  have hUD' : ‖fderiv ℝ (smoothDistance (nearPatch F n) (capKernel a) hσ) z -
      fderiv ℝ (smoothDistance (nearPatch F n) (capKernel a) hσ) w‖ ≤ 8/(3*a/2)*‖z - w‖ := hUD
  have hVD := (lipschitzWith_fderiv_slabDefiner F normal hTube hc P hR0
    (by linarith : 1*(a + 3*a) ≤ R/2)).dist_le_mul z w
  rw [dist_eq_norm, dist_eq_norm] at hVD
  have hcoe : ((slabConstant R (Real.toNNReal (1:ℝ)⁻¹) (slabProfileConstant a 1) : ℝ≥0) : ℝ) =
      4*(smoothMaximumDerivativeConstant : ℝ)/a + 2/R := by
    unfold slabConstant
    rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, hone, Real.coe_toNNReal R hR0.le,
      slabProfileConstant_coe ha one_pos]
    norm_num
  rw [hcoe] at hVD
  have hM1 : 8/(3*a/2) ≤ (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith
  have hM2 : 4*(smoothMaximumDerivativeConstant : ℝ)/a + 2/R ≤
      (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a := by
    have h2R : 2/R ≤ 6/a := by
      rw [div_le_div_iff₀ hR0 ha]
      nlinarith
    have e : (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a =
        4*(smoothMaximumDerivativeConstant : ℝ)/a + 6/a := by ring
    rw [e]
    linarith
  refine ⟨⟨?_,hVL⟩,⟨?_,?_⟩,?_,?_⟩
  · change |smoothDistance (nearPatch F n) (capKernel a) hσ z - capRadius a -
      (smoothDistance (nearPatch F n) (capKernel a) hσ w - capRadius a)| ≤ 1*‖z - w‖
    rw [sub_sub_sub_cancel_right]
    exact hUL
  · rw [fderiv_capFunctional, fderiv_capFunctional]
    exact hUD'.trans (mul_le_mul_of_nonneg_right hM1 hn0)
  · exact hVD.trans (mul_le_mul_of_nonneg_right hM2 hn0)
  · rw [fderiv_capFunctional]
    have h := norm_fderiv_le_of_lipschitz ℝ
      (lipschitz_smoothDistance (nearPatch F n) (capKernel a) hσ) (x₀ := z)
    rwa [NNReal.coe_one] at h
  · have h := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_slabDefiner F P) (x₀ := z)
    rwa [hone] at h

theorem default_constant {a : ℝ} (ha : 0 < a) :
    (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a +
      2*(smoothMaximumDerivativeConstant : ℝ)*(1:ℝ)^2/clipWidth a =
        (6 + 20*(smoothMaximumDerivativeConstant : ℝ))/a := by
  unfold clipWidth
  field_simp
  ring

include hn hTube hc hreach in
/-- The normal offsets of the level of the default hole are injective up to
the default tame radius. -/
theorem default_level_injOn (hR : 12*a ≤ R) :
    InjOn (fun p : Ambient d × ℝ => p.1 + p.2 • SmoothLevel.normal (defaultFunctional F n a ha) p.1)
      ({x | defaultFunctional F n a ha x = 0} ×ˢ
        Ioo (-defaultTameRadius a) (defaultTameRadius a)) := by
  have hC := smoothMaximumDerivativeConstant.coe_nonneg
  have h6 : (0:ℝ) < 6 + 20*(smoothMaximumDerivativeConstant : ℝ) := by positivity
  have hdU := (contDiff_capFunctional F n ha).differentiable (by simp)
  have hdV := (contDiff_slabFunctional F normal hTube hc ha hR).differentiable (by simp)
  apply roundedMax_level_reach (clipWidth_pos ha) (L := 1)
    (M := (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a) (m := 1/8) (r₀ := a/8)
    (by positivity) (by norm_num) (by positivity) (defaultTameRadius_pos ha)
  · unfold defaultTameRadius
    rw [show 2*(a/(32*(6 + 20*(smoothMaximumDerivativeConstant : ℝ)))) =
      a/(16*(6 + 20*(smoothMaximumDerivativeConstant : ℝ))) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [default_constant ha]
    unfold defaultTameRadius
    have e : 2*(a/(32*(6 + 20*(smoothMaximumDerivativeConstant : ℝ))))*
        ((6 + 20*(smoothMaximumDerivativeConstant : ℝ))/a) = 1/16 := by
      field_simp
      ring
    rw [e]
    norm_num
  · intro x _ z _
    exact ⟨hdU z,hdV z⟩
  · intro x hx z hz w hw
    exact (default_ball_control F n hn normal hTube hc hreach ha hR hx hz hw).1
  · intro x hx z hz w hw
    exact (default_ball_control F n hn normal hTube hc hreach ha hR hx hz hw).2.1
  · intro x hx z hz
    exact (default_ball_control F n hn normal hTube hc hreach ha hR hx hz hz).2.2
  · intro x hx
    exact default_direction F n hn normal hTube hc hreach ha hR hx

end Level

section Tame

include hn hTube hc hreach in
/-- **Tameness of every disk bounded by the level of the default hole.** -/
theorem defaultLevel_isTameBoundary (hR : 12*a ≤ R) (G : SmoothDiskEmbedding d)
    (heq : range G.boundaryMap = {x | defaultFunctional F n a ha x = 0}) :
    G.IsTameBoundary (defaultTameRadius a) := by
  have hC := smoothMaximumDerivativeConstant.coe_nonneg
  have h6 : (0:ℝ) < 6 + 20*(smoothMaximumDerivativeConstant : ℝ) := by positivity
  have hηpos := clipWidth_pos ha
  have hsmoothU := contDiff_capFunctional F n ha
  have hsmoothV := contDiff_slabFunctional F normal hTube hc ha hR
  have hdU := hsmoothU.differentiable (by simp)
  have hdV := hsmoothV.differentiable (by simp)
  have hsmooth : ContDiff ℝ ∞ (defaultFunctional F n a ha) :=
    (smoothMaximum_contDiff (clipWidth a)).comp (hsmoothU.prodMk hsmoothV)
  have hlevel : ∀ x : Boundary d, defaultFunctional F n a ha (G.boundaryMap x) = 0 := by
    intro x
    have h : G.boundaryMap x ∈ range G.boundaryMap := ⟨x,rfl⟩
    rw [heq] at h
    exact h
  have hgrad (x : Ambient d) (hx : defaultFunctional F n a ha x = 0) :
      1/8 ≤ ‖fderiv ℝ (defaultFunctional F n a ha) x‖ := by
    have hx0 : clipFunctional F n a ha 0 x = 0 := by rw [clipFunctional_zero]; exact hx
    have h := clip_gradient F n hn normal hTube hc hreach ha hR le_rfl hx0
    rwa [clipFunctional_zero] at h
  have hLip (x : Ambient d) (hx : defaultFunctional F n a ha x = 0) :
      ∀ z ∈ closedBall x (a/8), ‖fderiv ℝ (defaultFunctional F n a ha) z -
        fderiv ℝ (defaultFunctional F n a ha) x‖ ≤
          (6 + 20*(smoothMaximumDerivativeConstant : ℝ))/a*‖z - x‖ := by
    intro z hz
    have hxx : x ∈ closedBall x (a/8) := mem_closedBall_self (by positivity)
    obtain ⟨⟨vU,vV⟩,⟨dU,dV⟩,-⟩ :=
      default_ball_control F n hn normal hTube hc hreach ha hR hx hz hxx
    obtain ⟨-,-,bU,bV⟩ := default_ball_control F n hn normal hTube hc hreach ha hR hx hxx hxx
    have h := roundedMax_fderiv_norm_sub_le hηpos (hdU z) (hdV z) (hdU x) (hdV x) (L := 1)
      (M := (6 + 4*(smoothMaximumDerivativeConstant : ℝ))/a) (norm_nonneg (z - x)) vU vV dU dV
      bU bV
    rw [default_constant ha] at h
    exact h
  have hκ := defaultTameRadius_pos ha
  apply isTameBoundary_of_level_local G hlevel (fun x _ => hsmooth.contDiffAt)
    (fun x hx => (by norm_num : (0:ℝ) < 1/8).trans_le (hgrad x hx)) hκ
  · intro x hx v
    have hn' := norm_fderiv_normal_le_local (hsmooth.contDiffAt (x := x))
      (by norm_num : (0:ℝ) < 1/8) (hgrad x hx) (by positivity : (0:ℝ) < a/8)
      (by positivity : (0:ℝ) ≤ (6 + 20*(smoothMaximumDerivativeConstant : ℝ))/a) (hLip x hx)
    have hop := (fderiv ℝ (SmoothLevel.normal (defaultFunctional F n a ha)) x).le_opNorm v
    have h1 := hop.trans (mul_le_mul_of_nonneg_right hn' (norm_nonneg v))
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    have e : defaultTameRadius a*(2*((6 + 20*(smoothMaximumDerivativeConstant : ℝ))/a)/(1/8)*‖v‖) =
        1/2*‖v‖ := by
      unfold defaultTameRadius
      field_simp
      ring
    rw [e] at h2
    linarith [norm_nonneg v]
  · exact default_level_injOn F n hn normal hTube hc hreach ha hR

include hn hTube hc hreach in
/-- **The default hole is a tame smooth disk and an admissible hole.** The
boundary sphere of the disk is the zero level of the defining function. -/
theorem exists_defaultHole_tame_disk (hR : 12*a ≤ R) :
    ∃ G : SmoothDiskEmbedding d, G.image = defaultHole F n a ha ∧
      MetricSandwich F n a (5*a/4) (3*a/2 + a/1024) G.image ∧
      range G.boundaryMap = {x | defaultFunctional F n a ha x = 0} ∧
      G.IsTameBoundary (defaultTameRadius a) := by
  obtain ⟨G,hG,hS⟩ := exists_defaultHole_disk F n hn normal hTube hc hreach ha hR
  have hsmooth : ContDiff ℝ ∞ (defaultFunctional F n a ha) :=
    (smoothMaximum_contDiff (clipWidth a)).comp
      ((contDiff_capFunctional F n ha).prodMk (contDiff_slabFunctional F normal hTube hc ha hR))
  have hreg : ∀ x, defaultFunctional F n a ha x = 0 →
      fderiv ℝ (defaultFunctional F n a ha) x ≠ 0 := by
    intro x hx
    have hx0 : clipFunctional F n a ha 0 x = 0 := by rw [clipFunctional_zero]; exact hx
    have h := clip_gradient F n hn normal hTube hc hreach ha hR le_rfl hx0
    rw [clipFunctional_zero] at h
    exact norm_pos_iff.mp (by linarith)
  have hbd : range G.boundaryMap = {x | defaultFunctional F n a ha x = 0} := by
    rw [G.boundaryMap_range_eq_frontier, hG, defaultHole_eq,
      frontier_closedSublevel hsmooth.continuous hreg]
  exact ⟨G,hG,hS,hbd,defaultLevel_isTameBoundary F n hn normal hTube hc hreach ha hR G hbd⟩

end Tame

section Arms
variable (i : Fin d)

local notation "e" => EuclideanSpace.single i (1:ℝ)

include hTube in
/-- **Both completed arms of Theorem 9.13 with tame smooth holes.** For a
boundary sphere tame at `R ≥ 12a` whose equator has reach `R`, the default
holes about the two poles are images of smooth embedded disks that are tame
at the default radius, and with these two disks the completed arms hold with
separation `a/4`. -/
theorem exists_default_tame_completedArms (hΓ : HasReach (F.equator i) R) (hR : 12*a ≤ R) :
    ∃ (Gu Gl : SmoothDiskEmbedding d) (q : Configuration (Ambient d)),
      Gu.image = defaultHole F (e : Ambient d) a ha ∧
      Gl.image = defaultHole F (-(e : Ambient d)) a ha ∧
      Gu.IsTameBoundary (defaultTameRadius a) ∧ Gl.IsTameBoundary (defaultTameRadius a) ∧
      CompletedArms F i a (a/4)
        (F.smoothInnerDisk normal (by linarith : 0 < R) hTube ha (by linarith : a ≤ R/4) hc)
        q Gu Gl := by
  have hR0 : 0 < R := by linarith
  have htame : F.IsTameBoundary R := ⟨hR0,normal,hc,hTube⟩
  have hru : HasReach (nearPatch F (e : Ambient d)) R := by
    rw [nearPatch_pole F i]
    exact F.upperPatch_hasReach i htame hΓ
  have hrl : HasReach (nearPatch F (-(e : Ambient d))) R := by
    rw [nearPatch_neg_pole F i]
    exact F.lowerPatch_hasReach i htame hΓ
  obtain ⟨Gu,hGu,Su,-,hTu⟩ := exists_defaultHole_tame_disk F (e : Ambient d) (norm_pole i) normal
    hTube hc hru ha hR
  obtain ⟨Gl,hGl,Sl,-,hTl⟩ := exists_defaultHole_tame_disk F (-(e : Ambient d)) (norm_neg_pole i)
    normal hTube hc hrl ha hR
  obtain ⟨q,hq⟩ := completedArms_of_metricSandwich F normal i hTube hc hR0 ha
    (by linarith : 8*a ≤ R) (by positivity : (0:ℝ) < a/4) (by linarith : a + a/4 ≤ 5*a/4)
    (by linarith : 3*a/2 + a/1024 < 2*a) (by linarith : a + a/4 ≤ 5*a/4)
    (by linarith : 3*a/2 + a/1024 < 2*a) Gu Gl Su Sl
  exact ⟨Gu,Gl,q,hGu,hGl,hTu,hTl,hq⟩

end Arms

end ExtendibilityPaper.SectionNine.ReverseArmMetricDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.default_level_bounds,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.default_ball_control,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.default_level_injOn,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.defaultLevel_isTameBoundary,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_defaultHole_tame_disk,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_default_tame_completedArms] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_defaultHole_tame_disk
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.exists_default_tame_completedArms
