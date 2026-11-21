import ExtendibilityPaper.SectionNine.ReverseArmMetricTameEquator
import ExtendibilityPaper.Geometry.SmoothDiskRegularLevelTameness

/-! # Tameness of every disk bounded by the rounded metric level

A smooth disk whose boundary sphere is the zero level of a function is tame
as soon as the function is `C∞` at the points of the level, its gradient
does not vanish there, the derivative of the normalized gradient is bounded
on the level, and the normal offsets of the level are injective. Smoothness
away from the level is not needed.

For the rounded metric level of wall radius `3a/2` and rounding
`η ≤ a^2/128` over a disk `F` of tame radius and equator reach `R ≥ 8a`,
all four inputs hold with constants depending on `a` and `η` only. Every
smooth disk whose boundary is this level is therefore tame at the radius
`a/(8*(2 + 72*C*a^2/η))`, with `C` the constant of the smooth maximum. No
tameness or curvature of the disk itself is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 80000
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel RoundBall
  ReverseCompletedArmTameness ReverseArmHeightWall

section Normal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The normalized gradient is smooth at a regular point where the function
is smooth. -/
theorem contDiffAt_normal_local {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hx : 0 < ‖fderiv ℝ f x‖) : ContDiffAt ℝ ∞ (normal f) x := by
  have hG : ContDiffAt ℝ ∞ (scalarGradient f) x := by
    have h := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      x (hf.fderiv_right (m := ∞) (by simp))
    exact h
  have hne : scalarGradient f x ≠ 0 := by
    intro h
    rw [← norm_scalarGradient, h, norm_zero] at hx
    exact lt_irrefl _ hx
  change ContDiffAt ℝ ∞ (fun z => ‖scalarGradient f z‖⁻¹ • scalarGradient f z) x
  exact ((hG.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hG

/-- Normalizing two vectors changes their distance by at most twice the
distance divided by the norm of the second. -/
theorem norm_normalize_sub_le (u v : E) (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2*‖u - v‖/‖v‖ := by
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hu : u = 0
  · rw [hu, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hb.ne', zero_sub, norm_neg, le_div_iff₀ hb]
    linarith
  · have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = (‖u‖⁻¹ - ‖v‖⁻¹) • u + ‖v‖⁻¹ • (u - v) := by
      module
    have h1 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ ≤ ‖u - v‖/‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have e : (‖u‖⁻¹ - ‖v‖⁻¹)*‖u‖ = (‖v‖ - ‖u‖)/‖v‖ := by field_simp
      have habs : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ = |(‖v‖ - ‖u‖)/‖v‖| := by
        rw [← e, abs_mul, abs_of_pos ha]
      rw [habs, abs_div, abs_of_pos hb]
      exact div_le_div_of_nonneg_right
        ((abs_sub_comm _ _).le.trans (abs_norm_sub_norm_le u v)) hb.le
    have h2 : ‖‖v‖⁻¹ • (u - v)‖ = ‖u - v‖/‖v‖ := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
    have h3 := norm_add_le ((‖u‖⁻¹ - ‖v‖⁻¹) • u) (‖v‖⁻¹ • (u - v))
    rw [hsplit]
    have e : 2*‖u - v‖/‖v‖ = ‖u - v‖/‖v‖ + ‖u - v‖/‖v‖ := by ring
    rw [e]
    linarith

/-- The derivative of the normalized gradient at a regular point, from a
Lipschitz bound on the derivative of the function on a ball about it. -/
theorem norm_fderiv_normal_le_local {f : E → ℝ} {x : E} {M m r₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hm : 0 < m) (hgrad : m ≤ ‖fderiv ℝ f x‖) (hr₀ : 0 < r₀)
    (hM : 0 ≤ M)
    (hD : ∀ z ∈ closedBall x r₀, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M*‖z - x‖) :
    ‖fderiv ℝ (normal f) x‖ ≤ 2*M/m := by
  have hpos : 0 < ‖fderiv ℝ f x‖ := hm.trans_le hgrad
  have hd := ((contDiffAt_normal_local hf hpos).differentiableAt (by simp)).hasFDerivAt
  apply hd.le_of_lip' (by positivity)
  filter_upwards [closedBall_mem_nhds x hr₀] with z hz
  have hne : scalarGradient f x ≠ 0 := by
    intro h
    rw [← norm_scalarGradient, h, norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hnorm := norm_normalize_sub_le (scalarGradient f z) (scalarGradient f x) hne
  have hdiff : ‖scalarGradient f z - scalarGradient f x‖ = ‖fderiv ℝ f z - fderiv ℝ f x‖ := by
    unfold scalarGradient
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hg : ‖scalarGradient f x‖ = ‖fderiv ℝ f x‖ := norm_scalarGradient f x
  have h0 : 2*‖scalarGradient f z - scalarGradient f x‖/‖scalarGradient f x‖ =
      2*‖fderiv ℝ f z - fderiv ℝ f x‖/‖fderiv ℝ f x‖ := by rw [hdiff, hg]
  have h1 : 2*‖fderiv ℝ f z - fderiv ℝ f x‖/‖fderiv ℝ f x‖ ≤ 2*(M*‖z - x‖)/‖fderiv ℝ f x‖ :=
    div_le_div_of_nonneg_right (by linarith [hD z hz]) hpos.le
  have h2 : 2*(M*‖z - x‖)/‖fderiv ℝ f x‖ ≤ 2*(M*‖z - x‖)/m :=
    div_le_div_of_nonneg_left (by positivity) hm hgrad
  have e : 2*(M*‖z - x‖)/m = 2*M/m*‖z - x‖ := by ring
  change ‖‖scalarGradient f z‖⁻¹ • scalarGradient f z -
    ‖scalarGradient f x‖⁻¹ • scalarGradient f x‖ ≤ _
  linarith

end Normal

section Disk
variable {d : ℕ} [NeZero d] (G : SmoothDiskEmbedding d) {Φ : Ambient d → ℝ}
variable (hlevel : ∀ x : Boundary d, Φ (G.boundaryMap x) = 0)
variable (hΦ : ∀ x, Φ x = 0 → ContDiffAt ℝ ∞ Φ x)
variable (hreg : ∀ x, Φ x = 0 → 0 < ‖fderiv ℝ Φ x‖)

include hlevel hΦ in
theorem boundary_kernel_local (x : Boundary d) (v : TangentSpace (𝓡 (d-1)) x) :
    fderiv ℝ Φ (G.boundaryMap x) (G.toImmersedRegion.boundaryDerivative x v) = 0 := by
  have hi := (G.boundaryMap.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hφ := ((hΦ _ (hlevel x)).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hc := (hφ.comp x hi).mfderiv
  have he : Φ ∘ G.boundaryMap = fun _ => 0 := funext hlevel
  rw [he, mfderiv_const] at hc
  exact (congrArg (fun L : TangentSpace (𝓡 (d-1)) x →L[ℝ] ℝ => L v) hc).symm

/-- The normalized gradient along the boundary, for a function smooth at
the level only. -/
def levelNormalLocal : G.toImmersedRegion.UnitNormal where
  map := ⟨fun x => normal Φ (G.boundaryMap x),by
    intro x
    exact (contDiffAt_normal_local (hΦ _ (hlevel x)) (hreg _ (hlevel x))).contMDiffAt.comp x
      (G.boundaryMap.contMDiff x)⟩
  norm_one x := norm_normal Φ (hreg _ (hlevel x))
  orthogonal x v := by
    rw [real_inner_comm]
    exact normal_orthogonal Φ (G.boundaryMap x) (boundary_kernel_local G hlevel hΦ x v)

theorem levelNormalLocal_derivative (x : Boundary d) :
    (levelNormalLocal G hlevel hΦ hreg).derivative x =
      (fderiv ℝ (normal Φ) (G.boundaryMap x)).comp (G.toImmersedRegion.boundaryDerivative x) := by
  have hi := (G.boundaryMap.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have hn := ((contDiffAt_normal_local (hΦ _ (hlevel x))
    (hreg _ (hlevel x))).differentiableAt (by simp)).hasFDerivAt
  exact (hn.hasMFDerivAt.comp x hi).mfderiv

include hlevel hΦ hreg in
/-- Tameness of a disk bounded by a level, with smoothness only at the
level. -/
theorem isTameBoundary_of_level_local {κ : ℝ} (hκ : 0 < κ)
    (hshape : ∀ x, Φ x = 0 → ∀ v : Ambient d, κ*‖fderiv ℝ (normal Φ) x v‖ ≤ ‖v‖)
    (htube : InjOn (fun p : Ambient d × ℝ => p.1 + p.2 • normal Φ p.1)
      ({x | Φ x = 0} ×ˢ Ioo (-κ) κ)) : G.IsTameBoundary κ := by
  refine ⟨hκ,levelNormalLocal G hlevel hΦ hreg,?_,?_⟩
  · intro x v
    rw [levelNormalLocal_derivative]
    exact hshape _ (hlevel x) _
  · rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
    have hi := htube (show (G.boundaryMap x,t) ∈ _ from ⟨hlevel x,ht⟩)
      (show (G.boundaryMap y,s) ∈ _ from ⟨hlevel y,hs⟩) he
    exact Prod.ext (G.boundaryMap_injective (congrArg (fun q : Ambient d × ℝ => q.1) hi))
      (congrArg (fun q : Ambient d × ℝ => q.2) hi)

end Disk

section Metric
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- Every smooth disk whose boundary is the rounded metric level over the
upper patch is tame at a radius proportional to `a`. -/
theorem metricLevel_isTameBoundary {R a η : ℝ} (htame : F.IsTameBoundary R)
    (hΓ : HasReach (F.equator i) R) (ha : 0 < a) (h8 : 8*a ≤ R) (hη : 0 < η)
    (hηa : η ≤ a^2/128) (G : SmoothDiskEmbedding d)
    (heq : range G.boundaryMap = {x | metricLevel F i η a (3/2*a) x = 0}) :
    G.IsTameBoundary (a/(8*(2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η))) := by
  have hR : 0 < R := by linarith
  have hC := smoothMaximumDerivativeConstant.coe_nonneg
  have hK2 : 2 ≤ 2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η := by
    have : 0 ≤ 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η := by positivity
    linarith
  set K := 2 + 2*(smoothMaximumDerivativeConstant : ℝ)*(6*a)^2/η with hKdef
  have hK0 : 0 < K := by linarith
  have hSu := F.isCompact_upperPatch i
  have hnu := upperPatch_nonempty F i
  have hru : HasReach (F.upperPatch i) R := F.upperPatch_hasReach i htame hΓ
  have hSb := F.isCompact_boundary
  have hnb := ReverseArmPhysicalDefiners.boundary_nonempty F
  have hrb : HasReach (range F.boundaryMap) R := by
    rw [F.boundaryMap_range_eq_frontier]
    exact F.frontier_hasReach htame
  have hc : (0:ℝ) ≤ 3/2*a := by positivity
  have hlevel : ∀ x : Boundary d, metricLevel F i η a (3/2*a) (G.boundaryMap x) = 0 := by
    intro x
    have h : G.boundaryMap x ∈ range G.boundaryMap := ⟨x,rfl⟩
    rw [heq] at h
    exact h
  have hlev (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) :
      infDist x (F.upperPatch i) ≤ 3/2*a ∧ infDist x (range F.boundaryMap) ≤ a := by
    have h := max_le_smoothMaximum hη (patchWall (F.upperPatch i) (3/2*a) x)
      (patchWall (range F.boundaryMap) a x)
    have hx' : smoothMaximum η (patchWall (F.upperPatch i) (3/2*a) x)
        (patchWall (range F.boundaryMap) a x) = 0 := hx
    rw [hx'] at h
    exact ⟨(patchWall_nonpos_iff hc x).mp ((le_max_left _ _).trans h),
      (patchWall_nonpos_iff ha.le x).mp ((le_max_right _ _).trans h)⟩
  have ctrlU (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) {z w : Ambient d}
      (hz : z ∈ closedBall x a) (hw : w ∈ closedBall x a) :=
    patchWall_ball_control hSu hnu hru hR (3/2*a) (hlev x hx).1
      (by linarith : 3/2*a + a ≤ R/2) hz hw
  have ctrlV (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) {z w : Ambient d}
      (hz : z ∈ closedBall x a) (hw : w ∈ closedBall x a) :=
    patchWall_ball_control hSb hnb hrb hR a (hlev x hx).2 (by linarith : a + a ≤ R/2) hz hw
  have hsmooth (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) :
      ContDiffAt ℝ ∞ (metricLevel F i η a (3/2*a)) x :=
    metricLevel_contDiffAt F i htame (contDiffOn_equator_infDist_sq F i hR hΓ) hη
      (by nlinarith) (by linarith [(hlev x hx).1])
  have hgrad (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) :
      a/2 ≤ ‖fderiv ℝ (metricLevel F i η a (3/2*a)) x‖ := by
    have hxx : x ∈ closedBall x a := mem_closedBall_self ha.le
    obtain ⟨u,hu,h1,h2⟩ := metricLevel_ascent F i htame hΓ ha h8 hη hηa x hx
    exact roundedMax_gradient_lower_at hη (ctrlU x hx hxx hxx).1 (ctrlV x hx hxx hxx).1 hu h1 h2
  have hLip (x : Ambient d) (hx : metricLevel F i η a (3/2*a) x = 0) :
      ∀ z ∈ closedBall x a, ‖fderiv ℝ (metricLevel F i η a (3/2*a)) z -
        fderiv ℝ (metricLevel F i η a (3/2*a)) x‖ ≤ K*‖z - x‖ := by
    intro z hz
    have hxx : x ∈ closedBall x a := mem_closedBall_self ha.le
    obtain ⟨dUz,vU,dU,_⟩ := ctrlU x hx hz hxx
    obtain ⟨dVz,vV,dV,_⟩ := ctrlV x hx hz hxx
    obtain ⟨dUx,_,_,bU⟩ := ctrlU x hx hxx hxx
    obtain ⟨dVx,_,_,bV⟩ := ctrlV x hx hxx hxx
    have hn := norm_nonneg (z - x)
    exact roundedMax_fderiv_norm_sub_le hη dUz dVz dUx dVx (L := 6*a) (M := 2) hn
      (vU.trans (mul_le_mul_of_nonneg_right (by linarith) hn))
      (vV.trans (mul_le_mul_of_nonneg_right (by linarith) hn)) dU dV
      (bU.trans (by linarith)) (bV.trans (by linarith))
  have hκ : 0 < a/(8*K) := by positivity
  apply isTameBoundary_of_level_local G hlevel hsmooth
    (fun x hx => (by positivity : 0 < a/2).trans_le (hgrad x hx)) hκ
  · intro x hx v
    have hn := norm_fderiv_normal_le_local (hsmooth x hx) (by positivity : 0 < a/2) (hgrad x hx)
      ha hK0.le (hLip x hx)
    have hop := (fderiv ℝ (normal (metricLevel F i η a (3/2*a))) x).le_opNorm v
    have h1 := hop.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    have e : a/(8*K)*(2*K/(a/2)*‖v‖) = 1/2*‖v‖ := by field_simp; ring
    rw [e] at h2
    linarith [norm_nonneg v]
  · exact metricLevel_reach_uniform F i htame hΓ ha h8 hη hηa

end Metric

end ExtendibilityPaper.SectionNine.ReverseArmMetricLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.norm_fderiv_normal_le_local,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.isTameBoundary_of_level_local,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_isTameBoundary] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.metricLevel_isTameBoundary
