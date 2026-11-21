import ExtendibilityPaper.SectionNine.MergingInnerAttach
import ExtendibilityPaper.Geometry.NearestPointDerivative
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity

/-!
# Regularity of the raised rim-distance levels

On the raised parallel face `x = f(p) + (b/2) N(p)`, in the chart `attachingChart`, the
function `v ↦ dist(chart v, rim)²` has no critical point with

  `(b/2)² < dist(chart v, rim)² ≤ (5/16 + c) b²`,   `c ≤ 1/32`,

that is on `0 < G ≤ (1/16 + c) b²` for `G = dist(·, rim)² - (b/2)²`.

The ambient differential of the squared rim distance at `x` is `2⟨x - y, ·⟩` with `y` the
nearest rim point. The differential of the chart together with the normal direction is the
invertible joint differential of the normal coordinates, and chart tangents are orthogonal
to `N(p)` because the signed height is constant on the face. A critical point therefore
has `x - y = τ N(p)`; then `y = f(p) + (b/2 - τ) N(p)` with `|b/2 - τ| < 3b/2 < s`, and `y`
is also the foot of itself, so tube injectivity gives `τ = b/2` and `G = 0`.

Only the reach `s` of the rim, the curvature bound and the injective normal tube of the
sphere are used. No disk property is assumed.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The squared distance to the physical rim along the raised face, in the chart. -/
def raisedRimDistanceSq (j : Bool) (b : ℝ) (v : normalHyperplane (capAxis i j)) : ℝ :=
  infDist (attachingChart F i ν hs tube j b v) (F.boundaryMap '' rim i j) ^ 2

/-- The outward normal at the foot of a chart point. -/
def chartNormal (j : Bool) (v : normalHyperplane (capAxis i j)) : Ambient d :=
  (F.outwardNormal ν hs tube).map (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v)

theorem norm_chartNormal (j : Bool) (v : normalHyperplane (capAxis i j)) :
    ‖chartNormal F i ν hs tube j v‖ = 1 := (F.outwardNormal ν hs tube).norm_one _

theorem attachingChart_eq_add (j : Bool) (b : ℝ) (v : normalHyperplane (capAxis i j)) :
    attachingChart F i ν hs tube j b v =
      F.boundaryMap (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v) +
        (b/2) • chartNormal F i ν hs tube j v := rfl

section Differential
variable (curv : F.toImmersedRegion.CurvatureBound ν s) (j : Bool) {b : ℝ} (hb : 0 < b)
  (hbs : b ≤ s/4) (v : normalHyperplane (capAxis i j))

include curv hb hbs in
/-- **Chart tangents are orthogonal to the normal**: the signed height is constant on the
raised face. -/
theorem inner_chartNormal_fderiv (u : normalHyperplane (capAxis i j)) :
    ⟪chartNormal F i ν hs tube j v, fderiv ℝ (attachingChart F i ν hs tube j b) v u⟫_ℝ = 0 := by
  have hcurv := F.outwardNormal_curvatureBound ν hs tube curv
  have hn : |b/2| < s := by rw [abs_of_pos (half_pos hb)]; linarith
  have hΨ : HasFDerivAt (attachingChart F i ν hs tube j b)
      (fderiv ℝ (attachingChart F i ν hs tube j b) v) v :=
    ((contDiff_attachingChart F i ν hs tube j b).differentiable (by simp) v).hasFDerivAt
  have hh : HasFDerivAt (F.signedNormalHeight outN outTube)
      (innerSL ℝ (chartNormal F i ν hs tube j v)) (attachingChart F i ν hs tube j b v) :=
    F.hasFDerivAt_signedNormalHeight_normalTube outN outTube hcurv
      (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v) (b/2) hn
  have hcomp := hh.comp v hΨ
  have hconst : (F.signedNormalHeight outN outTube ∘ attachingChart F i ν hs tube j b) =
      fun _ => b/2 := by
    funext w
    exact F.signedNormalHeight_normalTube outN outTube
      (inverseStereoSphere (capAxis i j) (capAxis_norm i j) w) (b/2) hn
  rw [hconst] at hcomp
  have hzero := hcomp.unique (hasFDerivAt_const (b/2) v)
  have := DFunLike.congr_fun hzero u
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply] using this

include curv hb hbs in
/-- **Chart tangents and the normal span the ambient space.** -/
theorem exists_tangent_normal_decomposition (z : Ambient d) :
    ∃ (u : normalHyperplane (capAxis i j)) (τ : ℝ),
      z = fderiv ℝ (attachingChart F i ν hs tube j b) v u + τ • chartNormal F i ν hs tube j v := by
  have hcurv := F.outwardNormal_curvatureBound ν hs tube curv
  have hp : |((v, b/2) : normalHyperplane (capAxis i j) × ℝ).2| < s := by
    rw [abs_of_pos (half_pos hb)]; linarith
  let D := F.stereographicNormalDerivativeEquiv outN (capAxis i j) (capAxis_norm i j) hcurv
    (v, b/2) hp
  have hJ := F.hasFDerivAt_stereographicNormalMap outN (capAxis i j) (capAxis_norm i j) hcurv
    (v, b/2) hp
  have hleft : fderiv ℝ (attachingChart F i ν hs tube j b) v =
      D.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ ℝ) :=
    (hJ.comp v (hasFDerivAt_prodMk_left (𝕜 := ℝ) v (b/2))).fderiv
  have hline := (hJ.comp (b/2) (hasFDerivAt_prodMk_right (𝕜 := ℝ) v (b/2))).hasDerivAt
  have hdirect : HasDerivAt (fun t : ℝ =>
      F.stereographicNormalMap outN (capAxis i j) (capAxis_norm i j) (v, t))
      ((1:ℝ) • chartNormal F i ν hs tube j v) (b/2) :=
    ((hasDerivAt_id (b/2)).smul_const (chartNormal F i ν hs tube j v)).const_add
      (F.stereographicBoundaryParam (capAxis i j) (capAxis_norm i j) v)
  have hone : D ((0 : normalHyperplane (capAxis i j)), (1:ℝ)) = chartNormal F i ν hs tube j v := by
    have h := hline.unique hdirect
    rw [one_smul] at h
    exact h
  refine ⟨(D.symm z).1, (D.symm z).2, ?_⟩
  have hsplit : D.symm z = ((D.symm z).1, (0:ℝ)) + (D.symm z).2 • ((0 : normalHyperplane (capAxis i j)), (1:ℝ)) := by
    ext <;> simp
  calc
    z = D (D.symm z) := (D.apply_symm_apply z).symm
    _ = D ((D.symm z).1, (0:ℝ)) + (D.symm z).2 • D ((0 : normalHyperplane (capAxis i j)), (1:ℝ)) := by
      rw [← map_smul, ← map_add, ← hsplit]
    _ = _ := by
      rw [hone, hleft]
      rfl

end Differential

/-! ### No critical points below the attaching level -/

section Regular
variable (curv : F.toImmersedRegion.CurvatureBound ν s) (j : Bool)
  (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)

private theorem isCompact_rimImage : IsCompact (F.boundaryMap '' rim i j) :=
  (isClosed_eq (continuous_boundary_coordinate i) continuous_const : IsClosed (rim i j)).isCompact.image
    F.boundaryMap.contMDiff.continuous

include hb hbs in
private theorem chart_mem_thickening (hd : 2 ≤ d) (hc1 : c ≤ 1/32)
    {v : normalHyperplane (capAxis i j)}
    (hle : raisedRimDistanceSq F i ν hs tube j b v ≤ (5/16 + c) * b^2) :
    infDist (attachingChart F i ν hs tube j b v) (F.boundaryMap '' rim i j) < b ∧
      attachingChart F i ν hs tube j b v ∈ thickening s (F.boundaryMap '' rim i j) := by
  have hr0 : 0 ≤ infDist (attachingChart F i ν hs tube j b v) (F.boundaryMap '' rim i j) :=
    infDist_nonneg
  have hlt : infDist (attachingChart F i ν hs tube j b v) (F.boundaryMap '' rim i j) < b := by
    by_contra hge
    rw [not_lt] at hge
    have hsq := mul_self_le_mul_self hb.le hge
    unfold raisedRimDistanceSq at hle
    nlinarith [sq_pos_of_pos hb]
  exact ⟨hlt, (mem_thickening_iff_infDist_lt (physical_rim_nonempty F i hd j)).mpr (by linarith)⟩

include hΓ hb hbs in
/-- The chart function is differentiable below the attaching level, with differential the
chart differential followed by twice the inner product with the vector to the nearest rim
point. -/
theorem hasFDerivAt_raisedRimDistanceSq (hd : 2 ≤ d) (hc1 : c ≤ 1/32)
    {v : normalHyperplane (capAxis i j)}
    (hle : raisedRimDistanceSq F i ν hs tube j b v ≤ (5/16 + c) * b^2) :
    HasFDerivAt (raisedRimDistanceSq F i ν hs tube j b)
      (((2:ℝ) • innerSL ℝ (attachingChart F i ν hs tube j b v -
          (NearestPoint.map (isCompact_rimImage F i j) s
            ⟨attachingChart F i ν hs tube j b v,
              (chart_mem_thickening F i ν hs tube j hb hbs hd hc1 hle).2⟩).val)).comp
        (fderiv ℝ (attachingChart F i ν hs tube j b) v)) v := by
  have hΨ : HasFDerivAt (attachingChart F i ν hs tube j b)
      (fderiv ℝ (attachingChart F i ν hs tube j b) v) v :=
    ((contDiff_attachingChart F i ν hs tube j b).differentiable (by simp) v).hasFDerivAt
  exact (NearestPoint.hasFDerivAt_infDist_sq (isCompact_rimImage F i j) s hΓ
    (chart_mem_thickening F i ν hs tube j hb hbs hd hc1 hle).2).comp v hΨ

include curv hΓ hb hbs in
/-- **Level regularity.** The squared raised rim distance has no critical point with value
strictly above `(b/2)²` and at most `(5/16 + c) b²`, for `c ≤ 1/32`. Equivalently
`G = dist² - (b/2)²` has no critical point on `0 < G ≤ (1/16 + c) b²`. -/
theorem fderiv_raisedRimDistanceSq_ne_zero (hd : 2 ≤ d) (hc1 : c ≤ 1/32)
    {v : normalHyperplane (capAxis i j)}
    (hpos : (b/2)^2 < raisedRimDistanceSq F i ν hs tube j b v)
    (hle : raisedRimDistanceSq F i ν hs tube j b v ≤ (5/16 + c) * b^2) :
    fderiv ℝ (raisedRimDistanceSq F i ν hs tube j b) v ≠ 0 := by
  intro hzero
  obtain ⟨hlt, hxT⟩ := chart_mem_thickening F i ν hs tube j hb hbs hd hc1 hle
  have hg := hasFDerivAt_raisedRimDistanceSq F i ν hs tube j hΓ hb hbs hd hc1 hle
  rw [hg.fderiv] at hzero
  set x := attachingChart F i ν hs tube j b v with hxdef
  set y := (NearestPoint.map (isCompact_rimImage F i j) s ⟨x, hxT⟩).val with hydef
  set N := chartNormal F i ν hs tube j v with hNdef
  have hN : ‖N‖ = 1 := norm_chartNormal F i ν hs tube j v
  have hcrit : ∀ u, ⟪x - y, fderiv ℝ (attachingChart F i ν hs tube j b) v u⟫_ℝ = 0 := by
    intro u
    have h := DFunLike.congr_fun hzero u
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      zero_apply, smul_eq_mul] at h
    linarith
  obtain ⟨u, τ, hdec⟩ := exists_tangent_normal_decomposition F i ν hs tube curv j hb hbs v (x - y)
  have horth := inner_chartNormal_fderiv F i ν hs tube curv j hb hbs v u
  have htan : fderiv ℝ (attachingChart F i ν hs tube j b) v u = 0 := by
    have h := hcrit u
    rw [hdec, inner_add_left, real_inner_smul_left, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  rw [htan, zero_add] at hdec
  have hdist : dist x y = infDist x (F.boundaryMap '' rim i j) :=
    NearestPoint.map_dist (isCompact_rimImage F i j) s ⟨x, hxT⟩
  have hτ : |τ| = infDist x (F.boundaryMap '' rim i j) := by
    rw [← hdist, dist_eq_norm, hdec, norm_smul, hN, mul_one, Real.norm_eq_abs]
  obtain ⟨p', _, hp'y⟩ := (NearestPoint.map (isCompact_rimImage F i j) s ⟨x, hxT⟩).property
  have hy : F.boundaryMap (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v) +
      (b/2 - τ) • N = y := by
    have hx : x = F.boundaryMap (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v) +
        (b/2) • N := attachingChart_eq_add F i ν hs tube j b v
    have : y = x - τ • N := by rw [← hdec]; abel
    rw [this, hx, sub_smul]
    abel
  have habs : |b/2 - τ| < s := by
    have h1 := abs_sub (b/2) τ
    rw [abs_of_pos (half_pos hb)] at h1
    linarith
  have hinj := outTube
    (x₁ := (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v, b/2 - τ)) (x₂ := (p', 0))
    ⟨mem_univ _, abs_lt.mp habs⟩ ⟨mem_univ _, neg_neg_of_pos hs, hs⟩ (by
      change F.boundaryMap (inverseStereoSphere (capAxis i j) (capAxis_norm i j) v) +
        (b/2 - τ) • N = F.boundaryMap p' + (0:ℝ) • (F.outwardNormal ν hs tube).map p'
      rw [zero_smul, add_zero, hy]
      exact hp'y.symm)
  have hτb : b/2 - τ = 0 := congrArg Prod.snd hinj
  have hτeq : τ = b/2 := by linarith
  rw [hτeq, abs_of_pos (half_pos hb)] at hτ
  unfold raisedRimDistanceSq at hpos
  rw [← hxdef, ← hτ] at hpos
  exact lt_irrefl _ hpos

include curv hΓ hb hbs in
/-- **The edge of the attaching superlevel is its regular level.** In the chart, the
frontier of `{(5/16 + c) b² ≤ dist²}` is exactly the level `{dist² = (5/16 + c) b²}`, and
the differential does not vanish there. -/
theorem frontier_raised_superlevel (hd : 2 ≤ d) (hc : 0 < c) (hc1 : c ≤ 1/32) :
    frontier {v | (5/16 + c) * b^2 ≤ raisedRimDistanceSq F i ν hs tube j b v} =
      {v | raisedRimDistanceSq F i ν hs tube j b v = (5/16 + c) * b^2} := by
  have hcont : Continuous (raisedRimDistanceSq F i ν hs tube j b) :=
    ((continuous_infDist_pt _).comp (contDiff_attachingChart F i ν hs tube j b).continuous).pow 2
  have hreg : ∀ v, -raisedRimDistanceSq F i ν hs tube j b v = -((5/16 + c) * b^2) →
      fderiv ℝ (fun v => -raisedRimDistanceSq F i ν hs tube j b v) v ≠ 0 := by
    intro v hv
    have hval : raisedRimDistanceSq F i ν hs tube j b v = (5/16 + c) * b^2 := neg_injective hv
    have hne := fderiv_raisedRimDistanceSq_ne_zero F i ν hs tube curv j hΓ hb hbs hd hc1 (v := v)
      (by rw [hval]; nlinarith [sq_pos_of_pos hb]) hval.le
    rw [fderiv_fun_neg]
    exact neg_ne_zero.mpr hne
  have h := SmoothLevel.frontier_closedSublevel (a := -((5/16 + c) * b^2)) hcont.neg hreg
  have e1 : {v | -raisedRimDistanceSq F i ν hs tube j b v ≤ -((5/16 + c) * b^2)} =
      {v | (5/16 + c) * b^2 ≤ raisedRimDistanceSq F i ν hs tube j b v} := by
    ext v
    change -raisedRimDistanceSq F i ν hs tube j b v ≤ -((5/16 + c) * b^2) ↔
      (5/16 + c) * b^2 ≤ raisedRimDistanceSq F i ν hs tube j b v
    constructor <;> intro h <;> linarith
  have e2 : {v | -raisedRimDistanceSq F i ν hs tube j b v = -((5/16 + c) * b^2)} =
      {v | raisedRimDistanceSq F i ν hs tube j b v = (5/16 + c) * b^2} := by
    ext v
    change -raisedRimDistanceSq F i ν hs tube j b v = -((5/16 + c) * b^2) ↔
      raisedRimDistanceSq F i ν hs tube j b v = (5/16 + c) * b^2
    constructor <;> intro h <;> linarith
  rw [← e1, ← e2]
  exact h

end Regular

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.inner_chartNormal_fderiv,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_tangent_normal_decomposition,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasFDerivAt_raisedRimDistanceSq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fderiv_raisedRimDistanceSq_ne_zero,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.frontier_raised_superlevel] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fderiv_raisedRimDistanceSq_ne_zero
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.frontier_raised_superlevel
