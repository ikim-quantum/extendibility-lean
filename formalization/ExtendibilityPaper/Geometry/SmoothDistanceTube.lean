import ExtendibilityPaper.Geometry.SmoothDistanceRegularLevel

/-!
# A globally injective normal strip of the smoothed distance level

Short chords of the actual level are quadratically orthogonal to its actual
normal. A collision of two short normal segments would force their base
points to form such a chord, and then force its squared length to be strictly
smaller than itself. This proves global tube injectivity directly, without
assuming a tube, a local inverse, or an embedded level-set manifold.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace

namespace ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A local quadratic normal-chord estimate rules out every collision in
the short normal strip. The source set need not be connected or a manifold. -/
theorem normalOffset_injOn_of_short_chord_bound {A : Set E} (n : E → E)
    {r C : ℝ} (hC : 0 ≤ C) (hCr : 2*r*C < 1)
    (hn : ∀ x ∈ A, ‖n x‖ = 1)
    (hchord : ∀ x ∈ A, ∀ y ∈ A, dist x y < 2*r →
      |⟪n x,y-x⟫_ℝ| ≤ C*‖y-x‖ ^ 2) :
    InjOn (fun p : E × ℝ => p.1+p.2 • n p.1) (A ×ˢ Ioo (-r) r) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩ heq
  change x+t • n x = y+s • n y at heq
  have he : x-y = s • n y-t • n x := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using heq
  have ht' : |t| < r := abs_lt.mpr ht
  have hs' : |s| < r := abs_lt.mpr hs
  have hdist : dist x y < 2*r := by
    rw [dist_eq_norm,he]
    have hb := norm_sub_le (s • n y) (t • n x)
    rw [norm_smul,norm_smul,hn y hy,hn x hx,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs] at hb
    linarith
  have hcx := hchord x hx y hy hdist
  have hcy := hchord y hy x hx (by simpa only [dist_comm] using hdist)
  have hcx' : |⟪n x,x-y⟫_ℝ| ≤ C*‖x-y‖ ^ 2 := by
    have hneg : x-y = -(y-x) := by abel
    simpa only [hneg,inner_neg_right,abs_neg,norm_neg] using hcx
  have hsq : ‖x-y‖ ^ 2 ≤ (|s|+|t|)*C*‖x-y‖ ^ 2 := by
    calc
      _ = ⟪s • n y-t • n x,x-y⟫_ℝ := by
        rw [← he,real_inner_self_eq_norm_sq]
      _ = s*⟪n y,x-y⟫_ℝ-t*⟪n x,x-y⟫_ℝ := by
        rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
      _ ≤ |s*⟪n y,x-y⟫_ℝ|+|t*⟪n x,x-y⟫_ℝ| := by
        linarith [le_abs_self (s*⟪n y,x-y⟫_ℝ),neg_abs_le (t*⟪n x,x-y⟫_ℝ)]
      _ = |s| * |⟪n y,x-y⟫_ℝ|+|t| * |⟪n x,x-y⟫_ℝ| := by rw [abs_mul,abs_mul]
      _ ≤ |s| * (C*‖x-y‖ ^ 2)+|t| * (C*‖x-y‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hcy (abs_nonneg s))
          (mul_le_mul_of_nonneg_left hcx' (abs_nonneg t))
      _ = (|s|+|t|)*C*‖x-y‖ ^ 2 := by ring
  have hcoeff : (|s|+|t|)*C < 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : |s|+|t| ≤ 2*r) hC).trans_lt hCr
  have hxy : x = y := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra hnorm
    have hlt := mul_lt_mul_of_pos_right hcoeff (sq_pos_of_ne_zero hnorm)
    rw [one_mul] at hlt
    exact (not_lt_of_ge hsq) hlt
  have hnx : n x ≠ 0 := by
    intro hz
    have hh := hn x hx
    rw [hz,norm_zero] at hh
    exact zero_ne_one hh
  have hts : t = s := smul_left_injective ℝ hnx (by
    apply add_left_cancel (a := x)
    simpa only [← hxy] using heq)
  exact Prod.ext hxy hts

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)] {S : Set E}

/-- Small chord balls centered on the literal smoothed level stay inside
the band on which its derivative is controlled. -/
theorem closedBall_subset_distanceLevelBand_of_smooth_level {w ρ : ℝ}
    (_hw : 0 < w) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x y : E} (hx : smoothDistance S ρ hρ x = w) (hxy : dist x y < w/64) :
    closedBall x (dist y x) ⊆ distanceLevelBand S w := by
  intro z hz
  have hb := smoothDistance_level_distance_bounds ρ hρ hx
  have hup := infDist_le_infDist_add_dist (x := z) (y := x) (s := S)
  have hdown := infDist_le_infDist_add_dist (x := x) (y := z) (s := S)
  rw [dist_comm x z] at hdown
  rw [dist_comm x y] at hxy
  change dist z x ≤ dist y x at hz
  constructor <;> linarith

/-- Every short chord of the actual smoothed level is quadratically
orthogonal to its normalized gradient. -/
theorem abs_inner_smoothDistance_normal_chord_le (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64)
    {x y : E} (hx : smoothDistance S ρ hρ x = w) (hy : smoothDistance S ρ hρ y = w)
    (hxy : dist x y < w/64) :
    |⟪SmoothLevel.normal (smoothDistance S ρ hρ) x,y-x⟫_ℝ| ≤ (16/w)*‖y-x‖ ^ 2 := by
  let f := smoothDistance S ρ hρ
  let D := fderiv ℝ f
  let error : E → ℝ := fun z => f z-D x (z-x)
  have hball := closedBall_subset_distanceLevelBand_of_smooth_level hw hρ hρw hx hxy
  have hxc : x ∈ distanceLevelBand S w := hball (mem_closedBall_self dist_nonneg)
  have hLip := lipschitzOnWith_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw
  have hder : ∀ z ∈ closedBall x (dist y x),
      HasFDerivWithinAt error (D z-D x) (closedBall x (dist y x)) z := by
    intro z _
    have hd : HasFDerivAt f (D z) z :=
      ((contDiff_smoothDistance S ρ hρ).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hl : HasFDerivAt (fun v : E => D x (v-x)) (D x) z := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using
        (D x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    exact (hd.sub hl).hasFDerivWithinAt
  have hbound : ∀ z ∈ closedBall x (dist y x), ‖D z-D x‖ ≤ (8/w)*dist y x := by
    intro z hz
    have hb := hLip.dist_le_mul z (hball hz) x hxc
    rw [dist_eq_norm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 8/w))
  have hm := (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (mem_closedBall_self dist_nonneg)
      (show y ∈ closedBall x (dist y x) from Metric.mem_closedBall.mpr le_rfl)
  change ‖(f y-D x (y-x))-(f x-D x (x-x))‖ ≤ (8/w)*dist y x*‖y-x‖ at hm
  change f x = w at hx
  change f y = w at hy
  simp only [sub_self,map_zero,sub_zero,hx,hy,sub_sub_cancel_left,norm_neg,
    Real.norm_eq_abs] at hm
  have hm' : |D x (y-x)| ≤ (8/w)*‖y-x‖ ^ 2 := by
    convert hm using 1
    rw [dist_eq_norm]
    ring
  have hnorm := half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR ρ hρ hρw hxc
  have hnormpos : 0 < ‖D x‖ := (by norm_num : (0:ℝ)<1/2).trans_le hnorm
  have hinv : ‖D x‖⁻¹ ≤ 2 :=
    (inv_le_comm₀ hnormpos (by norm_num : (0:ℝ)<2)).mpr (by norm_num; exact hnorm)
  calc
    _ = ‖D x‖⁻¹*|D x (y-x)| := by
      rw [SmoothLevel.normal,real_inner_smul_left,SmoothLevel.inner_scalarGradient,
        abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),SmoothLevel.norm_scalarGradient]
    _ ≤ 2*((8/w)*‖y-x‖ ^ 2) :=
      mul_le_mul hinv hm' (abs_nonneg _) (by norm_num)
    _ = (16/w)*‖y-x‖ ^ 2 := by ring

/-- The actual ambient normal-offset map of the smoothed level. -/
def smoothDistanceNormalTube (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) (p : E × ℝ) : E :=
  p.1+p.2 • SmoothLevel.normal (smoothDistance S ρ hρ) p.1

/-- Reach of the original compact set gives a genuine global injective
normal strip of radius `w/128` for its concrete smoothed distance level. -/
theorem smoothDistanceNormalTube_injOn (hS : IsCompact S) (R : ℝ)
    (hreach : ∀ z ∈ thickening R S, ∃! p : E,p ∈ S ∧ dist z p = infDist z S)
    {w : ℝ} (hw : 0 < w) (hwR : w ≤ R/8)
    (ρ : ℝ) (hρ : 0 < ρ) (hρw : ρ ≤ w/64) :
    InjOn (smoothDistanceNormalTube S ρ hρ)
      ({x : E | smoothDistance S ρ hρ x = w} ×ˢ Ioo (-(w/128)) (w/128)) := by
  apply normalOffset_injOn_of_short_chord_bound (C := 16/w)
    (SmoothLevel.normal (smoothDistance S ρ hρ)) (by positivity)
  · have he : 2*(w/128)*(16/w) = (1/4 : ℝ) := by field_simp; ring
    rw [he]
    norm_num
  · intro x hx
    exact (smoothDistance_level_regular hS R hreach hw hwR ρ hρ hρw hx).2.1
  · intro x hx y hy hxy
    apply abs_inner_smoothDistance_normal_chord_le hS R hreach hw hwR ρ hρ hρw hx hy
    linarith

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.normalOffset_injOn_of_short_chord_bound,
      ``ExtendibilityPaper.Geometry.closedBall_subset_distanceLevelBand_of_smooth_level,
      ``ExtendibilityPaper.Geometry.abs_inner_smoothDistance_normal_chord_le,
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalTube,
      ``ExtendibilityPaper.Geometry.smoothDistanceNormalTube_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
