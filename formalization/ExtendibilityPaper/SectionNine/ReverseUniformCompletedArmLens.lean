import ExtendibilityPaper.SectionNine.ReverseCompletedArmRecipe
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiskReach

/-! # The quantitative cap band of the actual smooth replacement lens

A stereographic cap of a smooth disk is a coordinate object. Tameness of the
boundary and reach of the equator do not determine its width, since a smooth
reparametrization of the source ball changes the cap and leaves both
unchanged. The width is therefore read off the parametrization of the actual
replacement: the radial map onto the standard rounded cylinder followed by
the graph map of the lens. Near the equator the boundary is the vertical
side of the lens, and the source latitude is the vertical displacement from
the equator up to explicit factors. The cap `{-c ≤ last coordinate}` then
lies within `55c/32` of the upper patch, and every boundary point outside
it is at distance at least `21c/40` from the upper patch. The same holds
with the two patches exchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm
open ExtendibilityPaper.Geometry RoundBall SmoothedRoundedLens ReverseCompletedArm

section Transition

/-- The smooth transition lies below the identity on the first half of its
interval. -/
theorem smoothTransition_le_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    Real.smoothTransition x ≤ x := by
  rcases h0.eq_or_lt with rfl | hx
  · rw [Real.smoothTransition.zero_of_nonpos le_rfl]
  have hx1 : 0 < 1 - x := by linarith
  have hA : expNegInvGlue x = Real.exp (-x⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hx]
  have hB : expNegInvGlue (1-x) = Real.exp (-(1-x)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hx1]
  have hApos : 0 < Real.exp (-x⁻¹) := Real.exp_pos _
  have hBpos : 0 < Real.exp (-(1-x)⁻¹) := Real.exp_pos _
  change expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1-x)) ≤ x
  rw [hA, hB, div_le_iff₀ (by positivity)]
  set u := x⁻¹ - (1-x)⁻¹ with hu
  have hrel : Real.exp (-(1-x)⁻¹) = Real.exp (-x⁻¹) * Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    rw [hu]
    ring
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hxu : 1 - x ≤ x * (1 + u) := by
    have h2 : x * u = 1 - x/(1-x) := by
      rw [hu]
      field_simp
    have h3 : x/(1-x) ≤ 2*x := by
      rw [div_le_iff₀ hx1]
      nlinarith
    nlinarith
  have hfinal : 1 - x ≤ x * Real.exp u := hxu.trans (mul_le_mul_of_nonneg_left hexp hx.le)
  rw [hrel]
  nlinarith

/-- Near zero the vertical stretch profile is bounded by its linear rate. -/
theorem abs_verticalStretchSign_le {b y : ℝ} (hb : 0 < b) (hy : |y| ≤ b/4) :
    |verticalStretchSign b y| ≤ 2 * |y| / b := by
  have key (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ b/4) :
      0 ≤ verticalStretchSign b z ∧ verticalStretchSign b z ≤ 2*z/b := by
    have h1 : Real.smoothTransition (-2*z/b) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
    have h2 : Real.smoothTransition (2*z/b) ≤ 2*z/b :=
      smoothTransition_le_self (by positivity) (by rw [div_le_iff₀ hb]; linarith)
    unfold verticalStretchSign
    rw [h1, sub_zero]
    exact ⟨Real.smoothTransition.nonneg _,h2⟩
  rcases le_total 0 y with h | h
  · obtain ⟨k1,k2⟩ := key y h (by rwa [abs_of_nonneg h] at hy)
    rw [abs_of_nonneg k1, abs_of_nonneg h]
    exact k2
  · obtain ⟨k1,k2⟩ := key (-y) (by linarith) (by rwa [abs_of_nonpos h] at hy)
    have hneg := verticalStretchSign_neg b y
    rw [abs_of_nonpos (by linarith : verticalStretchSign b y ≤ 0), abs_of_nonpos h]
    linarith

theorem verticalStretchSign_nonneg {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    0 ≤ verticalStretchSign b y := by
  have h := verticalStretchSign_monotone hb hy
  rwa [verticalStretchSign_zero] at h

theorem verticalStretchSign_nonpos {b y : ℝ} (hb : 0 < b) (hy : y ≤ 0) :
    verticalStretchSign b y ≤ 0 := by
  have h := verticalStretchSign_monotone hb hy
  rwa [verticalStretchSign_zero] at h

end Transition

section Cylinder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {η b : ℝ}

local notation "W" => WithLp 2 (E × ℝ)

theorem cylinder_level_cases (hη : 0 < η) {q : W}
    (hq : standardRoundedCylinderFunction η b q = 0) :
    1 - η/2 ≤ ‖q.fst‖^2 ∨ b - η ≤ |q.snd| := by
  have h0 : smoothMaximum η (‖q.fst‖^2-1) (smoothMaximum η (0-b-q.snd) (q.snd-0-b)) = 0 := hq
  have h1 := smoothMaximum_le_max_add hη (‖q.fst‖^2-1)
    (smoothMaximum η (0-b-q.snd) (q.snd-0-b))
  have h2 := smoothMaximum_le_max_add hη (0-b-q.snd) (q.snd-0-b)
  rw [h0] at h1
  have hm : max (0-b-q.snd) (q.snd-0-b) ≤ |q.snd| - b :=
    max_le (by linarith [neg_le_abs q.snd]) (by linarith [le_abs_self q.snd])
  by_cases hu : 1 - η/2 ≤ ‖q.fst‖^2
  · exact Or.inl hu
  · right
    rcases le_max_iff.mp (by linarith : -(η/2) ≤ max (‖q.fst‖^2-1)
      (smoothMaximum η (0-b-q.snd) (q.snd-0-b))) with h | h
    · exact absurd (by linarith) hu
    · linarith

theorem cylinder_level_side (hη : 0 < η) {q : W}
    (hq : standardRoundedCylinderFunction η b q = 0) (hy : |q.snd| ≤ b - 2*η) :
    ‖q.fst‖ = 1 := by
  have h0 : smoothMaximum η (‖q.fst‖^2-1) (smoothMaximum η (0-b-q.snd) (q.snd-0-b)) = 0 := hq
  have h2 := smoothMaximum_le_max_add hη (0-b-q.snd) (q.snd-0-b)
  have hm : max (0-b-q.snd) (q.snd-0-b) ≤ |q.snd| - b :=
    max_le (by linarith [neg_le_abs q.snd]) (by linarith [le_abs_self q.snd])
  generalize smoothMaximum η (0-b-q.snd) (q.snd-0-b) = v at h0 h2
  generalize hu : ‖q.fst‖^2-1 = u at h0
  have hv : v ≤ -η := by linarith
  have hu0 : u = 0 := by
    by_cases h1 : η ≤ u - v
    · rwa [smoothMaximum_eq_left hη h1] at h0
    · exfalso
      by_cases h3 : η ≤ v - u
      · rw [smoothMaximum_eq_right hη h3] at h0
        linarith
      · have habs : |u - v| ≤ η := abs_le.mpr ⟨by linarith,by linarith⟩
        have hs := smoothAbs_le_of_abs_le hη habs
        have hdef : smoothMaximum η u v = (u + v + smoothAbs η (u - v))/2 := rfl
        rw [hdef] at h0
        linarith
  have hsq : ‖q.fst‖^2 = 1^2 := by linarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

local notation "Dc" => standardRoundedCylinderDiffeomorph (E := E) hη hηsmall hb

theorem cylinder_ray (p : W) : ∃ t : ℝ, 0 < t ∧ Dc p = t • p :=
  SmoothConvexRadial.ray_preserved
    (standardRoundedCylinderFunction_contDiff (E := E) η b)
    (standardRoundedCylinderFunction_convex hη b) (isCompact_standardRoundedCylinder hη b)
    (standardRoundedCylinderFunction_zero_neg hη (by linarith) (by linarith)) p

theorem cylinder_level {p : W} (hp : ‖p‖ = 1) :
    standardRoundedCylinderFunction η b (Dc p) = 0 := by
  have h : Dc p ∈ Dc '' sphere 0 1 := mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hp)
  rw [standardRoundedCylinderDiffeomorph_image_sphere] at h
  exact h

theorem unit_fst_sq {p : W} (hp : ‖p‖ = 1) : ‖p.fst‖^2 = 1 - p.snd^2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p
  rw [hp, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- A unit vector at latitude at least `c` from the equator is sent to a
point of the cylinder at height at least `3c/4`. -/
theorem cylinder_far {p : W} (hp : ‖p‖ = 1) {c : ℝ} (hc : c ≤ |p.snd|) (hc0 : 0 ≤ c)
    (hcb : 3/4*c ≤ b - η) : 3/4*c ≤ |(Dc p).snd| := by
  obtain ⟨t,ht,he⟩ := cylinder_ray hη hηsmall hb p
  rcases cylinder_level_cases hη (cylinder_level hη hηsmall hb hp) with h | h
  · rw [he, WithLp.smul_fst, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      unit_fst_sq hp] at h
    have ht34 : 3/4 ≤ t := by
      by_contra hcon
      have hlt : t < 3/4 := not_le.mp hcon
      have ht2 : t^2 < 9/16 := by nlinarith
      nlinarith [sq_nonneg p.snd]
    rw [he, WithLp.smul_snd, smul_eq_mul, abs_mul, abs_of_pos ht]
    nlinarith [abs_nonneg p.snd]
  · linarith

/-- A unit vector at latitude at most `c` from the equator is sent to the
exact vertical side of the cylinder, at height at most `5c/4`. -/
theorem cylinder_near {p : W} (hp : ‖p‖ = 1) {c : ℝ} (hc : |p.snd| ≤ c) (hc2 : c ≤ 1/2)
    (hcb : 5/4*c ≤ b - 2*η) : ‖(Dc p).fst‖ = 1 ∧ |(Dc p).snd| ≤ 5/4*c := by
  obtain ⟨t,ht,he⟩ := cylinder_ray hη hηsmall hb p
  have hlevel := cylinder_level hη hηsmall hb hp
  have hmem : Dc p ∈ standardRoundedCylinder η b := le_of_eq hlevel
  have hfst := (standardRoundedCylinder_bounds hη hmem).1
  have hps : p.snd^2 ≤ 1/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg p.snd) (hc.trans hc2) 2
    rw [sq_abs] at h
    linarith
  have hpf : 4/5 ≤ ‖p.fst‖ := by
    by_contra hcon
    have hlt : ‖p.fst‖ < 4/5 := not_le.mp hcon
    have h2 : ‖p.fst‖^2 < 16/25 := by nlinarith [norm_nonneg p.fst]
    rw [unit_fst_sq hp] at h2
    linarith
  have ht54 : t ≤ 5/4 := by
    rw [he, WithLp.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hfst
    nlinarith
  have hsnd : |(Dc p).snd| ≤ 5/4*c := by
    rw [he, WithLp.smul_snd, smul_eq_mul, abs_mul, abs_of_pos ht]
    nlinarith [abs_nonneg p.snd]
  exact ⟨cylinder_level_side hη hlevel (hsnd.trans hcb),hsnd⟩

end Cylinder

section Wall
variable {d : ℕ} (ρ : ℝ) (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

/-- The vertical displacement from the graph of the equator height. -/
def wall (P : WithLp 2 (Ambient d × ℝ)) : ℝ :=
  P.snd - (smoothedSheetHeight d ρ f hf P.fst + smoothedSheetHeight d ρ g hg P.fst)/2

end Wall

section Lens
variable {d : ℕ} {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "Λ" => smoothedRoundedLensAmbientDiffeomorph hρ hb f g hf hg hfg horder

local notation "wl" => wall ρ f g hf hg

theorem wall_lens (q : W) :
    wl (Λ q) = q.snd + (up (smoothedSheetBase d ρ f q.fst) -
      lo (smoothedSheetBase d ρ f q.fst))/2 * verticalStretchSign b q.snd := by
  rw [smoothedRoundedLensAmbientDiffeomorph_apply]
  unfold wall
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  ring

include hfg horder in
theorem halfGap_nonneg (z : Ambient d) : 0 ≤ (up z - lo z)/2 := by
  have h := smoothedSheetHeight_le ρ hf hg hfg horder z
  linarith

theorem wall_lens_ge (q : W) (hq : 0 ≤ q.snd) : q.snd ≤ wl (Λ q) := by
  rw [wall_lens]
  have h := mul_nonneg (halfGap_nonneg f g hf hg hfg horder (ρ := ρ)
    (smoothedSheetBase d ρ f q.fst)) (verticalStretchSign_nonneg hb hq)
  linarith

theorem wall_lens_le (q : W) (hq : q.snd ≤ 0) : wl (Λ q) ≤ q.snd := by
  rw [wall_lens]
  have h := mul_nonpos_of_nonneg_of_nonpos (halfGap_nonneg f g hf hg hfg horder (ρ := ρ)
    (smoothedSheetBase d ρ f q.fst)) (verticalStretchSign_nonpos hb hq)
  linarith

include hρ in
/-- The wall function changes by at most `10/7` of the distance. -/
theorem wall_dist (P Q : W) : 7/10*|wl P - wl Q| ≤ dist P Q := by
  have hl := ((smoothedSheetHeight_spec d hρ f hf).2.1).dist_le_mul P.fst Q.fst
  have hu := ((smoothedSheetHeight_spec d hρ g hg).2.1).dist_le_mul P.fst Q.fst
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hl hu
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (P - Q)
  have hfst : (P - Q).fst = P.fst - Q.fst := rfl
  have hsnd : (P - Q).snd = P.snd - Q.snd := rfl
  rw [hfst, hsnd, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm] at hsq
  set A := dist P.fst Q.fst with hA
  set B := |P.snd - Q.snd| with hB
  have hA0 : 0 ≤ A := dist_nonneg
  have hB0 : 0 ≤ B := abs_nonneg _
  have hw : |wl P - wl Q| ≤ A + B := by
    unfold wall
    have hl' := abs_le.mp hl
    have hu' := abs_le.mp hu
    have hB' := abs_le.mp (le_refl B)
    rw [abs_le]
    constructor <;> linarith [hl'.1, hl'.2, hu'.1, hu'.2, hB'.1, hB'.2]
  by_contra hcon
  have hlt : dist P Q < 7/10*|wl P - wl Q| := not_le.mp hcon
  have hlt2 : dist P Q < 7/10*(A + B) := hlt.trans_le (by linarith)
  have h2 : dist P Q^2 < (7/10*(A + B))^2 := pow_lt_pow_left₀ hlt2 dist_nonneg (by norm_num)
  nlinarith [sq_nonneg (A - B)]

include hρ in
/-- On the vertical side the lens moves a point from its equator point by
at most `11/8` of the source height. -/
theorem lens_side_dist (q : W) (hq : ‖q.fst‖ = 1) (hy : |q.snd| ≤ b/4) (hρb : ρ ≤ b/8) :
    dist (Λ q) (Λ (WithLp.toLp 2 (q.fst,0))) ≤ 11/8*|q.snd| := by
  set z := smoothedSheetBase d ρ f q.fst with hz
  set G := (up z - lo z)/2 with hG
  have hG0 : 0 ≤ G := halfGap_nonneg f g hf hg hfg horder (ρ := ρ) z
  have hgap := smoothedSheetHeight_boundary_gap hρ hf hg hfg hq
  rw [Real.dist_eq] at hgap
  have hGle : G ≤ 3/2*ρ := by
    have h := (abs_le.mp hgap).1
    rw [hG]
    linarith
  have hσ := abs_verticalStretchSign_le hb hy
  have hprod : |G * verticalStretchSign b q.snd| ≤ 3/8*|q.snd| := by
    rw [abs_mul, abs_of_nonneg hG0]
    have h1 : G * |verticalStretchSign b q.snd| ≤ 3/2*ρ * (2*|q.snd|/b) :=
      mul_le_mul hGle hσ (abs_nonneg _) (by positivity)
    have h2 : 3/2*ρ * (2*|q.snd|/b) = 3*ρ/b*|q.snd| := by field_simp
    have h3 : 3*ρ/b ≤ 3/8 := by
      rw [div_le_iff₀ hb]
      linarith
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (Λ q - Λ (WithLp.toLp 2 (q.fst,0)))
  have hfst : (Λ q - Λ (WithLp.toLp 2 (q.fst,0))).fst = 0 := by
    change z - z = 0
    exact sub_self z
  have hsnd : (Λ q - Λ (WithLp.toLp 2 (q.fst,0))).snd =
      q.snd + G * verticalStretchSign b q.snd := by
    change ((lo z + up z)/2 + q.snd + G * verticalStretchSign b q.snd) -
      ((lo z + up z)/2 + 0 + G * verticalStretchSign b 0) = _
    rw [verticalStretchSign_zero]
    ring
  rw [hfst, hsnd, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add, Real.norm_eq_abs,
    sq_abs, ← dist_eq_norm] at hsq
  have hbound : |q.snd + G * verticalStretchSign b q.snd| ≤ 11/8*|q.snd| := by
    have h := abs_add_le q.snd (G * verticalStretchSign b q.snd)
    linarith
  have hsq2 : dist (Λ q) (Λ (WithLp.toLp 2 (q.fst,0)))^2 ≤ (11/8*|q.snd|)^2 := by
    rw [hsq]
    have h := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    rwa [sq_abs] at h
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) (by norm_num)).mp hsq2

end Lens

end ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.smoothTransition_le_self,
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.cylinder_far,
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.cylinder_near,
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.wall_dist,
      ``ExtendibilityPaper.SectionNine.ReverseUniformCompletedArm.lens_side_dist] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
