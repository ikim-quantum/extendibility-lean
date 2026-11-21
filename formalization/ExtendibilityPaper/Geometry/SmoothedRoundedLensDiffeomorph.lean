import ExtendibilityPaper.Geometry.RoundedLensVerticalStretch
import ExtendibilityPaper.Geometry.StandardRoundedCylinder

/-! # A genuine ambient diffeomorphism onto the actual rounded lens

The standard constant-height rounded cylinder is sent exactly to the rounded
body by the actual smoothed base diffeomorphism and monotone vertical stretch.
The base and midpoint equator are preserved with their stated coordinates.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.Geometry

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def lensMidpoint (lower upper : E → ℝ) (z : E) : ℝ := (lower z+upper z)/2
def lensHalfGap (lower upper : E → ℝ) (z : E) : ℝ := (upper z-lower z)/2

def graphLensVerticalDiffeomorph {b : ℝ} (hb : 0 < b) {lower upper : E → ℝ}
    (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) :
    Diffeomorph 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E × ℝ) (E × ℝ) (E × ℝ) ∞ :=
  verticalStretchDiffeomorph hb ((hl.add hu).div_const 2) ((hu.sub hl).div_const 2)
    (fun z => div_nonneg (sub_nonneg.mpr (horder z)) (by norm_num))

@[simp] theorem graphLensVerticalDiffeomorph_apply {b : ℝ} (hb : 0 < b)
    {lower upper : E → ℝ} (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) (p : E × ℝ) :
    graphLensVerticalDiffeomorph hb hl hu horder p =
      (p.1, lensMidpoint lower upper p.1+p.2+
        lensHalfGap lower upper p.1*verticalStretchSign b p.2) := rfl

/-- Lifting a base diffeomorphism while keeping the vertical coordinate.
Both sides use the ordinary normed-product smooth model. -/
def horizontalDiffeomorph (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) :
    Diffeomorph 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E × ℝ) (E × ℝ) (E × ℝ) ∞ where
  toEquiv := e.toEquiv.prodCongr (Equiv.refl ℝ)
  contMDiff_toFun := ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff

omit [CompleteSpace E] in
@[simp] theorem horizontalDiffeomorph_apply
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) (p : E × ℝ) :
    horizontalDiffeomorph e p = (e p.1, p.2) := rfl

/-- The same explicit maps in the genuine Euclidean product ambient. -/
def graphLensAmbientDiffeomorph (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞)
    {b : ℝ} (hb : 0 < b) {lower upper : E → ℝ}
    (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) :
    Diffeomorph 𝓘(ℝ,WithLp 2 (E × ℝ)) 𝓘(ℝ,WithLp 2 (E × ℝ))
      (WithLp 2 (E × ℝ)) (WithLp 2 (E × ℝ)) ∞ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toDiffeomorph.trans
    ((horizontalDiffeomorph e).trans
      ((graphLensVerticalDiffeomorph hb hl hu horder).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toDiffeomorph))

@[simp] theorem graphLensAmbientDiffeomorph_apply
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {b : ℝ} (hb : 0 < b)
    {lower upper : E → ℝ} (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) (p : WithLp 2 (E × ℝ)) :
    graphLensAmbientDiffeomorph e hb hl hu horder p =
      WithLp.toLp 2 (e p.fst, lensMidpoint lower upper (e p.fst)+p.snd+
        lensHalfGap lower upper (e p.fst)*verticalStretchSign b p.snd) := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem verticalStretch_roundedGraphLens_mem_iff {η b : ℝ} (hη : 0 < η)
    (hb : 4*η ≤ b) (ψ lower upper : E → ℝ) (horder : ∀ z, lower z ≤ upper z)
    (p : E × ℝ) :
    WithLp.toLp 2 (verticalStretch b (lensMidpoint lower upper) (lensHalfGap lower upper) p) ∈
        roundedGraphLens η b ψ lower upper ↔
      WithLp.toLp 2 p ∈ roundedGraphLens η b ψ (fun _ => 0) (fun _ => 0) := by
  have hbpos : 0 < b := by linarith
  let θ := smoothMaximumZeroThreshold η hη (ψ p.1)
  let f := fun t => (verticalStretch b (lensMidpoint lower upper) (lensHalfGap lower upper) (p.1,t)).2
  have hf : StrictMono f := verticalStretch_fiber_strictMono hbpos _ _ p.1
    (div_nonneg (sub_nonneg.mpr (horder p.1)) (by norm_num))
  have hθ : -η ≤ θ := (smoothMaximumZeroThreshold_mem hη (ψ p.1)).1
  have hlo : f (-b-θ) = lower p.1-b-θ := by
    dsimp [f, verticalStretch, lensMidpoint, lensHalfGap]
    rw [verticalStretchSign_neg_one hbpos (by linarith : -b-θ ≤ -b/2)]
    ring
  have hup : f (b+θ) = upper p.1+b+θ := by
    dsimp [f, verticalStretch, lensMidpoint, lensHalfGap]
    rw [verticalStretchSign_one hbpos (by linarith : b/2 ≤ b+θ)]
    ring
  rw [roundedGraphLens_mem_iff_vertical hη hb ψ lower upper horder,
    roundedGraphLens_mem_iff_vertical hη hb ψ (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)]
  change (ψ p.1 ≤ 0 ∧ lower p.1-b-θ ≤ f p.2 ∧ f p.2 ≤ upper p.1+b+θ) ↔
    (ψ p.1 ≤ 0 ∧ 0-b-θ ≤ p.2 ∧ p.2 ≤ 0+b+θ)
  rw [← hlo, ← hup, hf.le_iff_le, hf.le_iff_le]
  simp only [zero_sub, zero_add]

theorem graphLensAmbientDiffeomorph_mem_iff
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {η b : ℝ} (hη : 0 < η)
    (hb : 4*η ≤ b) (hbpos : 0 < b) {ψ sourceSide lower upper : E → ℝ}
    (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) (hside : ∀ z, ψ (e z) = sourceSide z)
    (p : WithLp 2 (E × ℝ)) :
    graphLensAmbientDiffeomorph e hbpos hl hu horder p ∈ roundedGraphLens η b ψ lower upper ↔
      p ∈ roundedGraphLens η b sourceSide (fun _ => 0) (fun _ => 0) := by
  change WithLp.toLp 2 (verticalStretch b (lensMidpoint lower upper) (lensHalfGap lower upper)
    (e p.fst, p.snd)) ∈ _ ↔ _
  rw [verticalStretch_roundedGraphLens_mem_iff hη hb ψ lower upper horder]
  change smoothMaximum η (ψ (e p.fst))
    (smoothMaximum η (0-b-p.snd) (p.snd-0-b)) ≤ 0 ↔
      smoothMaximum η (sourceSide p.fst)
        (smoothMaximum η (0-b-p.snd) (p.snd-0-b)) ≤ 0
  rw [hside]

theorem graphLensAmbientDiffeomorph_image
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {η b : ℝ} (hη : 0 < η)
    (hb : 4*η ≤ b) (hbpos : 0 < b) {ψ sourceSide lower upper : E → ℝ}
    (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) (hside : ∀ z, ψ (e z) = sourceSide z) :
    graphLensAmbientDiffeomorph e hbpos hl hu horder ''
        roundedGraphLens η b sourceSide (fun _ => 0) (fun _ => 0) =
      roundedGraphLens η b ψ lower upper := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (graphLensAmbientDiffeomorph_mem_iff e hη hb hbpos hl hu horder hside x).mpr hx
  · intro hp
    let D := graphLensAmbientDiffeomorph e hbpos hl hu horder
    refine ⟨D.symm p, ?_, D.apply_symm_apply p⟩
    apply (graphLensAmbientDiffeomorph_mem_iff e hη hb hbpos hl hu horder hside (D.symm p)).mp
    simpa only [D, Diffeomorph.apply_symm_apply] using hp

@[simp] theorem graphLensAmbientDiffeomorph_midpoint
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {b : ℝ} (hb : 0 < b)
    {lower upper : E → ℝ} (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) (z : E) :
    graphLensAmbientDiffeomorph e hb hl hu horder (WithLp.toLp 2 (z, 0)) =
      WithLp.toLp 2 (e z, lensMidpoint lower upper (e z)) := by
  simp only [graphLensAmbientDiffeomorph_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    verticalStretchSign_zero, mul_zero, add_zero]

/-- The same global diffeomorphism preserves the upper-side label relative
to the chosen midpoint graph. -/
theorem graphLensAmbientDiffeomorph_above_midpoint_iff
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {b : ℝ} (hb : 0 < b)
    {lower upper : E → ℝ} (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) (p : WithLp 2 (E × ℝ)) :
    lensMidpoint lower upper (e p.fst) ≤
      (graphLensAmbientDiffeomorph e hb hl hu horder p).snd ↔ 0 ≤ p.snd := by
  have hf := verticalStretch_fiber_strictMono hb (lensMidpoint lower upper)
    (lensHalfGap lower upper) (e p.fst)
    (div_nonneg (sub_nonneg.mpr (horder (e p.fst))) (by norm_num))
  simpa only [graphLensAmbientDiffeomorph_apply, WithLp.toLp_snd, verticalStretch,
    verticalStretchSign_zero, mul_zero, add_zero] using
      (hf.le_iff_le (a := 0) (b := p.snd))

theorem graphLensAmbientDiffeomorph_below_midpoint_iff
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E E ∞) {b : ℝ} (hb : 0 < b)
    {lower upper : E → ℝ} (hl : ContDiff ℝ ∞ lower) (hu : ContDiff ℝ ∞ upper)
    (horder : ∀ z, lower z ≤ upper z) (p : WithLp 2 (E × ℝ)) :
    (graphLensAmbientDiffeomorph e hb hl hu horder p).snd ≤
      lensMidpoint lower upper (e p.fst) ↔ p.snd ≤ 0 := by
  have hf := verticalStretch_fiber_strictMono hb (lensMidpoint lower upper)
    (lensHalfGap lower upper) (e p.fst)
    (div_nonneg (sub_nonneg.mpr (horder (e p.fst))) (by norm_num))
  simpa only [graphLensAmbientDiffeomorph_apply, WithLp.toLp_snd, verticalStretch,
    verticalStretchSign_zero, mul_zero, add_zero] using
      (hf.le_iff_le (a := p.snd) (b := 0))

end General

section Actual
variable {d : ℕ} {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

/-- One actual global ambient C∞ diffeomorphism, chosen before the rounding
scale η, combines the smoothed base and the monotone vertical stretch. -/
def smoothedRoundedLensAmbientDiffeomorph :
    Diffeomorph 𝓘(ℝ,WithLp 2 (Ambient d × ℝ)) 𝓘(ℝ,WithLp 2 (Ambient d × ℝ))
      (WithLp 2 (Ambient d × ℝ)) (WithLp 2 (Ambient d × ℝ)) ∞ :=
  graphLensAmbientDiffeomorph
    (smoothNearIdentityAtScaleDiffeomorph d ρ (diskSheetBase f) hρ
      (diskSheetBase_lipschitz_deviation hf)) hb
    (smoothedSheetHeight_spec d hρ f hf).1 (smoothedSheetHeight_spec d hρ g hg).1
    (smoothedSheetHeight_le ρ hf hg hfg horder)

@[simp] theorem smoothedRoundedLensAmbientDiffeomorph_apply (p : WithLp 2 (Ambient d × ℝ)) :
    smoothedRoundedLensAmbientDiffeomorph hρ hb f g hf hg hfg horder p =
      WithLp.toLp 2 (smoothedSheetBase d ρ f p.fst,
        (smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f p.fst) +
          smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f p.fst))/2 + p.snd +
        ((smoothedSheetHeight d ρ g hg (smoothedSheetBase d ρ f p.fst) -
          smoothedSheetHeight d ρ f hf (smoothedSheetBase d ρ f p.fst))/2)*
            verticalStretchSign b p.snd) := rfl

theorem smoothedRoundedLensAmbientDiffeomorph_image {η : ℝ} (hη : 0 < η) (hround : 4*η ≤ b) :
    smoothedRoundedLensAmbientDiffeomorph hρ hb f g hf hg hfg horder ''
      standardRoundedCylinder (E := Ambient d) η b =
        smoothedRoundedLens d ρ hρ f g hf hg η b :=
  graphLensAmbientDiffeomorph_image _ hη hround hb _ _ _
    (smoothedLensSide_apply_base hρ f hf)

@[simp] theorem smoothedRoundedLensAmbientDiffeomorph_midpoint (x : Ambient d) :
    smoothedRoundedLensAmbientDiffeomorph hρ hb f g hf hg hfg horder (WithLp.toLp 2 (x,0)) =
      WithLp.toLp 2 (smoothedSheetBase d ρ f x,
        smoothedEquatorHeight d ρ f g hf hg (smoothedSheetBase d ρ f x)) := by
  rw [smoothedRoundedLensAmbientDiffeomorph_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, verticalStretchSign_zero, mul_zero, add_zero]
  congr 2
  simp only [smoothedEquatorHeight, smul_eq_mul]
  ring

theorem smoothedRoundedLensAmbientDiffeomorph_equator_image :
    smoothedRoundedLensAmbientDiffeomorph hρ hb f g hf hg hfg horder ''
      {p : WithLp 2 (Ambient d × ℝ) | ‖p.fst‖ = 1 ∧ p.snd = 0} =
        smoothedEquator d ρ f g hf hg := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he : x = WithLp.toLp 2 (x.fst, 0) := by
      exact congrArg (WithLp.toLp 2) (Prod.ext rfl hx.2)
    rw [he, smoothedRoundedLensAmbientDiffeomorph_midpoint]
    exact ⟨x.fst, by simpa only [mem_sphere, dist_zero_right] using hx.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨WithLp.toLp 2 (x,0), ⟨by simpa only [mem_sphere, dist_zero_right, WithLp.toLp_fst] using hx, rfl⟩,
      smoothedRoundedLensAmbientDiffeomorph_midpoint hρ hb f g hf hg hfg horder x⟩

end Actual
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.graphLensVerticalDiffeomorph,
      ``ExtendibilityPaper.Geometry.horizontalDiffeomorph,
      ``ExtendibilityPaper.Geometry.graphLensAmbientDiffeomorph,
      ``ExtendibilityPaper.Geometry.verticalStretch_roundedGraphLens_mem_iff,
      ``ExtendibilityPaper.Geometry.graphLensAmbientDiffeomorph_image,
      ``ExtendibilityPaper.Geometry.graphLensAmbientDiffeomorph_above_midpoint_iff,
      ``ExtendibilityPaper.Geometry.graphLensAmbientDiffeomorph_below_midpoint_iff,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensAmbientDiffeomorph,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensAmbientDiffeomorph_apply,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensAmbientDiffeomorph_image,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensAmbientDiffeomorph_midpoint,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensAmbientDiffeomorph_equator_image] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
