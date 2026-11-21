import ExtendibilityPaper.Geometry.SmoothConvexRadialDiffeomorph
import ExtendibilityPaper.Geometry.SmoothedRoundedLensDiffeomorph

/-! Actual global smooth parametrizations of the rounded replacement from
the unit ball. The standard radial map fixes the equator pointwise; the
physical graph map sends it to the prescribed midpoint equator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry

section Standard
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {η b : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

def standardRoundedCylinderDiffeomorph :
    Diffeomorph 𝓘(ℝ,WithLp 2 (E × ℝ)) 𝓘(ℝ,WithLp 2 (E × ℝ))
      (WithLp 2 (E × ℝ)) (WithLp 2 (E × ℝ)) ∞ :=
  SmoothConvexRadial.diffeomorph (standardRoundedCylinderFunction_contDiff η b)
    (standardRoundedCylinderFunction_convex hη b) (isCompact_standardRoundedCylinder hη b)
    (standardRoundedCylinderFunction_zero_neg hη (by linarith) (by linarith))

theorem standardRoundedCylinderDiffeomorph_image_closedBall :
    standardRoundedCylinderDiffeomorph (E := E) hη hηsmall hb '' closedBall 0 1 =
      standardRoundedCylinder η b :=
  SmoothConvexRadial.image_closedBall _ _ _ _

theorem standardRoundedCylinderDiffeomorph_image_sphere :
    standardRoundedCylinderDiffeomorph (E := E) hη hηsmall hb '' sphere 0 1 =
      {p | standardRoundedCylinderFunction η b p=0} :=
  SmoothConvexRadial.image_sphere _ _ _ _

theorem standardRoundedCylinderDiffeomorph_snd_nonneg_iff (p : WithLp 2 (E × ℝ)) :
    0 ≤ (standardRoundedCylinderDiffeomorph hη hηsmall hb p).snd ↔ 0 ≤ p.snd := by
  obtain ⟨t,ht,he⟩ := SmoothConvexRadial.ray_preserved
    (standardRoundedCylinderFunction_contDiff (E := E) η b)
    (standardRoundedCylinderFunction_convex hη b) (isCompact_standardRoundedCylinder hη b)
    (standardRoundedCylinderFunction_zero_neg hη (by linarith) (by linarith)) p
  change standardRoundedCylinderDiffeomorph hη hηsmall hb p=t • p at he
  rw [he,WithLp.smul_snd,smul_eq_mul]
  exact mul_nonneg_iff_of_pos_left ht

theorem standardRoundedCylinderDiffeomorph_snd_nonpos_iff (p : WithLp 2 (E × ℝ)) :
    (standardRoundedCylinderDiffeomorph hη hηsmall hb p).snd ≤ 0 ↔ p.snd ≤ 0 := by
  obtain ⟨t,ht,he⟩ := SmoothConvexRadial.ray_preserved
    (standardRoundedCylinderFunction_contDiff (E := E) η b)
    (standardRoundedCylinderFunction_convex hη b) (isCompact_standardRoundedCylinder hη b)
    (standardRoundedCylinderFunction_zero_neg hη (by linarith) (by linarith)) p
  change standardRoundedCylinderDiffeomorph hη hηsmall hb p=t • p at he
  rw [he,WithLp.smul_snd,smul_eq_mul]
  constructor <;> intro h <;> nlinarith

theorem standardRoundedCylinderDiffeomorph_fixes_equator {p : WithLp 2 (E × ℝ)}
    (hp : ‖p.fst‖=1 ∧ p.snd=0) :
    standardRoundedCylinderDiffeomorph hη hηsmall hb p = p := by
  have he : p=WithLp.toLp 2 (p.fst,0) := congrArg (WithLp.toLp 2) (Prod.ext rfl hp.2)
  have hn : ‖p‖=1 := by rw [he,WithLp.norm_toLp_fst]; exact hp.1
  have hz : standardRoundedCylinderFunction η b p=0 := by
    have hh := roundedGraphLensFunction_midpoint_eq_zero hη (by linarith : 2*η≤b)
      (fun z : E => ‖z‖^2-1) (fun _ => 0) (fun _ => 0)
      (by rw [hp.1]; norm_num : ‖p.fst‖^2-1=0) (le_refl (0:ℝ))
    simpa only [standardRoundedCylinderFunction, zero_add, zero_div, ← he] using hh
  have hr : ConvexRadialBoundary.radius (standardRoundedCylinderFunction η b) p=1 := by
    symm
    exact ConvexRadialBoundary.radius_unique
      (standardRoundedCylinderFunction_contDiff η b)
      (standardRoundedCylinder_convex hη b)
      (standardRoundedCylinderFunction_zero_neg hη (by linarith) (by linarith))
      (fun x hx => standardRoundedCylinder_radial_pos hη (by linarith) (by linarith) hx)
      (by norm_num : (0:ℝ)<1) (by simpa using hz)
  change SmoothConvexRadial.diffeomorph _ _ _ _ p=p
  rw [SmoothConvexRadial.sphere_apply _ _ _ _ hn,hr,one_smul]

theorem standardRoundedCylinderDiffeomorph_equator_image :
    standardRoundedCylinderDiffeomorph (E := E) hη hηsmall hb ''
      {p : WithLp 2 (E × ℝ) | ‖p.fst‖=1 ∧ p.snd=0} =
        {p : WithLp 2 (E × ℝ) | ‖p.fst‖=1 ∧ p.snd=0} := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [standardRoundedCylinderDiffeomorph_fixes_equator hη hηsmall hb hq]
  · intro hp
    exact ⟨p,hp,standardRoundedCylinderDiffeomorph_fixes_equator hη hηsmall hb hp⟩
end Standard

section Actual
variable {d : ℕ} {ρ η b : ℝ} (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

def smoothedRoundedLensDiskDiffeomorph :
    Diffeomorph 𝓘(ℝ,WithLp 2 (Ambient d × ℝ)) 𝓘(ℝ,WithLp 2 (Ambient d × ℝ))
      (WithLp 2 (Ambient d × ℝ)) (WithLp 2 (Ambient d × ℝ)) ∞ :=
  (standardRoundedCylinderDiffeomorph hη hηsmall hb).trans
    (smoothedRoundedLensAmbientDiffeomorph hρ (by linarith : 0<b) f g hf hg hfg horder)

theorem smoothedRoundedLensDiskDiffeomorph_image_closedBall :
    smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb '' closedBall 0 1 =
      smoothedRoundedLens d ρ hρ f g hf hg η b := by
  change (smoothedRoundedLensAmbientDiffeomorph hρ (by linarith : 0<b) f g hf hg hfg horder ∘
    standardRoundedCylinderDiffeomorph hη hηsmall hb) '' closedBall 0 1 = _
  rw [image_comp,standardRoundedCylinderDiffeomorph_image_closedBall]
  exact smoothedRoundedLensAmbientDiffeomorph_image hρ (by linarith) f g hf hg hfg horder hη hb

theorem smoothedRoundedLensDiskDiffeomorph_image_sphere :
    smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb '' sphere 0 1 =
      {p | smoothedRoundedLensFunction d ρ hρ f g hf hg η b p=0} := by
  let e := smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb
  have hs : sphere (0:WithLp 2 (Ambient d × ℝ)) 1 = frontier (closedBall 0 1) := by
    rw [frontier_closedBall]
    norm_num
  rw [hs]
  change e.toHomeomorph '' frontier (closedBall 0 1)=_
  rw [e.toHomeomorph.image_frontier]
  change frontier (smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb '' closedBall 0 1)=_
  rw [smoothedRoundedLensDiskDiffeomorph_image_closedBall]
  exact SmoothLevel.frontier_closedSublevel
    (smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).continuous
    (fun x hx => by
      have hh := smoothedRoundedLensFunction_level_regular hρ hf hg hfg horder hη hηsmall hb x hx
      exact fun he => by rw [he,norm_zero] at hh; norm_num at hh)

theorem smoothedRoundedLensDiskDiffeomorph_equator_image :
    smoothedRoundedLensDiskDiffeomorph hρ f g hf hg hfg horder hη hηsmall hb ''
      {p : WithLp 2 (Ambient d × ℝ) | ‖p.fst‖=1 ∧ p.snd=0} =
        smoothedEquator d ρ f g hf hg := by
  change (smoothedRoundedLensAmbientDiffeomorph hρ (by linarith : 0<b) f g hf hg hfg horder ∘
    standardRoundedCylinderDiffeomorph hη hηsmall hb) '' _ = _
  rw [image_comp,standardRoundedCylinderDiffeomorph_equator_image]
  exact smoothedRoundedLensAmbientDiffeomorph_equator_image hρ (by linarith) f g hf hg hfg horder
end Actual
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.standardRoundedCylinderDiffeomorph,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderDiffeomorph_image_closedBall,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderDiffeomorph_image_sphere,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderDiffeomorph_snd_nonneg_iff,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderDiffeomorph_snd_nonpos_iff,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderDiffeomorph_fixes_equator,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderDiffeomorph_equator_image,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensDiskDiffeomorph,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensDiskDiffeomorph_image_closedBall,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensDiskDiffeomorph_image_sphere,
      ``ExtendibilityPaper.Geometry.smoothedRoundedLensDiskDiffeomorph_equator_image] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
