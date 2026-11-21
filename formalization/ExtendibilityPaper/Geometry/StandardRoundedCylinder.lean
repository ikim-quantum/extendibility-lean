import ExtendibilityPaper.Geometry.RoundedGraphLensData
import ExtendibilityPaper.Geometry.SmoothMaximumZeroProfile
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Deriv

/-! The actual constant-height rounded cylinder used to parametrize the smooth
replacement. Convexity and radial transversality are proved from its defining
function, rather than supplied as a certificate for a smooth ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff
namespace ExtendibilityPaper.Geometry

theorem smoothMaximum_joint_convex {η : ℝ} (hη : 0 < η)
    (x y : ℝ × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    smoothMaximum η (a*x.1+b*y.1) (a*x.2+b*y.2) ≤
      a*smoothMaximum η x.1 x.2+b*smoothMaximum η y.1 y.2 := by
  have hh := (smoothAbs_convexOn hη).2 (mem_univ (x.1-x.2))
    (mem_univ (y.1-y.2)) ha hb hab
  simp only [smul_eq_mul] at hh
  rw [show a*(x.1-x.2)+b*(y.1-y.2) = (a*x.1+b*y.1)-(a*x.2+b*y.2) by ring] at hh
  unfold smoothMaximum
  nlinarith

section ConvexComposition
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem smoothMaximum_convexOn_comp {η : ℝ} (hη : 0 < η) {S : Set E}
    {f g : E → ℝ} (hf : ConvexOn ℝ S f) (hg : ConvexOn ℝ S g) :
    ConvexOn ℝ S (fun x => smoothMaximum η (f x) (g x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hff := hf.2 hx hy ha hb hab
  have hgg := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hff hgg ⊢
  exact ((smoothMaximum_monotone_left hη _ hff).trans
    (smoothMaximum_monotone_right hη _ hgg)).trans
      (smoothMaximum_joint_convex hη (f x,g x) (f y,g y) ha hb hab)
end ConvexComposition

section SupportingDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual derivative supports a differentiable convex function along
the ray from the origin. This also proves strict radial transversality when
the origin is strictly inside the zero sublevel. -/
theorem convex_fderiv_radial_lower {f : E → ℝ}
    (hc : ConvexOn ℝ univ f) {p : E} (hf : DifferentiableAt ℝ f p) :
    f p-f 0 ≤ fderiv ℝ f p p := by
  have hconv : ConvexOn ℝ univ (fun t : ℝ => f (t • p)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simpa only [smul_eq_mul, add_smul, mul_smul] using
      hc.2 (mem_univ (x • p)) (mem_univ (y • p)) ha hb hab
  have hd : HasDerivAt (fun t : ℝ => f (t • p)) (fderiv ℝ f p p) 1 := by
    have hf' : HasFDerivAt f (fderiv ℝ f p) ((1:ℝ) • p) := by simpa using hf.hasFDerivAt
    have hh := hf'.comp_hasDerivAt 1 ((hasDerivAt_id (1:ℝ)).smul_const p)
    simpa only [Function.comp_def, id_eq, one_smul] using hh
  have hh := hconv.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) (by norm_num) hd
  simpa [slope_def_field] using hh

theorem convex_zeroLevel_radial_pos {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hzero : f 0 < 0) {p : E} (hp : f p = 0) (hf : DifferentiableAt ℝ f p) :
    0 < fderiv ℝ f p p := by
  have hh := convex_fderiv_radial_lower hc hf
  rw [hp] at hh
  linarith
end SupportingDerivative

section Cylinder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def standardRoundedCylinderFunction (η b : ℝ) : WithLp 2 (E × ℝ) → ℝ :=
  roundedGraphLensFunction η b (fun z => ‖z‖^2-1) (fun _ => 0) (fun _ => 0)

def standardRoundedCylinder (η b : ℝ) : Set (WithLp 2 (E × ℝ)) :=
  {p | standardRoundedCylinderFunction η b p ≤ 0}

theorem standardRoundedCylinderFunction_contDiff (η b : ℝ) :
    ContDiff ℝ ∞ (standardRoundedCylinderFunction (E := E) η b) :=
  roundedGraphLensFunction_contDiff η b ((contDiff_norm_sq ℝ).sub contDiff_const)
    contDiff_const contDiff_const

theorem standardRoundedCylinderFunction_convex {η : ℝ} (hη : 0 < η) (b : ℝ) :
    ConvexOn ℝ univ (standardRoundedCylinderFunction (E := E) η b) := by
  have hnorm : ConvexOn ℝ univ (fun p : WithLp 2 (E × ℝ) => ‖p.fst‖^2) := by
    have hh := (convexOn_univ_norm (E := E)).pow (fun _ _ => norm_nonneg _) 2
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a c ha hc hac
    simpa only [WithLp.add_fst, WithLp.smul_fst, Pi.pow_apply] using
      hh.2 (mem_univ x.fst) (mem_univ y.fst) ha hc hac
  have hside : ConvexOn ℝ univ (fun p : WithLp 2 (E × ℝ) => ‖p.fst‖^2-1) := by
    exact hnorm.sub (concaveOn_const (c := (1:ℝ)) convex_univ)
  have hlo : ConvexOn ℝ univ (fun p : WithLp 2 (E × ℝ) => 0-b-p.snd) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a c _ _ hac
    simp only [WithLp.add_snd, WithLp.smul_snd, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t*b) hac]
  have hhi : ConvexOn ℝ univ (fun p : WithLp 2 (E × ℝ) => p.snd-0-b) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a c _ _ hac
    simp only [WithLp.add_snd, WithLp.smul_snd, smul_eq_mul]
    nlinarith [congrArg (fun t : ℝ => t*b) hac]
  exact smoothMaximum_convexOn_comp hη hside (smoothMaximum_convexOn_comp hη hlo hhi)

theorem standardRoundedCylinder_convex {η : ℝ} (hη : 0 < η) (b : ℝ) :
    Convex ℝ (standardRoundedCylinder (E := E) η b) := by
  simpa only [standardRoundedCylinder, sep_univ] using
    (standardRoundedCylinderFunction_convex (E := E) hη b).convex_le 0

omit [InnerProductSpace ℝ E] in
theorem standardRoundedCylinderFunction_zero_neg {η b : ℝ} (hη : 0 < η)
    (hηsmall : η < 1) (hb : η < b) :
    standardRoundedCylinderFunction (E := E) η b 0 < 0 := by
  have hh := roundedGraphLensFunction_le_max_add hη b
    (fun z : E => ‖z‖^2-1) (fun _ => 0) (fun _ => 0) 0
  change standardRoundedCylinderFunction (E := E) η b 0 ≤ _ at hh
  simp only [show (0 : WithLp 2 (E × ℝ)).fst = 0 from rfl,
    show (0 : WithLp 2 (E × ℝ)).snd = 0 from rfl,
    norm_zero, zero_pow (by norm_num : (2:ℕ)≠0),
    zero_sub, sub_zero, max_self] at hh
  have hm : max (-1:ℝ) (-b) < -η := max_lt (by linarith) (by linarith)
  linarith

theorem standardRoundedCylinder_radial_pos {η b : ℝ} (hη : 0 < η)
    (hηsmall : η < 1) (hb : η < b) {p : WithLp 2 (E × ℝ)}
    (hp : standardRoundedCylinderFunction η b p = 0) :
    0 < fderiv ℝ (standardRoundedCylinderFunction η b) p p :=
  convex_zeroLevel_radial_pos (standardRoundedCylinderFunction_convex hη b)
    (standardRoundedCylinderFunction_zero_neg hη hηsmall hb) hp
    ((standardRoundedCylinderFunction_contDiff η b).differentiable (by simp) p)

omit [InnerProductSpace ℝ E] in
theorem standardRoundedCylinder_subset_cylinder {η : ℝ} (hη : 0 < η) (b : ℝ) :
    standardRoundedCylinder (E := E) η b ⊆
      WithLp.toLp 2 '' ((closedBall (0:E) 1) ×ˢ Icc (-b) b) := by
  intro p hp
  have hh := roundedGraphLens_subset_constraints hη b
    (fun z : E => ‖z‖^2-1) (fun _ => 0) (fun _ => 0) hp
  refine ⟨(p.fst,p.snd), ⟨?_, ?_⟩, rfl⟩
  · rw [mem_closedBall_zero_iff]
    change ‖p.fst‖ ≤ 1
    have hs : ‖p.fst‖^2-1 ≤ 0 := hh.1
    nlinarith [norm_nonneg p.fst]
  · simpa using hh.2

theorem isCompact_standardRoundedCylinder [ProperSpace E] {η : ℝ} (hη : 0 < η) (b : ℝ) :
    IsCompact (standardRoundedCylinder (E := E) η b) := by
  have hK := ((isCompact_closedBall (0:E) 1).prod (isCompact_Icc (a := -b) (b := b))).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous
  exact hK.of_isClosed_subset
    (isClosed_le (standardRoundedCylinderFunction_contDiff η b).continuous continuous_const)
    (standardRoundedCylinder_subset_cylinder hη b)
end Cylinder
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.smoothMaximum_joint_convex,
      ``ExtendibilityPaper.Geometry.smoothMaximum_convexOn_comp,
      ``ExtendibilityPaper.Geometry.convex_fderiv_radial_lower,
      ``ExtendibilityPaper.Geometry.convex_zeroLevel_radial_pos,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderFunction_contDiff,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderFunction_convex,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinder_convex,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinderFunction_zero_neg,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinder_radial_pos,
      ``ExtendibilityPaper.Geometry.standardRoundedCylinder_subset_cylinder,
      ``ExtendibilityPaper.Geometry.isCompact_standardRoundedCylinder] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
