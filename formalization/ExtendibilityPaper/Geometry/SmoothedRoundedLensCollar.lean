import ExtendibilityPaper.Geometry.SmoothedRoundedLensManifold
import ExtendibilityPaper.Geometry.SmoothedRoundedLensShape
import ExtendibilityPaper.Geometry.SmoothedRoundedLensNonempty
import ExtendibilityPaper.Geometry.RegularSublevelCollar

/-! # Actual inward normal collar and tameness of the rounded lens

The normalized gradient, its derivative and the injective two-sided strip
are transported through the fixed ambient linear isometry. The genuine
regular-sublevel collar construction then supplies the required inward
chart and smooth inverse at the same explicit positive radius.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold NNReal InnerProductSpace

namespace ExtendibilityPaper.Geometry

namespace SmoothLevel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Riesz gradients commute with actual orthonormal coordinate changes. -/
theorem scalarGradient_comp_isometry (e : E ≃ₗᵢ[ℝ] F) {f : E → ℝ}
    (hf : Differentiable ℝ f) (x : F) :
    scalarGradient (fun y => f (e.symm y)) x = e (scalarGradient f (e.symm x)) := by
  apply ext_inner_right ℝ
  intro y
  have hd : HasFDerivAt (fun y => f (e.symm y))
      ((fderiv ℝ f (e.symm x)).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
    (hf (e.symm x)).hasFDerivAt.comp x e.symm.toContinuousLinearEquiv.hasFDerivAt
  rw [inner_scalarGradient, hd.fderiv]
  have h := e.inner_map_map (scalarGradient f (e.symm x)) (e.symm y)
  rw [e.apply_symm_apply, inner_scalarGradient] at h
  exact h.symm

theorem normal_comp_isometry (e : E ≃ₗᵢ[ℝ] F) {f : E → ℝ}
    (hf : Differentiable ℝ f) (x : F) :
    normal (fun y => f (e.symm y)) x = e (normal f (e.symm x)) := by
  simp only [normal, scalarGradient_comp_isometry e hf x, e.norm_map, map_smul]

end SmoothLevel

namespace SmoothedRoundedLens

variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)

local notation "Φ₀" => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
local notation "Φ" => euclideanFunction d ρ hρ f g hf hg η b
local notation "hΦ₀" => smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b
local notation "hΦ" => euclideanFunction_contDiff d ρ hρ f g hf hg η b

theorem euclidean_normal (x : Ambient (d+1)) :
    SmoothLevel.normal Φ x = ambientEquiv d (SmoothLevel.normal Φ₀ ((ambientEquiv d).symm x)) :=
  SmoothLevel.normal_comp_isometry (ambientEquiv d) ((hΦ₀).differentiable (by simp)) x

/-- The actual physical collar radius; independent of the input sheets. -/
def collarRadius (hη : 0 < η) : ℝ :=
  1/(20*(smoothedRoundedLensDerivativeConstant d ρ η hρ hη:ℝ))

theorem collarRadius_pos (hη : 0 < η) : 0 < collarRadius d ρ hρ η hη := by
  have h := smoothedRoundedLensDerivativeConstant_pos d hρ hη
  unfold collarRadius
  positivity

/-- A positive coefficient depending only on the sheet dimension. -/
def collarCoefficient (d : ℕ) : ℝ := smoothedRoundedLensReachCoefficient d / 2

theorem collarCoefficient_pos (d : ℕ) : 0 < collarCoefficient d :=
  half_pos (smoothedRoundedLensReachCoefficient_pos d)

/-- Choosing the same physical radius for smoothing and rounding gives
the linear-in-radius collar estimate required for the replacement. -/
theorem scaled_collarRadius_le (hρ1 : ρ ≤ 1) :
    collarCoefficient d * ρ ≤ collarRadius d ρ hρ ρ hρ := by
  have h := smoothedRoundedLens_scaledRadius_le d hρ hρ1
  have he : (1/(10*(smoothedRoundedLensDerivativeConstant d ρ ρ hρ hρ:ℝ)))/2 =
      collarRadius d ρ hρ ρ hρ := by
    unfold collarRadius
    ring
  rw [← he]
  simpa only [collarCoefficient, div_mul_eq_mul_div] using div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)

variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)
include hfg horder hη hηsmall hb

local notation "κ" => collarRadius d ρ hρ η hη
local notation "M" => Source d ρ hρ f g hf hg η b
local notation "N" => Boundary d ρ hρ f g hf hg η b
local notation "hReg" => euclideanFunction_level_positive d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "sourceAtlas" => sourceChartedSpace d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "boundaryAtlas" => boundaryChartedSpace d ρ hρ f g hf hg η b hfg horder hη hηsmall hb

theorem boundary_nonempty : {x : Ambient (d+1) | Φ x=0}.Nonempty := by
  rw [← boundary_image]
  exact (smoothedRoundedLens_level_nonempty hρ hf hg hfg horder hη
    (by linarith) (by linarith)).image (ambientEquiv d)

theorem euclidean_normal_fderiv (x : N) :
    fderiv ℝ (SmoothLevel.normal Φ) x.val =
      ((ambientEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (SmoothLevel.normal Φ₀) ((ambientEquiv d).symm x.val))).comp
        (ambientEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hx : 0 < ‖fderiv ℝ Φ₀ ((ambientEquiv d).symm x.val)‖ := by
    rw [← euclideanFunction_fderiv_norm]
    exact hReg x
  have hn := ((SmoothLevel.contDiffAt_normal hΦ₀ hx).differentiableAt (by simp)).hasFDerivAt
  have he : SmoothLevel.normal Φ = fun y =>
      ambientEquiv d (SmoothLevel.normal Φ₀ ((ambientEquiv d).symm y)) :=
    funext (euclidean_normal d ρ hρ f g hf hg η b)
  rw [he]
  exact (((ambientEquiv d).toContinuousLinearEquiv.hasFDerivAt.comp _ hn).comp x.val
    (ambientEquiv d).symm.toContinuousLinearEquiv.hasFDerivAt).fderiv

/-- The shape bound is transported without enlarging its constant. -/
theorem euclidean_normal_shape_bound (x : N) (v : Ambient (d+1)) :
    κ * ‖fderiv ℝ (SmoothLevel.normal Φ) x.val v‖ ≤ ‖v‖ := by
  rw [euclidean_normal_fderiv d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x]
  change κ * ‖ambientEquiv d
    (fderiv ℝ (SmoothLevel.normal Φ₀) ((ambientEquiv d).symm x.val)
      ((ambientEquiv d).symm v))‖ ≤ ‖v‖
  rw [(ambientEquiv d).norm_map]
  have h := smoothedRoundedLens_normal_shape_bound hρ hf hg hfg horder hη hηsmall hb
    x.property ((ambientEquiv d).symm v)
  simpa only [collarRadius, (ambientEquiv d).symm.norm_map] using h

theorem euclidean_normalMap_injOn :
    InjOn (NormalTube.normalMap (Subtype.val : N → Ambient (d+1))
      (fun x => SmoothLevel.normal Φ x.val)) (univ ×ˢ Ioo (-κ) κ) := by
  intro p hp q hq he
  let p₀ : {x : WithLp 2 (Ambient d × ℝ) // Φ₀ x=0} :=
    ⟨(ambientEquiv d).symm p.1.val, p.1.property⟩
  let q₀ : {x : WithLp 2 (Ambient d × ℝ) // Φ₀ x=0} :=
    ⟨(ambientEquiv d).symm q.1.val, q.1.property⟩
  have he₀ : NormalTube.normalMap Subtype.val (fun x => SmoothLevel.normal Φ₀ x.val) (p₀,p.2) =
      NormalTube.normalMap Subtype.val (fun x => SmoothLevel.normal Φ₀ x.val) (q₀,q.2) := by
    apply (ambientEquiv d).injective
    change ambientEquiv d (p₀.val+p.2 • SmoothLevel.normal Φ₀ p₀.val) =
      ambientEquiv d (q₀.val+q.2 • SmoothLevel.normal Φ₀ q₀.val)
    simpa only [map_add, map_smul, p₀, q₀, LinearIsometryEquiv.apply_symm_apply,
      ← euclidean_normal, NormalTube.normalMap] using he
  have h := smoothedRoundedLens_normalMap_injOn hρ hf hg hfg horder hη hηsmall hb
    (show (p₀,p.2) ∈ univ ×ˢ Ioo (-κ) κ from ⟨mem_univ _,hp.2⟩)
    (show (q₀,q.2) ∈ univ ×ˢ Ioo (-κ) κ from ⟨mem_univ _,hq.2⟩) he₀
  apply Prod.ext
  · apply Subtype.ext
    apply (ambientEquiv d).symm.injective
    exact congrArg (fun z => z.1.val) h
  · exact (Prod.mk.inj h).2

theorem curvatureBound :
    letI := sourceAtlas
    letI := boundaryAtlas
    (immersion d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).CurvatureBound
      (normal d ρ hρ f g hf hg η b hfg horder hη hηsmall hb) κ := by
  let := sourceAtlas
  let := boundaryAtlas
  apply SmoothSublevel.curvature_of_tangential_bound hΦ hReg
  intro x hx v _
  exact euclidean_normal_shape_bound d ρ hρ f g hf hg η b hfg horder hη hηsmall hb ⟨x,hx⟩ v

/-- The actual one-sided smooth chart, with literal normal displacement,
constructed from the proved strip injectivity and shape bounds. -/
def collar :
    letI := sourceAtlas
    letI := boundaryAtlas
    (immersion d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).InnerNormalCollar
      (normal d ρ hρ f g hf hg η b hfg horder hη hηsmall hb) κ := by
  letI := sourceAtlas
  letI := boundaryAtlas
  apply SmoothSublevel.normalCollar hΦ hReg
    (isCompact_boundary d ρ hρ f g hf hg η b hfg horder hη hb)
    (boundary_nonempty d ρ hρ f g hf hg η b hfg horder hη hηsmall hb)
    (collarRadius_pos d ρ hρ η hη)
    (euclidean_normalMap_injOn d ρ hρ f g hf hg η b hfg horder hη hηsmall hb)
  intro x hx v _
  exact euclidean_normal_shape_bound d ρ hρ f g hf hg η b hfg horder hη hηsmall hb ⟨x,hx⟩ v

/-- Genuine tameness of the concrete smoothed rounded lens, with all
manifold, normal, curvature, collar and inverse data constructed above. -/
theorem isTame :
    letI := sourceAtlas
    letI := boundaryAtlas
    (immersion d ρ hρ f g hf hg η b hfg horder hη hηsmall hb).IsTame κ := by
  let := sourceAtlas
  let := boundaryAtlas
  exact ⟨collarRadius_pos d ρ hρ η hη,
    normal d ρ hρ f g hf hg η b hfg horder hη hηsmall hb,
    curvatureBound d ρ hρ f g hf hg η b hfg horder hη hηsmall hb,
    ⟨collar d ρ hρ f g hf hg η b hfg horder hη hηsmall hb⟩⟩

end SmoothedRoundedLens
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.scalarGradient_comp_isometry,
      ``ExtendibilityPaper.Geometry.SmoothLevel.normal_comp_isometry,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.euclidean_normal,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.collarRadius_pos,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.collarCoefficient_pos,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.scaled_collarRadius_le,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.boundary_nonempty,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.euclidean_normal_fderiv,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.euclidean_normal_shape_bound,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.euclidean_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.curvatureBound,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.collar,
      ``ExtendibilityPaper.Geometry.SmoothedRoundedLens.isTame] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
