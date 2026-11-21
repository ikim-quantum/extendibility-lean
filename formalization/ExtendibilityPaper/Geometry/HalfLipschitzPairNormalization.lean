import ExtendibilityPaper.Geometry.HalfLipschitzPair
import ExtendibilityPaper.Geometry.RecipeRoundedLensIsometric

/-! # Ordered normal coordinates for arbitrary half-Lipschitz hemisphere pairs

The sphere embedding determines the relative graph order. Reflecting the
vertical coordinate when necessary preserves both marked physical sheets.
No global chart, affine fibers, or supplied graph-order premise is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

/-- Literal normalized coordinates of an arbitrary physical hemisphere map. -/
def coordinateSheet (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (h : Ambient n→Ambient (n+1)) (x : Ambient n) : Ambient n × ℝ :=
  e.symm (p.scale⁻¹ • h x)

theorem coordinateSheet_physical (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (h : Ambient n→Ambient (n+1)) (x : Ambient n) :
    p.scale • e (p.coordinateSheet e h x)=h x := by
  rw [coordinateSheet,e.apply_symm_apply,smul_smul,
    mul_inv_cancel₀ p.scale_pos.ne',one_smul]

theorem coordinateSheet_nearflat (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (he : ∀x,e (x,0)=p.horizontal x)
    (hcontract : ∀x y,dist (e.symm x) (e.symm y)≤dist x y)
    (h : Ambient n→Ambient (n+1))
    (hh : LipschitzOnWith (1/2) (normalizedSheetDeviation p.scale h p.horizontal)
      (closedBall (0:Ambient n) 1)) :
    LipschitzOnWith (1/2) (fun x=>p.coordinateSheet e h x-(x,0))
      (closedBall (0:Ambient n) 1) := by
  have heq (x : Ambient n) : p.coordinateSheet e h x-(x,0)=
      e.symm (normalizedSheetDeviation p.scale h p.horizontal x) := by
    simp only [coordinateSheet,normalizedSheetDeviation,map_sub]
    rw [←he x,e.symm_apply_apply]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [heq,heq]
  exact (hcontract _ _).trans (hh.dist_le_mul x hx y hy)

theorem coordinateSheets_rim (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1)) :
    EqOn (p.coordinateSheet e p.lower) (p.coordinateSheet e p.upper)
      (sphere (0:Ambient n) 1) := by
  intro x hx
  simp only [coordinateSheet,p.rim hx]

/-- Normalizing commutes with the literal glued sphere map. -/
theorem coordinateSheets_sphere (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (z : UnitSphere (Ambient n)) :
    gluedDiskSphereMap (p.coordinateSheet e p.lower) (p.coordinateSheet e p.upper) z=
      e.symm (p.scale⁻¹ • gluedDiskSphereMap p.lower p.upper z) := by
  unfold gluedDiskSphereMap coordinateSheet
  split <;> rfl

theorem coordinateSheets_sphere_physical
    (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1)) (z : UnitSphere (Ambient n)) :
    p.scale • e (gluedDiskSphereMap
      (p.coordinateSheet e p.lower) (p.coordinateSheet e p.upper) z)=
      gluedDiskSphereMap p.lower p.upper z := by
  rw [p.coordinateSheets_sphere,e.apply_symm_apply,smul_smul,
    mul_inv_cancel₀ p.scale_pos.ne',one_smul]

theorem coordinateSheets_sphere_injective
    (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1)) :
    Function.Injective (gluedDiskSphereMap
      (p.coordinateSheet e p.lower) (p.coordinateSheet e p.upper)) := by
  intro x y hxy
  apply p.sphere_injective
  rw [p.coordinateSheets_sphere,p.coordinateSheets_sphere] at hxy
  exact (smul_right_injective _ (inv_ne_zero p.scale_pos.ne')) (e.symm.injective hxy)

theorem coordinateSheet_flip (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (h : Ambient n→Ambient (n+1)) :
    p.coordinateSheet (verticalCoordinateFlip.trans e) h=
      fun x=>verticalCoordinateFlip (p.coordinateSheet e h x) := rfl

/-- Both marked hemispheres admit ordered graph coordinates in a genuine
Euclidean frame. The normal orientation is derived from sphere injectivity. -/
theorem exists_orderedIsometricRoundedLensData :
    ∃ J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1),
      (∀x,J (WithLp.toLp 2 (x,0))=p.horizontal x) ∧
      ∃ hf : LipschitzOnWith (1/2)
        (fun x=>p.coordinateSheet (maxFrameOfIsometry J) p.lower x-(x,0))
        (closedBall (0:Ambient n) 1),
      ∃ hg : LipschitzOnWith (1/2)
        (fun x=>p.coordinateSheet (maxFrameOfIsometry J) p.upper x-(x,0))
        (closedBall (0:Ambient n) 1),
      EqOn (p.coordinateSheet (maxFrameOfIsometry J) p.lower)
        (p.coordinateSheet (maxFrameOfIsometry J) p.upper) (sphere (0:Ambient n) 1) ∧
      (∀z∈diskSheetBaseHomeomorph _ hf '' ball (0:Ambient n) 1,
        diskSheetGraphHeight _ hf z < diskSheetGraphHeight _ hg z) := by
  let J := codimensionOneAmbientIsometry p.horizontal
  let e := maxFrameOfIsometry J
  have he (x : Ambient n) : e (x,0)=p.horizontal x :=
    codimensionOneAmbientIsometry_horizontal p.horizontal x
  let hf := p.coordinateSheet_nearflat e he (maxFrameOfIsometry_symm_dist_le J)
    p.lower p.lower_nearflat
  let hg := p.coordinateSheet_nearflat e he (maxFrameOfIsometry_symm_dist_le J)
    p.upper p.upper_nearflat
  have hfg := p.coordinateSheets_rim e
  rcases diskSheetGraphHeight_order_of_sphere_injective hf hg hfg
    (p.coordinateSheets_sphere_injective e) with horder | horder
  · exact ⟨J,he,hf,hg,hfg,horder⟩
  · let J' := (verticalEuclideanFlip n).trans J
    have he' (x : Ambient n) : J' (WithLp.toLp 2 (x,0))=p.horizontal x := by
      change J (WithLp.toLp 2 (x,-(0:ℝ)))=p.horizontal x
      rw [neg_zero]
      exact codimensionOneAmbientIsometry_horizontal p.horizontal x
    have heq : maxFrameOfIsometry J'=verticalCoordinateFlip.trans e :=
      maxFrameOfIsometry_verticalEuclideanFlip J
    have hf' : LipschitzOnWith (1/2)
        (fun x=>p.coordinateSheet (maxFrameOfIsometry J') p.lower x-(x,0))
        (closedBall (0:Ambient n) 1) := by
      rw [heq,p.coordinateSheet_flip]
      exact verticalCoordinateFlip_nearflat hf
    have hg' : LipschitzOnWith (1/2)
        (fun x=>p.coordinateSheet (maxFrameOfIsometry J') p.upper x-(x,0))
        (closedBall (0:Ambient n) 1) := by
      rw [heq,p.coordinateSheet_flip]
      exact verticalCoordinateFlip_nearflat hg
    refine ⟨J',he',hf',hg',p.coordinateSheets_rim _,?_⟩
    intro z hz
    simp only [heq,p.coordinateSheet_flip] at hz ⊢
    rw [diskSheetBaseHomeomorph_flip hf] at hz
    rw [diskSheetGraphHeight_flip hf,diskSheetGraphHeight_flip hg]
    exact neg_lt_neg (horder z hz)

/-- Restore the normalized Euclidean ambient coordinates; the physical
length factor remains p.scale and is applied separately. -/
def coordinateRotation (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) :
    Ambient (n+1) ≃ₗᵢ[ℝ] Ambient (n+1) :=
  (SmoothedRoundedLens.ambientEquiv n).symm.trans J

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheet,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheet_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheet_nearflat,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheets_rim,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheets_sphere,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheets_sphere_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheets_sphere_injective,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateSheet_flip,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.exists_orderedIsometricRoundedLensData,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.coordinateRotation] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
