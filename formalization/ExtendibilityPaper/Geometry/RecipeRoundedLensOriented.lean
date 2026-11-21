import ExtendibilityPaper.Geometry.RecipeRoundedLensData

/-! Choose the normal orientation without interchanging physical sheets. -/
noncomputable section
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def verticalCoordinateFlip : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ)

@[simp] theorem verticalCoordinateFlip_apply (x : E × ℝ) :
    verticalCoordinateFlip x=(x.1,-x.2) := rfl

@[simp] theorem verticalCoordinateFlip_symm_apply (x : E × ℝ) :
    verticalCoordinateFlip.symm x=(x.1,-x.2) := rfl

theorem verticalCoordinateFlip_nearflat {f : E → E × ℝ}
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:E) 1)) :
    LipschitzOnWith (1/2) (fun x => verticalCoordinateFlip (f x)-(x,0)) (closedBall (0:E) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [verticalCoordinateFlip_apply,Prod.mk_sub_mk,sub_zero,Prod.dist_eq,dist_neg_neg,Prod.fst_sub,Prod.snd_sub]
    using hf.dist_le_mul x hx y hy

theorem diskSheetBase_flip (f : E → E × ℝ) :
    diskSheetBase (fun x => verticalCoordinateFlip (f x))=diskSheetBase f := by
  funext x
  rfl

variable [CompleteSpace E]

theorem diskSheetBaseHomeomorph_flip {f : E → E × ℝ}
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:E) 1)) :
    diskSheetBaseHomeomorph (fun x => verticalCoordinateFlip (f x)) (verticalCoordinateFlip_nearflat hf)=
      diskSheetBaseHomeomorph f hf := by
  ext x
  exact congrFun (diskSheetBase_flip f) x

theorem diskSheetGraphHeight_flip {f : E → E × ℝ}
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:E) 1)) (z : E) :
    diskSheetGraphHeight (fun x => verticalCoordinateFlip (f x)) (verticalCoordinateFlip_nearflat hf) z=
      -diskSheetGraphHeight f hf z := by
  unfold diskSheetGraphHeight
  rw [diskSheetBaseHomeomorph_flip hf]
  simp [diskSheetVertical,diskSheetExtension,unitDiskExtension]

namespace MicroRecipe.StandardNearIdentityRecipe
variable {n : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) a R)

theorem coordinateSheet_flip (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (height : Ambient n → ℝ) :
    p.coordinateSheet (verticalCoordinateFlip.trans e) height =
      fun x => verticalCoordinateFlip (p.coordinateSheet e height x) := rfl

/-- All normalized smoothing hypotheses from the raw recipe, preserving the
original marked lower and upper sheets. A reversed geometric orientation is
corrected by the normal frame, not by relabeling either physical region. -/
theorem exists_orderedRoundedLensData :
    ∃ e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1),
      (∀ x, e (x,0)=p.horizontal x) ∧
      ∃ hf : LipschitzOnWith (1/2) (fun x => p.coordinateSheet e p.lens.lower x-(x,0))
          (closedBall (0:Ambient n) 1),
      ∃ hg : LipschitzOnWith (1/2) (fun x => p.coordinateSheet e p.lens.upper x-(x,0))
          (closedBall (0:Ambient n) 1),
      EqOn (p.coordinateSheet e p.lens.lower) (p.coordinateSheet e p.lens.upper)
        (sphere (0:Ambient n) 1) ∧
      (∀ z∈diskSheetBaseHomeomorph _ hf '' ball (0:Ambient n) 1,
        diskSheetGraphHeight _ hf z < diskSheetGraphHeight _ hg z) := by
  obtain ⟨e,he,hf,hg,hfg,horder⟩ := p.exists_roundedLensData
  rcases horder with horder | horder
  · exact ⟨e,he,hf,hg,hfg,horder⟩
  · let e' := verticalCoordinateFlip.trans e
    have he' (x : Ambient n) : e' (x,0)=p.horizontal x := by
      change e (x,-(0:ℝ))=p.horizontal x
      simpa using he x
    have hf' := verticalCoordinateFlip_nearflat hf
    have hg' := verticalCoordinateFlip_nearflat hg
    refine ⟨e',he',hf',hg',p.coordinateSheets_rim e',?_⟩
    intro z hz
    change z∈diskSheetBaseHomeomorph _ (verticalCoordinateFlip_nearflat hf) '' ball (0:Ambient n) 1 at hz
    rw [diskSheetBaseHomeomorph_flip hf] at hz
    have hz' : z∈diskSheetBaseHomeomorph _ hg '' ball (0:Ambient n) 1 := by
      rwa [← diskSheetBaseHomeomorph_image_ball_eq hf hg hfg]
    have hh := horder z hz'
    change diskSheetGraphHeight _ (verticalCoordinateFlip_nearflat hf) z <
      diskSheetGraphHeight _ (verticalCoordinateFlip_nearflat hg) z
    rw [diskSheetGraphHeight_flip hf,diskSheetGraphHeight_flip hg]
    exact neg_lt_neg hh

end MicroRecipe.StandardNearIdentityRecipe
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.diskSheetGraphHeight_flip,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_orderedRoundedLensData] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
