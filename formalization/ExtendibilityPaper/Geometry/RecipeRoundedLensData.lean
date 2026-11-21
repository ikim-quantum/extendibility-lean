import ExtendibilityPaper.Geometry.CodimensionOneNormalFrame
import ExtendibilityPaper.Geometry.NearIdentityGraphOrder
import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity

/-! Normalized rounded-lens input derived from an actual standard raw recipe.
The orientation alternative is explicit: changing the upper/lower labels must
be undone when comparing marked configurations. No graph-order premise is added. -/
noncomputable section
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry
open MicroRecipe

/-- Actual orthogonal coordinates extending the recipe's horizontal isometry. -/
theorem exists_recipe_coordinate_frame {n : ℕ}
    (v : Ambient n →ₗᵢ[ℝ] Ambient (n+1)) :
    ∃ e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1),
      (∀ x, e (x,0)=v x) ∧ ∀ x y, dist (e.symm x) (e.symm y) ≤ dist x y := by
  obtain ⟨q,hq,horth⟩ := exists_unit_normal_of_linearIsometry v
  let L := linearIsometryNormalEquiv v hq horth
  let e := (L.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (normalFrame q hq)
  refine ⟨e,?_,?_⟩
  · intro x
    exact normalFrame_linearIsometryNormalEquiv v hq horth x
  · intro x y
    have hh := normalFrame_symm_dist_le q hq x y
    change dist (L.symm ((normalFrame q hq).symm x).1, ((normalFrame q hq).symm x).2)
      (L.symm ((normalFrame q hq).symm y).1, ((normalFrame q hq).symm y).2) ≤ _
    simpa only [Prod.dist_eq, L.symm.isometry.dist_eq] using hh

namespace MicroRecipe.StandardNearIdentityRecipe
variable {n : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) a R)

/-- Both literal physical sheets in an actual normalized coordinate frame. -/
def coordinateSheet (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (height : Ambient n → ℝ) (x : Ambient n) : Ambient n × ℝ :=
  e.symm (p.scale⁻¹ • p.chart (x,height x))

/-- The normalized pair retains its literal physical sheet, including scale. -/
theorem coordinateSheet_physical
    (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (height : Ambient n → ℝ) (x : Ambient n) :
    p.scale • e (p.coordinateSheet e height x) = p.chart (x,height x) := by
  rw [coordinateSheet,e.apply_symm_apply,smul_smul,
    mul_inv_cancel₀ p.scale_pos.ne',one_smul]

theorem coordinateSheet_nearflat
    (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1))
    (he : ∀ x, e (x,0)=p.horizontal x)
    (hcontract : ∀ x y, dist (e.symm x) (e.symm y) ≤ dist x y)
    (height : Ambient n → ℝ)
    (hh : LipschitzOnWith (1/2)
      (normalizedSheetDeviation p.scale (fun x => p.chart (x,height x)) p.horizontal)
      (closedBall (0:Ambient n) 1)) :
    LipschitzOnWith (1/2) (fun x => p.coordinateSheet e height x-(x,0))
      (closedBall (0:Ambient n) 1) := by
  have heq (x : Ambient n) : p.coordinateSheet e height x-(x,0) =
      e.symm (normalizedSheetDeviation p.scale (fun x => p.chart (x,height x)) p.horizontal x) := by
    simp only [coordinateSheet, normalizedSheetDeviation, map_sub]
    rw [← he x, e.symm_apply_apply]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [heq,heq]
  exact (hcontract _ _).trans (hh.dist_le_mul x hx y hy)

theorem coordinateSheets_rim (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1)) :
    EqOn (p.coordinateSheet e p.lens.lower) (p.coordinateSheet e p.lens.upper)
      (sphere (0:Ambient n) 1) := by
  intro x hx
  have hh := p.lens.boundary_eq x (mem_sphere_zero_iff_norm.mp hx)
  simp only [coordinateSheet,hh]

theorem coordinateSheets_sphere_injective
    (e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1)) :
    Function.Injective (gluedDiskSphereMap
      (p.coordinateSheet e p.lens.lower) (p.coordinateSheet e p.lens.upper)) := by
  have hinj := injective_graphSphereMap p.lens.interior_lt
  intro x y hxy
  apply hinj
  apply p.chart.injective
  have heq (z : UnitSphere (Ambient n)) :
      gluedDiskSphereMap (p.coordinateSheet e p.lens.lower) (p.coordinateSheet e p.lens.upper) z =
      e.symm (p.scale⁻¹ • p.chart (graphSphereMap p.lens.lower p.lens.upper z)) := by
    unfold gluedDiskSphereMap graphSphereMap coordinateSheet
    split <;> rfl
  rw [heq,heq] at hxy
  have hh := e.symm.injective hxy
  exact (smul_right_injective _ (inv_ne_zero p.scale_pos.ne')) hh

/-- No additional ordering assumption: the raw recipe itself provides all
analytic inputs, with its two possible marked orientations explicitly retained. -/
theorem exists_roundedLensData :
    ∃ e : (Ambient n × ℝ) ≃L[ℝ] Ambient (n+1),
      (∀ x, e (x,0)=p.horizontal x) ∧
      ∃ hf : LipschitzOnWith (1/2) (fun x => p.coordinateSheet e p.lens.lower x-(x,0))
          (closedBall (0:Ambient n) 1),
      ∃ hg : LipschitzOnWith (1/2) (fun x => p.coordinateSheet e p.lens.upper x-(x,0))
          (closedBall (0:Ambient n) 1),
      EqOn (p.coordinateSheet e p.lens.lower) (p.coordinateSheet e p.lens.upper)
        (sphere (0:Ambient n) 1) ∧
      ((∀ z∈diskSheetBaseHomeomorph _ hf '' ball (0:Ambient n) 1,
        diskSheetGraphHeight _ hf z < diskSheetGraphHeight _ hg z) ∨
       (∀ z∈diskSheetBaseHomeomorph _ hg '' ball (0:Ambient n) 1,
        diskSheetGraphHeight _ hg z < diskSheetGraphHeight _ hf z)) := by
  obtain ⟨e,he,hcontract⟩ := exists_recipe_coordinate_frame p.horizontal
  let hf := p.coordinateSheet_nearflat e he hcontract p.lens.lower p.lower_nearflat
  let hg := p.coordinateSheet_nearflat e he hcontract p.lens.upper p.upper_nearflat
  have hfg := p.coordinateSheets_rim e
  refine ⟨e,he,hf,hg,hfg,?_⟩
  rcases diskSheetGraphHeight_order_of_sphere_injective hf hg hfg
    (p.coordinateSheets_sphere_injective e) with h | h
  · exact Or.inl h
  · right
    rwa [← diskSheetBaseHomeomorph_image_ball_eq hf hg hfg]

end MicroRecipe.StandardNearIdentityRecipe
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.exists_recipe_coordinate_frame,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateSheet_physical,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.coordinateSheets_sphere_injective,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_roundedLensData] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
