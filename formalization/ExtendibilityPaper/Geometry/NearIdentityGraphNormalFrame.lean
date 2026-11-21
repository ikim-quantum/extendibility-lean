import ExtendibilityPaper.Geometry.NearIdentityGraphCoordinates
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame
import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity

/-! Physical sheets in normal graph coordinates.
The graph hypothesis is derived from the original normalized deviation
bound, using the actual orthogonal frame. No differentiability or graph
hypothesis is imposed on the physical sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal
namespace ExtendibilityPaper.Geometry
open MicroRecipe

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Rescale the physical sheet and take its genuine orthogonal coordinates. -/
def normalSheetCoordinates (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F) (x : normalHyperplane n) : normalHyperplane n × ℝ :=
  (normalFrame n hn).symm (r⁻¹ • f x)

/-- The horizontal isometry in the manuscript is the literal hyperplane inclusion. -/
theorem normalSheetCoordinates_deviation (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F) (x : normalHyperplane n) :
    normalSheetCoordinates n hn r f x-(x,0) = (normalFrame n hn).symm
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ x) := by
  have hh : (normalFrame n hn).symm (x : F) = (x,0) := by
    simpa only [normalFrame_apply,zero_smul,add_zero] using
      (normalFrame n hn).symm_apply_apply (x,0)
  simp only [normalSheetCoordinates,normalizedSheetDeviation,map_sub]
  rw [show (normalHyperplane n).subtypeₗᵢ x = (x : F) from rfl,hh]

/-- The physical near-identity condition implies the exact max-norm
coordinate condition used by the global graph construction. -/
theorem normalSheetCoordinates_nearflat (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1)) :
    LipschitzOnWith (1/2)
      (fun x => normalSheetCoordinates n hn r f x-(x,0))
      (closedBall (0 : normalHyperplane n) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [normalSheetCoordinates_deviation,normalSheetCoordinates_deviation]
  exact (normalFrame_symm_dist_le n hn _ _).trans (hf.dist_le_mul x hx y hy)

/-- Undo the actual physical dilation and coordinate frame exactly. -/
theorem normalSheetCoordinates_physical (n : F) (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r)
    (f : normalHyperplane n → F) (x : normalHyperplane n) :
    r • normalFrame n hn (normalSheetCoordinates n hn r f x) = f x := by
  rw [normalSheetCoordinates,ContinuousLinearEquiv.apply_symm_apply,smul_smul,
    mul_inv_cancel₀ hr.ne',one_smul]

section Complete
variable [CompleteSpace F]
local instance normalHyperplaneComplete (n : F) : CompleteSpace (normalHyperplane n) :=
  (Submodule.isClosed_orthogonal (ℝ ∙ n)).completeSpace_coe

/-- Actual global base coordinates, constructed from the physical sheet hypothesis. -/
def normalSheetBaseHomeomorph (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1)) : normalHyperplane n ≃ₜ normalHyperplane n :=
  diskSheetBaseHomeomorph (normalSheetCoordinates n hn r f)
    (normalSheetCoordinates_nearflat n hn r f hf)

/-- Actual graph height as a function of the normalized physical base. -/
def normalSheetGraphHeight (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1)) : normalHyperplane n → ℝ :=
  diskSheetGraphHeight (normalSheetCoordinates n hn r f)
    (normalSheetCoordinates_nearflat n hn r f hf)

theorem normalSheetBaseHomeomorph_lipschitz_deviation (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1)) :
    LipschitzWith (1/2) (fun x => normalSheetBaseHomeomorph n hn r f hf x-x) :=
  diskSheetBase_lipschitz_deviation (normalSheetCoordinates_nearflat n hn r f hf)

theorem normalSheetBaseHomeomorph_inverse_lipschitz (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1)) :
    LipschitzWith 2 (normalSheetBaseHomeomorph n hn r f hf).symm :=
  diskSheetBaseHomeomorph_inverse_lipschitz _ (normalSheetCoordinates_nearflat n hn r f hf)

theorem normalSheetGraphHeight_lipschitz (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1)) :
    LipschitzWith 1 (normalSheetGraphHeight n hn r f hf) :=
  diskSheetGraphHeight_lipschitz _ (normalSheetCoordinates_nearflat n hn r f hf)

/-- Each physical hemisphere point is given by the constructed base and graph height. -/
theorem normalSheet_eq_graph (n : F) (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1))
    {x : normalHyperplane n} (hx : x ∈ closedBall (0 : normalHyperplane n) 1) :
    f x = r • normalFrame n hn
      (normalSheetBaseHomeomorph n hn r f hf x,
        normalSheetGraphHeight n hn r f hf (normalSheetBaseHomeomorph n hn r f hf x)) := by
  rw [← normalSheetCoordinates_physical n hn hr f x,
    ← diskSheetExtension_agrees (normalSheetCoordinates n hn r f) hx,
    diskSheetExtension_eq_graph _ (normalSheetCoordinates_nearflat n hn r f hf) x]
  rfl

/-- Literal physical image equality, including the whole closed parameter disk. -/
theorem normalSheet_image_eq_graph (n : F) (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 < r)
    (f : normalHyperplane n → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1)) :
    f '' closedBall (0 : normalHyperplane n) 1 =
      (fun p : normalHyperplane n × ℝ => r • normalFrame n hn p) ''
        {p | p.1 ∈ normalSheetBaseHomeomorph n hn r f hf '' closedBall (0 : normalHyperplane n) 1 ∧
          p.2 = normalSheetGraphHeight n hn r f hf p.1} := by
  have hcoords := diskSheet_image_eq_graph (normalSheetCoordinates n hn r f)
    (normalSheetCoordinates_nearflat n hn r f hf)
  change _ = (fun p : normalHyperplane n × ℝ => r • normalFrame n hn p) ''
    {p | p.1 ∈ diskSheetBaseHomeomorph _ _ '' closedBall (0 : normalHyperplane n) 1 ∧
      p.2 = diskSheetGraphHeight _ _ p.1}
  rw [← hcoords,image_image]
  congr 1
  funext x
  exact (normalSheetCoordinates_physical n hn hr f x).symm


section Reparametrize
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace F] in
/-- Transport the original physical deviation hypothesis along an actual
isometric choice of horizontal coordinates, preserving its exact constant. -/
theorem normalSheet_nearflat_reparametrize (n : F) (r : ℝ)
    (L : E ≃ₗᵢ[ℝ] normalHyperplane n) (f : E → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f ((normalHyperplane n).subtypeₗᵢ.comp L.toLinearIsometry))
      (closedBall (0 : E) 1)) :
    LipschitzOnWith (1/2)
      (normalizedSheetDeviation r (f ∘ L.symm) (normalHyperplane n).subtypeₗᵢ)
      (closedBall (0 : normalHyperplane n) 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : L.symm x ∈ closedBall (0 : E) 1 := by simpa using hx
  have hy' : L.symm y ∈ closedBall (0 : E) 1 := by simpa using hy
  simpa [normalizedSheetDeviation,Function.comp_def] using
    hf.dist_le_mul (L.symm x) hx' (L.symm y) hy'

omit [CompleteSpace F] in
/-- The coordinate graph theorem therefore applies directly to any physical
sheet given in isometric coordinates on the normal hyperplane. -/
theorem normalSheetCoordinates_nearflat_reparametrize (n : F) (hn : ‖n‖ = 1) (r : ℝ)
    (L : E ≃ₗᵢ[ℝ] normalHyperplane n) (f : E → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f ((normalHyperplane n).subtypeₗᵢ.comp L.toLinearIsometry))
      (closedBall (0 : E) 1)) :
    LipschitzOnWith (1/2)
      (fun x => normalSheetCoordinates n hn r (f ∘ L.symm) x-(x,0))
      (closedBall (0 : normalHyperplane n) 1) :=
  normalSheetCoordinates_nearflat n hn r _ (normalSheet_nearflat_reparametrize n r L f hf)

/-- Reparametrization does not replace the physical hemisphere: its entire
closed-disk image is the graph constructed from the raw sheet itself. -/
theorem normalSheet_image_eq_graph_reparametrize (n : F) (hn : ‖n‖ = 1) {r : ℝ}
    (hr : 0 < r) (L : E ≃ₗᵢ[ℝ] normalHyperplane n) (f : E → F)
    (hf : LipschitzOnWith (1/2)
      (normalizedSheetDeviation r f ((normalHyperplane n).subtypeₗᵢ.comp L.toLinearIsometry))
      (closedBall (0 : E) 1)) :
    f '' closedBall (0 : E) 1 =
      (fun p : normalHyperplane n × ℝ => r • normalFrame n hn p) ''
        {p | p.1 ∈ normalSheetBaseHomeomorph n hn r (f ∘ L.symm)
            (normalSheet_nearflat_reparametrize n r L f hf) '' closedBall (0 : normalHyperplane n) 1 ∧
          p.2 = normalSheetGraphHeight n hn r (f ∘ L.symm)
            (normalSheet_nearflat_reparametrize n r L f hf) p.1} := by
  have hgraph := normalSheet_image_eq_graph n hn hr (f ∘ L.symm)
    (normalSheet_nearflat_reparametrize n r L f hf)
  have hball : L.symm '' closedBall (0 : normalHyperplane n) 1 = closedBall (0 : E) 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨L x,by simpa using hx,L.symm_apply_apply x⟩
  rw [image_comp,hball] at hgraph
  exact hgraph

end Reparametrize
end Complete
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.normalSheetCoordinates_deviation,
      ``ExtendibilityPaper.Geometry.normalSheetCoordinates_nearflat,
      ``ExtendibilityPaper.Geometry.normalSheetCoordinates_physical,
      ``ExtendibilityPaper.Geometry.normalSheetBaseHomeomorph,
      ``ExtendibilityPaper.Geometry.normalSheetGraphHeight,
      ``ExtendibilityPaper.Geometry.normalSheetBaseHomeomorph_lipschitz_deviation,
      ``ExtendibilityPaper.Geometry.normalSheetBaseHomeomorph_inverse_lipschitz,
      ``ExtendibilityPaper.Geometry.normalSheetGraphHeight_lipschitz,
      ``ExtendibilityPaper.Geometry.normalSheet_eq_graph,
      ``ExtendibilityPaper.Geometry.normalSheet_image_eq_graph,
      ``ExtendibilityPaper.Geometry.normalSheetCoordinates_nearflat_reparametrize,
      ``ExtendibilityPaper.Geometry.normalSheet_image_eq_graph_reparametrize] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
