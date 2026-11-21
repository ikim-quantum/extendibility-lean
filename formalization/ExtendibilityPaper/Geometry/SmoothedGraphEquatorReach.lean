import ExtendibilityPaper.Geometry.GraphEquatorDerivative
import ExtendibilityPaper.Geometry.SmoothGraphLensData

/-! # Reach of the literal smoothed graph equator

The midpoint and base use the same actual dimensional mollifier as the graph
lens. No rounded-body or normal-field certificate is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal ContDiff
namespace ExtendibilityPaper.Geometry

private theorem lipschitz_average {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : X → V} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) :
    LipschitzWith K (fun x => (1/2:ℝ) • (f x+g x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,← smul_sub,norm_smul]
  have he : f x+g x-(f y+g y) = (f x-f y)+(g x-g y) := by abel
  rw [he]
  have ha := hf.dist_le_mul x y
  have hb := hg.dist_le_mul x y
  rw [dist_eq_norm] at ha hb
  have ht := norm_add_le (f x-f y) (g x-g y)
  norm_num
  linarith

def smoothedEquatorHeight (d : ℕ) (ρ : ℝ) (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
    (x : Ambient d) : ℝ :=
  (1/2:ℝ) • (smoothedSheetHeight d ρ f hf x+smoothedSheetHeight d ρ g hg x)

def smoothedEquator (d : ℕ) (ρ : ℝ) (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1)) :=
  graphEquatorMap (smoothedSheetBase d ρ f) (smoothedEquatorHeight d ρ f g hf hg) ''
    sphere (0:Ambient d) 1

theorem smoothedEquatorHeight_spec (d : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1)) :
    ContDiff ℝ ∞ (smoothedEquatorHeight d ρ f g hf hg) ∧
      LipschitzWith 1 (smoothedEquatorHeight d ρ f g hf hg) ∧
      LipschitzWith (mollifierSecondDerivativeConstant d / ⟨ρ,hρ.le⟩)
        (fderiv ℝ (smoothedEquatorHeight d ρ f g hf hg)) := by
  have hf' := smoothedSheetHeight_spec d hρ f hf
  have hg' := smoothedSheetHeight_spec d hρ g hg
  refine ⟨(hf'.1.add hg'.1).const_smul (1/2:ℝ),lipschitz_average hf'.2.1 hg'.2.1,?_⟩
  have he : fderiv ℝ (smoothedEquatorHeight d ρ f g hf hg) =
      fun x => (1/2:ℝ) • (fderiv ℝ (smoothedSheetHeight d ρ f hf) x+
        fderiv ℝ (smoothedSheetHeight d ρ g hg) x) := by
    funext x
    exact (((hf'.1.differentiable (by simp) x).hasFDerivAt.add
      (hg'.1.differentiable (by simp) x).hasFDerivAt).const_smul (1/2:ℝ)).fderiv

  rw [he]
  exact lipschitz_average hf'.2.2.2.1 hg'.2.2.2.1

/-- The equator has genuine reach proportional to the smoothing scale,
with a coefficient depending only on dimension. -/
theorem smoothedEquator_unique_nearest (d : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ≤1)
    (f g : Ambient d → Ambient d × ℝ)
    (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
    (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1)) :
    ∀ z ∈ thickening (ρ/(36*(mollifierSecondDerivativeConstant d:ℝ)+32))
      (smoothedEquator d ρ f g hf hg),
      ∃! y, y ∈ smoothedEquator d ρ f g hf hg ∧
        dist z y = infDist z (smoothedEquator d ρ f g hf hg) := by
  have hbase := diskSheetBase_lipschitz_deviation hf
  have hheight := smoothedEquatorHeight_spec d hρ f g hf hg
  have hreach := graphEquator_unique_nearest
    ((smoothNearIdentityAtScale_contDiff d hρ hbase).differentiable (by simp))
    (hheight.1.differentiable (by simp))
    (smoothNearIdentityAtScale_lipschitz_deviation d hρ hbase) hheight.2.1
    (smoothNearIdentityAtScale_fderiv_lipschitz d hρ hbase) hheight.2.2
  intro z hz
  apply hreach z
  apply thickening_mono (E:=smoothedEquator d ρ f g hf hg) _ hz
  change ρ/(36*(mollifierSecondDerivativeConstant d:ℝ)+32) ≤
    1/(8*(3*((mollifierSecondDerivativeConstant d:ℝ)/(2*ρ)+
      (mollifierSecondDerivativeConstant d:ℝ)/ρ)+4))
  have hC := (mollifierSecondDerivativeConstant d).coe_nonneg
  have hden : 0 < 36*(mollifierSecondDerivativeConstant d:ℝ)+32 := by positivity
  apply (div_le_div_iff₀ hden (by positivity)).mpr
  have he : ρ*(8*(3*((mollifierSecondDerivativeConstant d:ℝ)/(2*ρ)+
      (mollifierSecondDerivativeConstant d:ℝ)/ρ)+4)) =
      36*(mollifierSecondDerivativeConstant d:ℝ)+32*ρ := by
    field_simp
    ring
  rw [he]
  nlinarith
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.smoothedEquatorHeight_spec,
      ``ExtendibilityPaper.Geometry.smoothedEquator_unique_nearest] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
