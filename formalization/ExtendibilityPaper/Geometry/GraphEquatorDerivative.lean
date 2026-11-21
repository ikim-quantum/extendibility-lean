import ExtendibilityPaper.Geometry.GraphEquatorReach
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Actual derivatives of graph equators -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped InnerProductSpace NNReal
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def graphEquatorMap (g : E → E) (h : E → ℝ) (x : E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (g x,h (g x))

omit [InnerProductSpace ℝ E] in
private theorem graph_pair_norm (a : E) (b : ℝ) :
    ‖WithLp.toLp 2 (a,b)‖ ≤ ‖a‖+‖b‖ := by
  have hh := norm_add_le (WithLp.toLp 2 (a,(0:ℝ))) (WithLp.toLp 2 ((0:E),b))
  simpa only [← WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add,
    WithLp.norm_toLp_fst,WithLp.norm_toLp_snd] using hh

def graphEquatorDerivative (g : E → E) (h : E → ℝ) (x : E) :
    E →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    ((fderiv ℝ g x).prod ((fderiv ℝ h (g x)).comp (fderiv ℝ g x)))

private theorem graphEquatorDerivative_apply (g : E → E) (h : E → ℝ) (x v : E) :
    graphEquatorDerivative g h x v =
      WithLp.toLp 2 ((fderiv ℝ g x) v,(fderiv ℝ h (g x)) ((fderiv ℝ g x) v)) := rfl

theorem graphEquatorMap_hasFDerivAt {g : E → E} {h : E → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (x : E) :
    HasFDerivAt (graphEquatorMap g h) (graphEquatorDerivative g h x) x := by
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt.comp x
    ((hg x).hasFDerivAt.prodMk ((hh (g x)).hasFDerivAt.comp x (hg x).hasFDerivAt))

theorem graphEquatorMap_differentiable {g : E → E} {h : E → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) :
    Differentiable ℝ (graphEquatorMap g h) := fun x =>
  (graphEquatorMap_hasFDerivAt hg hh x).differentiableAt

omit [InnerProductSpace ℝ E] in
private theorem nearIdentity_lipschitz {g : E → E}
    (hsmall : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) :
    LipschitzWith (3/2:ℝ≥0) g := by
  convert hsmall.add (LipschitzWith.id : LipschitzWith 1 (id : E → E)) using 1 <;>
    norm_num [funext_iff]

/-- The graph derivative has a dimension-independent norm bound. -/
theorem graphEquatorMap_derivative_bound {g : E → E} {h : E → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hsmall : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x))
    (hhLip : LipschitzWith 1 h) (x : E) :
    ‖fderiv ℝ (graphEquatorMap g h) x‖ ≤ 3 := by
  rw [(graphEquatorMap_hasFDerivAt hg hh x).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [graphEquatorDerivative_apply]
  have hgD := norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (nearIdentity_lipschitz hsmall)
  have hhD := norm_fderiv_le_of_lipschitz ℝ (x₀:=g x) hhLip
  norm_num at hgD hhD
  have ha := (fderiv ℝ g x).le_opNorm v
  have hb := (fderiv ℝ h (g x)).le_opNorm ((fderiv ℝ g x) v)
  have ha' : ‖(fderiv ℝ g x) v‖ ≤ (3/2:ℝ)*‖v‖ :=
    ha.trans (mul_le_mul_of_nonneg_right hgD (norm_nonneg _))
  have hb' : ‖(fderiv ℝ h (g x)) ((fderiv ℝ g x) v)‖ ≤ ‖(fderiv ℝ g x) v‖ := by
    exact hb.trans (by simpa using mul_le_mul_of_nonneg_right hhD (norm_nonneg _))
  exact (graph_pair_norm _ _).trans (by linarith)

omit [InnerProductSpace ℝ E] in
/-- Projection to the first coordinate retains the true lower Lipschitz bound. -/
theorem graphEquatorMap_lower {g : E → E} {h : E → ℝ}
    (hsmall : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x)) (p q : E) :
    dist p q ≤ 2*dist (graphEquatorMap g h p) (graphEquatorMap g h q) := by
  have hg := perturbation_lower_bound g hsmall p q
  norm_num at hg
  have hp := WithLp.norm_fst_le E (graphEquatorMap g h p-graphEquatorMap g h q)
  change ‖g p-g q‖ ≤ ‖graphEquatorMap g h p-graphEquatorMap g h q‖ at hp
  simp only [dist_eq_norm] at hg ⊢
  linarith

/-- Differentiating the actual graph gives a uniform Lipschitz derivative,
with the contributions from both the base map and scalar graph explicit. -/
theorem graphEquatorMap_derivative_lipschitz {g : E → E} {h : E → ℝ} {M N : ℝ≥0}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hsmall : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x))
    (hhLip : LipschitzWith 1 h)
    (hgD : LipschitzWith M (fderiv ℝ g)) (hhD : LipschitzWith N (fderiv ℝ h)) :
    LipschitzWith (3*(M+N)) (fderiv ℝ (graphEquatorMap g h)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,(graphEquatorMap_hasFDerivAt hg hh x).fderiv,
    (graphEquatorMap_hasFDerivAt hg hh y).fderiv]
  let Dx := fderiv ℝ g x
  let Dy := fderiv ℝ g y
  let Hx := fderiv ℝ h (g x)
  let Hy := fderiv ℝ h (g y)
  have hDx : ‖Dx-Dy‖ ≤ (M:ℝ)*dist x y := by simpa only [dist_eq_norm] using hgD.dist_le_mul x y
  have hDy : ‖Dy‖ ≤ (3/2:ℝ) := by
    simpa only [NNReal.coe_div,NNReal.coe_ofNat] using
      norm_fderiv_le_of_lipschitz ℝ (x₀:=y) (nearIdentity_lipschitz hsmall)
  have hHx : ‖Hx‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=g x) hhLip
  have hH : ‖Hx-Hy‖ ≤ (N:ℝ)*((3/2:ℝ)*dist x y) := by
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_ofNat] using (hhD.dist_le_mul (g x) (g y)).trans
      (mul_le_mul_of_nonneg_left ((nearIdentity_lipschitz hsmall).dist_le_mul x y) N.coe_nonneg)
  have he : Hx.comp Dx-Hy.comp Dy = Hx.comp (Dx-Dy)+(Hx-Hy).comp Dy := by
    ext v
    simp only [sub_apply,add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    ring
  have hcomp : ‖Hx.comp Dx-Hy.comp Dy‖ ≤ ((M:ℝ)+(9/4:ℝ)*(N:ℝ))*dist x y := by
    rw [he]
    have h1 : ‖Hx.comp (Dx-Dy)‖ ≤ (M:ℝ)*dist x y := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa using mul_le_mul hHx hDx (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
    have h2 : ‖(Hx-Hy).comp Dy‖ ≤ ((N:ℝ)*((3/2:ℝ)*dist x y))*(3/2) := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hH hDy (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖graphEquatorDerivative g h x v-graphEquatorDerivative g h y v‖ ≤ _
  rw [graphEquatorDerivative_apply,graphEquatorDerivative_apply,← WithLp.toLp_sub]
  have hp := graph_pair_norm ((Dx-Dy) v) ((Hx.comp Dx-Hy.comp Dy) v)
  have h1 := (Dx-Dy).le_opNorm v
  have h2 := (Hx.comp Dx-Hy.comp Dy).le_opNorm v
  have h1' := mul_le_mul_of_nonneg_right hDx (norm_nonneg v)
  have h2' := mul_le_mul_of_nonneg_right hcomp (norm_nonneg v)
  change ‖WithLp.toLp 2 ((Dx-Dy) v,(Hx.comp Dx-Hy.comp Dy) v)‖ ≤ _
  norm_num only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat]
  have hpM := mul_nonneg M.coe_nonneg (mul_nonneg (dist_nonneg (x:=x) (y:=y)) (norm_nonneg v))
  have hpN := mul_nonneg N.coe_nonneg (mul_nonneg (dist_nonneg (x:=x) (y:=y)) (norm_nonneg v))
  exact hp.trans (by nlinarith)


/-- Every genuine unit normal to the graph tangent has quadratic chord pairing. -/
theorem graphEquator_normal_chord {g : E → E} {h : E → ℝ} {M N : ℝ≥0}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hsmall : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x))
    (hhLip : LipschitzWith 1 h)
    (hgD : LipschitzWith M (fderiv ℝ g)) (hhD : LipschitzWith N (fderiv ℝ h))
    {p q : E} {n : WithLp 2 (E × ℝ)}
    (hp : ‖p‖=1) (hq : ‖q‖=1) (hn : ‖n‖=1)
    (hnormal : ∀ v : E, ⟪p,v⟫_ℝ=0 →
      ⟪n,(fderiv ℝ (graphEquatorMap g h) p) v⟫_ℝ=0) :
    |⟪n,graphEquatorMap g h q-graphEquatorMap g h p⟫_ℝ| ≤
      4*(3*((M:ℝ)+(N:ℝ))+4)*dist (graphEquatorMap g h p) (graphEquatorMap g h q)^2 := by
  simpa only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,add_assoc,
    show (3:ℝ)+1=4 by norm_num] using
    parametric_sphere_normal_chord (M:=3*(M+N)) (L:=3)
      (graphEquatorMap_differentiable hg hh)
      (graphEquatorMap_derivative_bound hg hh hsmall hhLip)
      (graphEquatorMap_lower hsmall)
      (graphEquatorMap_derivative_lipschitz hg hh hsmall hhLip hgD hhD) hp hq hn hnormal

/-- Genuine nearest-point uniqueness for the codimension-two graph equator.
Both normality and the reach estimate follow from the actual graph map. -/
theorem graphEquator_unique_nearest [FiniteDimensional ℝ E]
    {g : E → E} {h : E → ℝ} {M N : ℝ≥0}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hsmall : LipschitzWith (1/2:ℝ≥0) (fun x => g x-x))
    (hhLip : LipschitzWith 1 h)
    (hgD : LipschitzWith M (fderiv ℝ g)) (hhD : LipschitzWith N (fderiv ℝ h)) :
    ∀ z ∈ thickening (1/(8*(3*((M:ℝ)+(N:ℝ))+4)))
      (graphEquatorMap g h '' sphere (0:E) 1),
      ∃! y, y ∈ graphEquatorMap g h '' sphere (0:E) 1 ∧
        dist z y = infDist z (graphEquatorMap g h '' sphere (0:E) 1) := by
  simpa [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,add_assoc,show (3:ℝ)+1=4 by norm_num] using
    parametric_sphere_unique_nearest (M:=3*(M+N)) (L:=3)
      (graphEquatorMap_differentiable hg hh)
      (graphEquatorMap_derivative_bound hg hh hsmall hhLip)
      (graphEquatorMap_lower hsmall)
      (graphEquatorMap_derivative_lipschitz hg hh hsmall hhLip hgD hhD)

end ExtendibilityPaper.Geometry


open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.graphEquatorMap_hasFDerivAt,
      ``ExtendibilityPaper.Geometry.graphEquatorMap_derivative_bound,
      ``ExtendibilityPaper.Geometry.graphEquatorMap_derivative_lipschitz,
      ``ExtendibilityPaper.Geometry.graphEquator_normal_chord,
      ``ExtendibilityPaper.Geometry.graphEquator_unique_nearest] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
