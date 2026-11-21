import ExtendibilityPaper.Geometry.RoundedGraphLensData
import ExtendibilityPaper.Geometry.QuantitativeDerivativeComposition

/-! # Actual derivative bounds for the rounded graph lens -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric ContinuousLinearMap
open scoped NNReal ContDiff
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def lensFst : WithLp 2 (E×ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
private def lensSnd : WithLp 2 (E×ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap
private theorem lensFst_apply (x : WithLp 2 (E×ℝ)) : lensFst x=x.fst := rfl
private theorem lensSnd_apply (x : WithLp 2 (E×ℝ)) : lensSnd x=x.snd := rfl
private theorem lensFst_norm : ‖(lensFst : WithLp 2 (E×ℝ) →L[ℝ] E)‖≤1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [lensFst_apply,one_mul] using WithLp.norm_fst_le E x
private theorem lensSnd_norm : ‖(lensSnd : WithLp 2 (E×ℝ) →L[ℝ] ℝ)‖≤1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [lensSnd_apply,one_mul] using WithLp.norm_snd_le E x

/-- The physical cylinder; vertical coordinates are unrestricted. -/
def graphLensCylinder (S : Set E) : Set (WithLp 2 (E×ℝ)) := {p | p.fst∈S}

theorem convex_graphLensCylinder {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ (graphLensCylinder S) := hS.linear_preimage lensFst.toLinearMap

private theorem lifted_hasFDerivAt {k : E → ℝ} (hk : Differentiable ℝ k)
    (a c : ℝ) (x : WithLp 2 (E×ℝ)) :
    HasFDerivAt (fun p : WithLp 2 (E×ℝ) => k p.fst+a*p.snd+c)
      ((fderiv ℝ k x.fst).comp lensFst+a • lensSnd) x := by
  exact (((hk x.fst).hasFDerivAt.comp x lensFst.hasFDerivAt).add
    (lensSnd.hasFDerivAt.const_smul a)).add_const c

private theorem lifted_derivative_norm {k : E → ℝ} (hk : Differentiable ℝ k)
    {L : ℝ≥0} {S : Set E} (hD : ∀ x∈S, ‖fderiv ℝ k x‖≤(L:ℝ))
    (a c : ℝ) {x : WithLp 2 (E×ℝ)} (hx : x∈graphLensCylinder S) :
    ‖fderiv ℝ (fun p : WithLp 2 (E×ℝ) => k p.fst+a*p.snd+c) x‖≤(L:ℝ)+|a| := by
  rw [(lifted_hasFDerivAt hk a c x).fderiv]
  have h1 : ‖(fderiv ℝ k x.fst).comp lensFst‖≤(L:ℝ) :=
    (opNorm_comp_le _ _).trans (by simpa using mul_le_mul (hD x.fst hx) lensFst_norm (norm_nonneg _) L.coe_nonneg)
  have h2 : ‖a • (lensSnd : WithLp 2 (E×ℝ) →L[ℝ] ℝ)‖≤|a| := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left lensSnd_norm (abs_nonneg a)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem lifted_derivative_lipschitz {k : E → ℝ} (hk : Differentiable ℝ k)
    {M : ℝ≥0} {S : Set E} (hD : LipschitzOnWith M (fderiv ℝ k) S)
    (a c : ℝ) : LipschitzOnWith M
      (fderiv ℝ (fun p : WithLp 2 (E×ℝ) => k p.fst+a*p.snd+c)) (graphLensCylinder S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [(lifted_hasFDerivAt hk a c x).fderiv,(lifted_hasFDerivAt hk a c y).fderiv,dist_add_right,dist_eq_norm]
  have he : (fderiv ℝ k x.fst).comp lensFst-(fderiv ℝ k y.fst).comp lensFst =
      (fderiv ℝ k x.fst-fderiv ℝ k y.fst).comp lensFst := by ext v; rfl
  rw [he]
  have hh : ‖fderiv ℝ k x.fst-fderiv ℝ k y.fst‖≤(M:ℝ)*dist x.fst y.fst := by
    simpa only [dist_eq_norm] using hD.dist_le_mul x.fst hx y.fst hy
  have hp : dist x.fst y.fst≤dist x y := by
    simpa only [dist_eq_norm,WithLp.sub_fst] using WithLp.norm_fst_le E (x-y)
  exact (opNorm_comp_le _ _).trans ((mul_le_mul hh lensFst_norm (norm_nonneg _) (by positivity)).trans
    (by simpa using mul_le_mul_of_nonneg_left hp M.coe_nonneg))

private theorem smoothMaximum_scalar_derivative_norm {f g : WithLp 2 (E×ℝ) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {L : ℝ≥0} {η : ℝ} (hη : 0<η) {x : WithLp 2 (E×ℝ)}
    (hDf : ‖fderiv ℝ f x‖≤(L:ℝ)) (hDg : ‖fderiv ℝ g x‖≤(L:ℝ)) :
    ‖fderiv ℝ (fun p => smoothMaximum η (f p) (g p)) x‖≤(L:ℝ) := by
  change ‖fderiv ℝ ((fun p : ℝ×ℝ => smoothMaximum η p.1 p.2) ∘ fun p => (f p,g p)) x‖≤_
  rw [fderiv_comp x (smoothMaximum_hasFDerivAt η (f x,g x)).differentiableAt
    ((hf x).prodMk (hg x)),((hf x).hasFDerivAt.prodMk (hg x).hasFDerivAt).fderiv]
  have hp : ‖(fderiv ℝ f x).prod (fderiv ℝ g x)‖≤(L:ℝ) := by
    apply opNorm_le_bound _ L.coe_nonneg
    intro v
    rw [prod_apply,Prod.norm_def]
    exact max_le (((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hDf (norm_nonneg _)))
      (((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hDg (norm_nonneg _)))
  exact (opNorm_comp_le _ _).trans (by simpa using mul_le_mul (smoothMaximum_derivative_norm_le_one hη (f x,g x)) hp (norm_nonneg _) (by norm_num : (0:ℝ)≤1))

/-- An explicit derivative bound for the actual nested smooth maximum.
Only the original side and height derivatives are hypotheses. -/
theorem roundedGraphLensFunction_derivative_lipschitzOn {ψ lower upper : E → ℝ}
    {S : Set E} {Ms Mh : ℝ≥0} {η : ℝ} (hη : 0<η) (b : ℝ)
    (hψ : Differentiable ℝ ψ) (hl : Differentiable ℝ lower) (hu : Differentiable ℝ upper)
    (hS : Convex ℝ S)
    (hψD : ∀ x∈S, ‖fderiv ℝ ψ x‖≤12)
    (hlD : ∀ x∈S, ‖fderiv ℝ lower x‖≤1)
    (huD : ∀ x∈S, ‖fderiv ℝ upper x‖≤1)
    (hψLip : LipschitzOnWith Ms (fderiv ℝ ψ) S)
    (hlLip : LipschitzOnWith Mh (fderiv ℝ lower) S)
    (huLip : LipschitzOnWith Mh (fderiv ℝ upper) S) :
    LipschitzOnWith (148*(2*smoothMaximumDerivativeConstant/⟨η,hη.le⟩)+Ms+Mh)
      (fderiv ℝ (roundedGraphLensFunction η b ψ lower upper)) (graphLensCylinder S) := by
  let N : ℝ≥0 := 2*smoothMaximumDerivativeConstant/⟨η,hη.le⟩
  let l : WithLp 2 (E×ℝ) → ℝ := fun p => lower p.fst+(-1)*p.snd+(-b)
  let u : WithLp 2 (E×ℝ) → ℝ := fun p => (-upper p.fst)+1*p.snd+(-b)
  let s : WithLp 2 (E×ℝ) → ℝ := fun p => ψ p.fst+0*p.snd+0
  let inner : WithLp 2 (E×ℝ) → ℝ := fun p => smoothMaximum η (l p) (u p)
  have hl' : Differentiable ℝ l := fun x => (lifted_hasFDerivAt hl (-1) (-b) x).differentiableAt
  have hu' : Differentiable ℝ u := fun x => (lifted_hasFDerivAt hu.neg 1 (-b) x).differentiableAt
  have hs' : Differentiable ℝ s := fun x => (lifted_hasFDerivAt hψ 0 0 x).differentiableAt
  have hi' : Differentiable ℝ inner := by
    simpa only [inner,Function.comp_def] using
      ((smoothMaximum_contDiff η).differentiable (by simp)).comp (hl'.prodMk hu')
  have hnegD : ∀ x∈S, ‖fderiv ℝ (fun x => -upper x) x‖≤(1:ℝ≥0) := by
    intro x hx
    change ‖fderiv ℝ (-upper) x‖≤(1:ℝ)
    rw [fderiv_neg,norm_neg]
    exact huD x hx
  have hnegLip : LipschitzOnWith Mh (fderiv ℝ (fun x => -upper x)) S := by
    have he : fderiv ℝ (fun x => -upper x) = fun x => -fderiv ℝ upper x := by
      funext x
      exact fderiv_neg
    rw [he]
    exact huLip.neg
  have hlBound (x) (hx : x∈graphLensCylinder S) : ‖fderiv ℝ l x‖≤(2:ℝ≥0) := by
    simpa [l,show (1:ℝ)+1=2 by norm_num] using
      lifted_derivative_norm hl (L:=1) hlD (-1) (-b) hx
  have huBound (x) (hx : x∈graphLensCylinder S) : ‖fderiv ℝ u x‖≤(2:ℝ≥0) := by
    simpa [u,show (1:ℝ)+1=2 by norm_num] using
      lifted_derivative_norm hu.neg hnegD 1 (-b) hx
  have hsBound (x) (hx : x∈graphLensCylinder S) : ‖fderiv ℝ s x‖≤(12:ℝ≥0) := by
    simpa [s] using lifted_derivative_norm hψ (L:=12) hψD 0 0 hx
  have hlL : LipschitzOnWith Mh (fderiv ℝ l) (graphLensCylinder S) :=
    lifted_derivative_lipschitz hl hlLip (-1) (-b)
  have huL : LipschitzOnWith Mh (fderiv ℝ u) (graphLensCylinder S) :=
    lifted_derivative_lipschitz hu.neg hnegLip 1 (-b)
  have hsL : LipschitzOnWith Ms (fderiv ℝ s) (graphLensCylinder S) :=
    lifted_derivative_lipschitz hψ hψLip 0 0
  have hiL : LipschitzOnWith (4*N+Mh) (fderiv ℝ inner) (graphLensCylinder S) := by
    convert smoothMaximum_scalar_comp_fderiv_lipschitz hη hl' hu'
      (convex_graphLensCylinder hS) hlBound huBound hlL huL using 1
    dsimp [N]
    ring
  have hiBound (x) (hx : x∈graphLensCylinder S) : ‖fderiv ℝ inner x‖≤(12:ℝ≥0) :=
    (smoothMaximum_scalar_derivative_norm hl' hu' hη (hlBound x hx) (huBound x hx)).trans (by norm_num)
  have hsL' := hsL.weaken (show Ms≤Ms+(4*N+Mh) by exact le_add_of_nonneg_right bot_le)
  have hiL' := hiL.weaken (show 4*N+Mh≤Ms+(4*N+Mh) by exact le_add_of_nonneg_left bot_le)
  have hout := smoothMaximum_scalar_comp_fderiv_lipschitz hη hs' hi'
    (convex_graphLensCylinder hS) hsBound hiBound hsL' hiL'
  have he : roundedGraphLensFunction η b ψ lower upper = fun p => smoothMaximum η (s p) (inner p) := by
    funext p
    simp only [roundedGraphLensFunction,s,inner,l,u,zero_mul,add_zero,neg_one_mul,one_mul]
    congr 2 <;> ring
  rw [he]
  convert hout using 1
  dsimp [N]
  ring
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.convex_graphLensCylinder,
      ``ExtendibilityPaper.Geometry.roundedGraphLensFunction_derivative_lipschitzOn] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
