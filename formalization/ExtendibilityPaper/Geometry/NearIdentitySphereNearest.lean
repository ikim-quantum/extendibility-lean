import ExtendibilityPaper.Geometry.NearIdentitySphereReach
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Thickening

/-! # Genuine nearest points on a near-identity sphere

Normality is derived from a differentiable curve on the actual unit sphere.
The normal–chord estimate then proves uniqueness; compactness supplies existence.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped InnerProductSpace NNReal
namespace ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A literal sphere curve realizing any tangent vector. -/
private def sphereCurve (p v : E) (t : ℝ) : E :=
  (Real.sqrt (1+t^2*‖v‖^2))⁻¹ • (p+t • v)

private theorem sphereCurve_norm {p v : E} (hp : ‖p‖ = 1) (hv : ⟪p,v⟫_ℝ = 0) (t : ℝ) :
    ‖sphereCurve p v t‖ = 1 := by
  have ha : 0 < 1+t^2*‖v‖^2 := by positivity
  have hnorm : ‖p+t • v‖ = Real.sqrt (1+t^2*‖v‖^2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt ha.le]
    rw [norm_add_sq_real, norm_smul,Real.norm_eq_abs,inner_smul_right,hp,hv]
    rw [mul_pow,sq_abs]
    ring
  rw [sphereCurve,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ha)),
    hnorm,inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne']

private theorem sphereCurve_zero (p v : E) : sphereCurve p v 0 = p := by
  simp [sphereCurve]

private theorem sphereCurve_hasDerivAt (p v : E) : HasDerivAt (sphereCurve p v) v 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1+t^2*‖v‖^2) 0 0 := by
    convert (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖v‖^2)).const_add 1 using 1 <;> simp
  have hs := ha.sqrt (by norm_num : (1+(0:ℝ)^2*‖v‖^2) ≠ 0)
  have hi := hs.inv (by norm_num : Real.sqrt (1+(0:ℝ)^2*‖v‖^2) ≠ 0)
  have hb : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hh := hi.smul hb
  change HasDerivAt (sphereCurve p v) _ 0 at hh
  simpa using hh


/-- Fermat's theorem on the actual normalized sphere curve forces a true
nearest displacement to be normal to every transported sphere tangent. -/
theorem sphere_image_minimizer_normal {g : E → E} (hg : Differentiable ℝ g)
    {p z : E} (hp : ‖p‖ = 1)
    (hmin : ∀ q : E, ‖q‖ = 1 → dist z (g p) ≤ dist z (g q))
    {v : E} (hv : ⟪p,v⟫_ℝ = 0) : ⟪z-g p,(fderiv ℝ g p) v⟫_ℝ = 0 := by
  have hc := sphereCurve_hasDerivAt p v
  have hd : HasDerivAt (fun t => g (sphereCurve p v t)) ((fderiv ℝ g p) v) 0 := by
    change HasDerivAt (g ∘ sphereCurve p v) _ 0
    simpa only [sphereCurve_zero] using
      (hg (sphereCurve p v 0)).hasFDerivAt.comp_hasDerivAt 0 hc
  have he := ((hasDerivAt_const (0:ℝ) z).sub hd).norm_sq
  have hlocal : IsLocalMin (fun t => ‖z-g (sphereCurve p v t)‖^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [sphereCurve_zero,dist_eq_norm] using
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmin _ (sphereCurve_norm hp hv t))
  have hz := he.deriv.symm.trans hlocal.deriv_eq_zero
  simp only [Pi.sub_apply,sphereCurve_zero,zero_sub,inner_neg_right] at hz
  linarith

/-- Two actual nearest sphere-image points coincide inside the quantitative
radius; their normality is proved internally by sphere curves. -/
theorem nearIdentity_sphere_minimizers_eq {g : E → E} {M : ℝ≥0}
    (hg : Differentiable ℝ g)
    (hsmall : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    (hD : LipschitzWith M (fderiv ℝ g)) {p q z : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hmin : ∀ y : E, ‖y‖ = 1 → dist z (g p) ≤ dist z (g y))
    (heq : dist z (g p) = dist z (g q))
    (hclose : dist z (g p) < 1/(8*((M:ℝ)+1))) : g p = g q := by
  by_cases hz : z = g p
  · have hh : dist z (g q) = 0 := by rw [← heq,hz,dist_self]
    exact hz.symm.trans (dist_eq_zero.mp hh)
  let a := z-g p
  let b := g q-g p
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  let n := ‖a‖⁻¹ • a
  have hn : ‖n‖ = 1 := by
    simp only [n,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  have hnormal (v : E) (hv : ⟪p,v⟫_ℝ = 0) : ⟪n,(fderiv ℝ g p) v⟫_ℝ = 0 := by
    dsimp only [n]
    rw [real_inner_smul_left]
    have hh := sphere_image_minimizer_normal hg hp hmin hv
    change ⟪a,(fderiv ℝ g p) v⟫_ℝ = 0 at hh
    rw [hh,mul_zero]
  have hch := nearIdentity_sphere_normal_chord hg hsmall hD hp hq hn hnormal
  have hab : a-b = z-g q := by dsimp [a,b]; abel
  have hsquare : ‖b‖^2 = 2*⟪a,b⟫_ℝ := by
    have hnorm : ‖a-b‖ = ‖a‖ := by
      rw [hab]
      simpa only [a,dist_eq_norm] using heq.symm
    have hh := norm_sub_sq_real a b
    rw [hnorm] at hh
    nlinarith
  have hpair : ⟪a,b⟫_ℝ ≤ ‖a‖ * (4*((M:ℝ)+1)*‖b‖^2) := by
    have habn : ⟪a,b⟫_ℝ = ‖a‖*⟪n,b⟫_ℝ := by
      dsimp only [n]
      rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    rw [habn]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hb : dist (g p) (g q) = ‖b‖ := by rw [dist_comm,dist_eq_norm]
    rw [hb] at hch
    exact (le_abs_self _).trans hch
  have hfactor : 8*((M:ℝ)+1)*‖a‖ < 1 := by
    have hc := (lt_div_iff₀ (show 0 < 8*((M:ℝ)+1) by positivity)).mp hclose
    rw [dist_eq_norm] at hc
    change ‖a‖*(8*((M:ℝ)+1)) < 1 at hc
    nlinarith
  have hzero : ‖b‖^2 = 0 := by
    by_contra hh
    have hp : 0 < ‖b‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hh)
    have hprod := mul_pos (sub_pos.mpr hfactor) hp
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

/-- Genuine reach of the literal sphere image: compactness provides a
nearest point and the derived normal estimate proves its uniqueness.
The formulation also handles the empty sphere in dimension zero. -/
theorem nearIdentity_sphere_unique_nearest [FiniteDimensional ℝ E]
    {g : E → E} {M : ℝ≥0} (hg : Differentiable ℝ g)
    (hsmall : LipschitzWith (1/2 : ℝ≥0) (fun x => g x-x))
    (hD : LipschitzWith M (fderiv ℝ g)) :
    ∀ z ∈ thickening (1/(8*((M:ℝ)+1))) (g '' sphere (0:E) 1),
      ∃! y, y ∈ g '' sphere (0:E) 1 ∧
        dist z y = infDist z (g '' sphere (0:E) 1) := by
  intro z hz
  let S := g '' sphere (0:E) 1
  have hc : IsCompact S := (isCompact_sphere (0:E) 1).image hg.continuous
  obtain ⟨x,hx,_⟩ := mem_thickening_iff.mp hz
  have hne : S.Nonempty := ⟨x,hx⟩
  obtain ⟨y,hy,hd⟩ := hc.exists_infDist_eq_dist hne z
  refine ⟨y,⟨hy,hd.symm⟩,?_⟩
  rintro y' ⟨hy',hd'⟩
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨q,hq,rfl⟩ := hy'
  have hp' : ‖p‖=1 := mem_sphere_zero_iff_norm.mp hp
  have hq' : ‖q‖=1 := mem_sphere_zero_iff_norm.mp hq
  apply (nearIdentity_sphere_minimizers_eq hg hsmall hD (z := z) hp' hq' _ _ _).symm
  · intro v hv
    rw [← hd]
    exact infDist_le_dist_of_mem ⟨v,mem_sphere_zero_iff_norm.mpr hv,rfl⟩
  · exact hd.symm.trans hd'.symm
  · rw [← hd]
    exact (mem_thickening_iff_infDist_lt hne).mp hz

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.sphere_image_minimizer_normal,
      ``ExtendibilityPaper.Geometry.nearIdentity_sphere_minimizers_eq,
      ``ExtendibilityPaper.Geometry.nearIdentity_sphere_unique_nearest] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
