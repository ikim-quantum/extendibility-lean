import ExtendibilityPaper.Geometry.NearIdentitySphereNearest

/-! # Quantitative reach for parametrized spheres in higher codimension

The map may take values in a larger Hilbert space. Normality and nearest-point
uniqueness are derived, rather than assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology
open scoped InnerProductSpace NNReal
namespace ExtendibilityPaper.Geometry
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
theorem parametric_taylor_remainder {g : E → G} {M : ℝ≥0}
    (hg : Differentiable ℝ g) (hD : LipschitzWith M (fderiv ℝ g)) (p q : E) :
    ‖g q-g p-(fderiv ℝ g p) (q-p)‖ ≤ (M:ℝ)*‖q-p‖^2 := by
  have hf (z : E) (_hz : z ∈ segment ℝ p q) :
      HasFDerivWithinAt (fun x => g x-(fderiv ℝ g p) x)
        (fderiv ℝ g z-fderiv ℝ g p) (segment ℝ p q) z :=
    ((hg z).hasFDerivAt.sub (fderiv ℝ g p).hasFDerivAt).hasFDerivWithinAt
  have hb (z : E) (hz : z ∈ segment ℝ p q) :
      ‖fderiv ℝ g z-fderiv ℝ g p‖ ≤ (M:ℝ)*‖q-p‖ := by
    have hh := hD.dist_le_mul z p
    simp only [dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) M.coe_nonneg)
  have hh := (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hf hb (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  convert hh using 1
  · congr 1
    rw [map_sub]
    abel
  · ring

theorem parametric_sphere_normal_chord {g : E → G} {M L : ℝ≥0}
    (hg : Differentiable ℝ g)
    (hupper : ∀ p, ‖fderiv ℝ g p‖ ≤ (L:ℝ))
    (hlower : ∀ p q, dist p q ≤ 2*dist (g p) (g q))
    (hD : LipschitzWith M (fderiv ℝ g))
    {p q : E} {n : G} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hn : ‖n‖ = 1)
    (hnormal : ∀ v : E, ⟪p,v⟫_ℝ = 0 → ⟪n,(fderiv ℝ g p) v⟫_ℝ = 0) :
    |⟪n,g q-g p⟫_ℝ| ≤ 4*((M:ℝ)+(L:ℝ)+1)*dist (g p) (g q)^2 := by
  let D := fderiv ℝ g p
  let a := ⟪p,q-p⟫_ℝ
  have ht : ⟪p,q-p-a • p⟫_ℝ = 0 := by
    simp only [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hp,a]
    ring
  have he := hnormal (q-p-a • p) ht
  have he' : ⟪n,D (q-p)⟫_ℝ = a*⟪n,D p⟫_ℝ := by
    simpa only [D,map_sub,map_smul,inner_sub_right,inner_smul_right,sub_eq_zero] using he
  have hDp : ‖D p‖ ≤ (L:ℝ) := by
    exact (D.le_opNorm p).trans (by simpa only [hp,mul_one] using hupper p)
  have hnDp : |⟪n,D p⟫_ℝ| ≤ (L:ℝ) := by
    exact (abs_real_inner_le_norm n (D p)).trans (by simpa only [hn,one_mul] using hDp)
  have ha : |a| = ‖q-p‖^2/2 := by
    rw [show a = -(‖q-p‖^2/2) from unit_sphere_chord_inner hp hq,abs_neg,
      abs_of_nonneg (by positivity)]
  have hlinear : |⟪n,D (q-p)⟫_ℝ| ≤ ((L:ℝ)/2)*‖q-p‖^2 := by
    rw [he',abs_mul,ha]
    nlinarith [mul_le_mul_of_nonneg_left hnDp (show 0 ≤ ‖q-p‖^2/2 by positivity)]
  have hrem := parametric_taylor_remainder hg hD p q
  have hremInner : |⟪n,g q-g p-D (q-p)⟫_ℝ| ≤ (M:ℝ)*‖q-p‖^2 := by
    exact (abs_real_inner_le_norm n _).trans (by simpa only [hn,one_mul,D] using hrem)
  have hchord : |⟪n,g q-g p⟫_ℝ| ≤ ((M:ℝ)+(L:ℝ)+1)*‖q-p‖^2 := by
    have ht := abs_add_le ⟪n,g q-g p-D (q-p)⟫_ℝ ⟪n,D (q-p)⟫_ℝ
    rw [← inner_add_right,sub_add_cancel] at ht
    nlinarith [sq_nonneg ‖q-p‖]
  have hnorm : ‖q-p‖ ≤ 2*dist (g p) (g q) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hlower p q
  have hsquare : ‖q-p‖^2 ≤ 4*dist (g p) (g q)^2 := by
    nlinarith [norm_nonneg (q-p),dist_nonneg (x := g p) (y := g q)]
  have hh := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ (M:ℝ)+1 by positivity)
  exact hchord.trans (by nlinarith [hh])
/-- A literal sphere curve realizing any tangent vector. -/
private def parametricSphereCurve (p v : E) (t : ℝ) : E :=
  (Real.sqrt (1+t^2*‖v‖^2))⁻¹ • (p+t • v)

private theorem parametricSphereCurve_norm {p v : E} (hp : ‖p‖ = 1) (hv : ⟪p,v⟫_ℝ = 0) (t : ℝ) :
    ‖parametricSphereCurve p v t‖ = 1 := by
  have ha : 0 < 1+t^2*‖v‖^2 := by positivity
  have hnorm : ‖p+t • v‖ = Real.sqrt (1+t^2*‖v‖^2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt ha.le]
    rw [norm_add_sq_real, norm_smul,Real.norm_eq_abs,inner_smul_right,hp,hv]
    rw [mul_pow,sq_abs]
    ring
  rw [parametricSphereCurve,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ha)),
    hnorm,inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne']

private theorem parametricSphereCurve_zero (p v : E) : parametricSphereCurve p v 0 = p := by
  simp [parametricSphereCurve]

private theorem parametricSphereCurve_hasDerivAt (p v : E) : HasDerivAt (parametricSphereCurve p v) v 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1+t^2*‖v‖^2) 0 0 := by
    convert (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖v‖^2)).const_add 1 using 1 <;> simp
  have hs := ha.sqrt (by norm_num : (1+(0:ℝ)^2*‖v‖^2) ≠ 0)
  have hi := hs.inv (by norm_num : Real.sqrt (1+(0:ℝ)^2*‖v‖^2) ≠ 0)
  have hb : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hh := hi.smul hb
  change HasDerivAt (parametricSphereCurve p v) _ 0 at hh
  simpa using hh


/-- Fermat's theorem on the actual normalized sphere curve forces a true
nearest displacement to be normal to every transported sphere tangent. -/
theorem parametric_sphere_minimizer_normal {g : E → G} (hg : Differentiable ℝ g)
    {p : E} {z : G} (hp : ‖p‖ = 1)
    (hmin : ∀ q : E, ‖q‖ = 1 → dist z (g p) ≤ dist z (g q))
    {v : E} (hv : ⟪p,v⟫_ℝ = 0) : ⟪z-g p,(fderiv ℝ g p) v⟫_ℝ = 0 := by
  have hc := parametricSphereCurve_hasDerivAt p v
  have hd : HasDerivAt (fun t => g (parametricSphereCurve p v t)) ((fderiv ℝ g p) v) 0 := by
    change HasDerivAt (g ∘ parametricSphereCurve p v) _ 0
    simpa only [parametricSphereCurve_zero] using
      (hg (parametricSphereCurve p v 0)).hasFDerivAt.comp_hasDerivAt 0 hc
  have he := ((hasDerivAt_const (0:ℝ) z).sub hd).norm_sq
  have hlocal : IsLocalMin (fun t => ‖z-g (parametricSphereCurve p v t)‖^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [parametricSphereCurve_zero,dist_eq_norm] using
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hmin _ (parametricSphereCurve_norm hp hv t))
  have hz := he.deriv.symm.trans hlocal.deriv_eq_zero
  simp only [Pi.sub_apply,parametricSphereCurve_zero,zero_sub,inner_neg_right] at hz
  linarith

theorem parametric_sphere_minimizers_eq {g : E → G} {M L : ℝ≥0}
    (hg : Differentiable ℝ g)
    (hupper : ∀ p, ‖fderiv ℝ g p‖ ≤ (L:ℝ))
    (hlower : ∀ p q, dist p q ≤ 2*dist (g p) (g q))
    (hD : LipschitzWith M (fderiv ℝ g)) {p q : E} {z : G}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hmin : ∀ y : E, ‖y‖ = 1 → dist z (g p) ≤ dist z (g y))
    (heq : dist z (g p) = dist z (g q))
    (hclose : dist z (g p) < 1/(8*((M:ℝ)+(L:ℝ)+1))) : g p = g q := by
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
    have hh := parametric_sphere_minimizer_normal hg hp hmin hv
    change ⟪a,(fderiv ℝ g p) v⟫_ℝ = 0 at hh
    rw [hh,mul_zero]
  have hch := parametric_sphere_normal_chord hg hupper hlower hD hp hq hn hnormal
  have hab : a-b = z-g q := by dsimp [a,b]; abel
  have hsquare : ‖b‖^2 = 2*⟪a,b⟫_ℝ := by
    have hnorm : ‖a-b‖ = ‖a‖ := by
      rw [hab]
      simpa only [a,dist_eq_norm] using heq.symm
    have hh := norm_sub_sq_real a b
    rw [hnorm] at hh
    nlinarith
  have hpair : ⟪a,b⟫_ℝ ≤ ‖a‖ * (4*((M:ℝ)+(L:ℝ)+1)*‖b‖^2) := by
    have habn : ⟪a,b⟫_ℝ = ‖a‖*⟪n,b⟫_ℝ := by
      dsimp only [n]
      rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    rw [habn]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have hb : dist (g p) (g q) = ‖b‖ := by rw [dist_comm,dist_eq_norm]
    rw [hb] at hch
    exact (le_abs_self _).trans hch
  have hfactor : 8*((M:ℝ)+(L:ℝ)+1)*‖a‖ < 1 := by
    have hc := (lt_div_iff₀ (show 0 < 8*((M:ℝ)+(L:ℝ)+1) by positivity)).mp hclose
    rw [dist_eq_norm] at hc
    change ‖a‖*(8*((M:ℝ)+(L:ℝ)+1)) < 1 at hc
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
theorem parametric_sphere_unique_nearest [FiniteDimensional ℝ E]
    {g : E → G} {M L : ℝ≥0} (hg : Differentiable ℝ g)
    (hupper : ∀ p, ‖fderiv ℝ g p‖ ≤ (L:ℝ))
    (hlower : ∀ p q, dist p q ≤ 2*dist (g p) (g q))
    (hD : LipschitzWith M (fderiv ℝ g)) :
    ∀ z ∈ thickening (1/(8*((M:ℝ)+(L:ℝ)+1))) (g '' sphere (0:E) 1),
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
  apply (parametric_sphere_minimizers_eq hg hupper hlower hD (z := z) hp' hq' _ _ _).symm
  · intro v hv
    rw [← hd]
    exact infDist_le_dist_of_mem ⟨v,mem_sphere_zero_iff_norm.mpr hv,rfl⟩
  · exact hd.symm.trans hd'.symm
  · rw [← hd]
    exact (mem_thickening_iff_infDist_lt hne).mp hz

end ExtendibilityPaper.Geometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.parametric_sphere_normal_chord,
      ``ExtendibilityPaper.Geometry.parametric_sphere_minimizer_normal,
      ``ExtendibilityPaper.Geometry.parametric_sphere_unique_nearest] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
