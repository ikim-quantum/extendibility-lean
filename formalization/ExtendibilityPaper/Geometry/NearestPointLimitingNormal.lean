import ExtendibilityPaper.Geometry.NearestPointReach

/-!
# Limits of genuine proximal normals

The full-radius quadratic inequality implies strict nearest-point uniqueness
on every shorter unit ray. For a compact set with reach, this inequality is
closed under convergence of the nearest feet and normalized displacements.
Thus the limiting direction is an actual normal for every offset below reach.
No ray-prolongation or limiting-normal assumption is added to reach.
-/

noncomputable section
open Set Metric Topology Filter
open scoped InnerProductSpace

namespace ExtendibilityPaper.Geometry.NearestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Set E} {p v q : E} {R t : ℝ}

/-- A quadratic normal has strictly smaller distance to its base point than
to any other point of the set, at every positive offset below its radius. -/
theorem unit_ray_dist_lt_of_quadratic_normal (hR : 0 < R) (hv : ‖v‖ = 1)
    (hquad : ∀ q ∈ S, ⟪v, q-p⟫_ℝ ≤ ‖q-p‖^2 / (2*R))
    (ht : 0 < t) (htR : t < R) (hq : q ∈ S) (hqp : q ≠ p) :
    t < dist (p+t • v) q := by
  have hnorm : ‖t • v‖ = t := by
    simp [norm_smul, hv, abs_of_pos ht]
  have hvector : p+t • v-q = t • v-(q-p) := by abel
  have hsq : dist (p+t • v) q ^ 2 =
      t^2 + ‖q-p‖^2 - 2*t*⟪v,q-p⟫_ℝ := by
    rw [dist_eq_norm, hvector, norm_sub_sq_real, hnorm, real_inner_smul_left]
    ring
  have hbound : 2*t*⟪v,q-p⟫_ℝ ≤ (t/R)*‖q-p‖^2 := by
    have hm := mul_le_mul_of_nonneg_left (hquad q hq) (by positivity : 0 ≤ 2*t)
    convert hm using 1
    field_simp
  have hpos : 0 < (1-t/R)*‖q-p‖^2 :=
    mul_pos (sub_pos.mpr ((div_lt_one hR).mpr htR))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqp)))
  have hsq' : t^2 < dist (p+t • v) q ^ 2 := by nlinarith
  nlinarith [show 0 ≤ dist (p+t • v) q from dist_nonneg]

/-- The quadratic normal inequality produces the exact distance and the
unique nearest point, without compactness or a separate reach hypothesis. -/
theorem unit_ray_nearest_of_quadratic_normal (hR : 0 < R) (hp : p ∈ S)
    (hv : ‖v‖ = 1)
    (hquad : ∀ q ∈ S, ⟪v,q-p⟫_ℝ ≤ ‖q-p‖^2 / (2*R))
    (ht : 0 < t) (htR : t < R) :
    dist (p+t • v) p = t ∧ infDist (p+t • v) S = t ∧
      ∀ q ∈ S, dist (p+t • v) q = infDist (p+t • v) S → q = p := by
  have hdist : dist (p+t • v) p = t := by
    simp [dist_eq_norm, norm_smul, hv, abs_of_pos ht]
  have hmin : ∀ q ∈ S, t ≤ dist (p+t • v) q := by
    intro q hq
    by_cases hqp : q=p
    · simpa [hqp] using hdist.ge
    · exact (unit_ray_dist_lt_of_quadratic_normal hR hv hquad ht htR hq hqp).le
  have hinf : infDist (p+t • v) S = t :=
    le_antisymm ((infDist_le_dist_of_mem hp).trans_eq hdist)
      ((le_infDist ⟨p,hp⟩).mpr hmin)
  refine ⟨hdist,hinf,?_⟩
  intro q hq heq
  by_contra hqp
  have hlt := unit_ray_dist_lt_of_quadratic_normal hR hv hquad ht htR hq hqp
  rw [heq,hinf] at hlt
  exact lt_irrefl _ hlt

variable [ProperSpace E]

/-- Actual normalized proximal directions satisfy the radius-R quadratic
inequality. Their normalization is well-defined because the displacement
has positive length. -/
theorem normalized_proximal_inequality_of_reach (hS : IsCompact S)
    (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    {x p q : E} (hx : x ∈ thickening R S) (hp : p ∈ S)
    (hxp : dist x p = infDist x S) (hd : 0 < dist x p) (hq : q ∈ S) :
    ⟪(dist x p)⁻¹ • (x-p), q-p⟫_ℝ ≤ ‖q-p‖^2 / (2*R) := by
  have hb := proximal_inequality_of_reach hS R hR hreach hx hp hxp hq
  have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hd.le)
  rw [real_inner_smul_left]
  convert hm using 1
  field_simp

/-- Limits of the nearest feet and unit proximal directions retain the
full-radius quadratic normal inequality. The ambient points themselves
need not converge, and their distances need not tend to zero. -/
theorem limiting_proximal_normal_spec (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    (x foot : ℕ → E) (hfoot : ∀ k, foot k ∈ S)
    (hx : ∀ k, x k ∈ thickening R S) (hout : ∀ k, x k ∉ S)
    (hmin : ∀ k, dist (x k) (foot k) = infDist (x k) S)
    {p v : E} (hp : Tendsto foot atTop (𝓝 p))
    (hv : Tendsto (fun k => (dist (x k) (foot k))⁻¹ • (x k-foot k))
      atTop (𝓝 v)) :
    p ∈ S ∧ ‖v‖ = 1 ∧ ∀ q ∈ S, ⟪v,q-p⟫_ℝ ≤ ‖q-p‖^2 / (2*R) := by
  have hd (k : ℕ) : 0 < dist (x k) (foot k) := by
    apply dist_pos.mpr
    intro heq
    exact hout k (heq ▸ hfoot k)
  have hunit (k : ℕ) : ‖(dist (x k) (foot k))⁻¹ • (x k-foot k)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd k).le),
      ← dist_eq_norm, inv_mul_cancel₀ (hd k).ne']
  refine ⟨hS.isClosed.mem_of_tendsto hp (Eventually.of_forall hfoot), ?_, ?_⟩
  · exact tendsto_nhds_unique hv.norm (by simpa only [hunit] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  · intro q hq
    apply le_of_tendsto_of_tendsto'
      (hv.inner (tendsto_const_nhds.sub hp))
      (((tendsto_const_nhds.sub hp).norm.pow 2).div_const (2*R))
    intro k
    exact normalized_proximal_inequality_of_reach hS R hR hreach
      (hx k) (hfoot k) (hmin k) (hd k) hq

/-- Every shorter offset of a limiting actual proximal unit normal has
the limiting foot as its unique nearest point, with exact distance `t`. -/
theorem limiting_proximal_normal_ray (hS : IsCompact S) (R : ℝ) (hR : 0 < R)
    (hreach : ∀ z ∈ thickening R S,
      ∃! q : E, q ∈ S ∧ dist z q = infDist z S)
    (x foot : ℕ → E) (hfoot : ∀ k, foot k ∈ S)
    (hx : ∀ k, x k ∈ thickening R S) (hout : ∀ k, x k ∉ S)
    (hmin : ∀ k, dist (x k) (foot k) = infDist (x k) S)
    {p v : E} (hp : Tendsto foot atTop (𝓝 p))
    (hv : Tendsto (fun k => (dist (x k) (foot k))⁻¹ • (x k-foot k))
      atTop (𝓝 v)) {t : ℝ} (ht : 0 < t) (htR : t < R) :
    dist (p+t • v) p = t ∧ infDist (p+t • v) S = t ∧
      extension hS R (p+t • v) = p ∧
      ∀ q ∈ S, dist (p+t • v) q = infDist (p+t • v) S → q = p := by
  obtain ⟨hpS,hunit,hquad⟩ :=
    limiting_proximal_normal_spec hS R hR hreach x foot hfoot hx hout hmin hp hv
  obtain ⟨hdist,hinf,hunique⟩ :=
    unit_ray_nearest_of_quadratic_normal hR hpS hunit hquad ht htR
  have hmem : p+t • v ∈ thickening R S :=
    mem_thickening_iff.mpr ⟨p,hpS,hdist.trans_lt htR⟩
  refine ⟨hdist,hinf,?_,hunique⟩
  rw [extension_of_mem hS hmem]
  exact hunique _ (map hS R ⟨_,hmem⟩).property (map_dist hS R ⟨_,hmem⟩)

end ExtendibilityPaper.Geometry.NearestPoint

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.NearestPoint.unit_ray_dist_lt_of_quadratic_normal,
      ``ExtendibilityPaper.Geometry.NearestPoint.unit_ray_nearest_of_quadratic_normal,
      ``ExtendibilityPaper.Geometry.NearestPoint.normalized_proximal_inequality_of_reach,
      ``ExtendibilityPaper.Geometry.NearestPoint.limiting_proximal_normal_spec,
      ``ExtendibilityPaper.Geometry.NearestPoint.limiting_proximal_normal_ray] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
