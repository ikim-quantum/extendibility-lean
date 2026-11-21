import ExtendibilityPaper.SectionNine.MergingNativeSlabUnionGraph

/-!
# The profile `smoothMax ε (σ t) (W v)`: wall bounds and transversality

The sets of a `SlabProfile` are sublevel sets of `smoothMax ε (σ t) (W v)`.
This file contains what is used of such a function.

* Facts on the regularized maximum: strict monotonicity in the first
  argument above the threshold (`smoothMax_lt_left`), and a lower bound for
  its weight where the maximum exceeds the second argument by a definite
  amount (`smoothMaxWeight_lower`).
* `hasDerivAt_profile`: the derivative of the profile along a curve.
* `wall_neg`, `wall_radial_pos`: a wall function which is nonpositive
  exactly on the round ball and regular at its zeros is negative inside, and
  its radial derivative is positive on the sphere.
* `WallBounds`, `exists_wallBounds`: a collar of the sphere on which the
  radial derivative is positive, a negative upper bound of the wall function
  inside that collar, and a bound of the radial derivative on the rim zone.
* `WallBounds.derivative_pos`: the derivative of the profile along a vector
  with positive radial part is positive wherever the profile is close to
  zero, provided the height part dominates the radial part where the weight
  of the height is not zero. The wall function is not assumed to be radial:
  inside the collar the weight of the height is bounded below.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry

/-! ### The regularized maximum -/

theorem softStep_pos {y : ℝ} (hy : -1 < y) : 0 < softStep y := by
  unfold softStep
  exact Real.smoothTransition.pos_of_pos (by linarith)

theorem softPlus_lt_of_lt {y y' : ℝ} (h : y < y') (hy' : -1 < y') : softPlus y < softPlus y' := by
  have smono : StrictMonoOn softPlus (Ici (-1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) differentiable_softPlus.continuous.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [deriv_softPlus]
    exact softStep_pos hx
  calc softPlus y ≤ softPlus (max y (-1)) := monotone_softPlus (le_max_left _ _)
    _ < softPlus y' := smono (mem_Ici.mpr (le_max_right y (-1)))
        (mem_Ici.mpr hy'.le) (max_lt h hy')

theorem softPlus_le_mul_softStep {y : ℝ} (hy : -1 ≤ y) : softPlus y ≤ (y + 1) * softStep y := by
  unfold softPlus
  have h := intervalIntegral.integral_mono_on hy
    (continuous_softStep.intervalIntegrable _ _)
    (intervalIntegrable_const (c := softStep y) (μ := MeasureTheory.volume))
    (fun s hs => monotone_softStep hs.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add] at h
  exact h

theorem smoothMax_mono_left {ε : ℝ} (hε : 0 < ε) {u u' : ℝ} (h : u ≤ u') (w : ℝ) :
    smoothMax ε u w ≤ smoothMax ε u' w := by
  unfold smoothMax
  have arg : (u - w)/ε ≤ (u' - w)/ε := by gcongr
  have := mul_le_mul_of_nonneg_left (monotone_softPlus arg) hε.le
  linarith

theorem smoothMax_lt_left {ε : ℝ} (hε : 0 < ε) {u u' w : ℝ} (h : u < u') (hw : w - ε < u') :
    smoothMax ε u w < smoothMax ε u' w := by
  unfold smoothMax
  have arg : (u - w)/ε < (u' - w)/ε := by gcongr
  have big : -1 < (u' - w)/ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have := mul_lt_mul_of_pos_left (softPlus_lt_of_lt arg big) hε
  linarith

/-- If the wall value is negative and the regularized maximum is nonpositive
at a larger height, it is negative. -/
theorem smoothMax_neg_of_lt {ε : ℝ} (hε : 0 < ε) {u u' w : ℝ} (h : u < u') (hw : w < 0)
    (hq : smoothMax ε u' w ≤ 0) : smoothMax ε u w < 0 := by
  by_cases c : w - ε < u'
  · exact lt_of_lt_of_le (smoothMax_lt_left hε h c) hq
  · rw [smoothMax_of_ge hε (by linarith)]
    exact hw

theorem add_le_zero_of_smoothMax_zero_le {ε : ℝ} (hε : 0 < ε) {u : ℝ}
    (h : smoothMax ε u 0 ≤ 0) : u + ε ≤ 0 := by
  by_contra c
  have lt := smoothMax_lt_left hε (u := -ε) (u' := u) (w := 0) (by linarith) (by linarith)
  rw [smoothMax_of_ge hε (by linarith : -ε + ε ≤ (0:ℝ))] at lt
  linarith

theorem lt_of_add_lt_smoothMax {ε u w : ℝ} (hε : 0 < ε) (h : w + ε < smoothMax ε u w) :
    w + ε < u := by
  by_contra c
  exact absurd (smoothMax_le_add hε (not_lt.mp c)) (not_le.mpr h)

/-- Where the regularized maximum exceeds its second argument by `κ`, the
weight of the first argument is at least `min 1 (κ/(2ε))`. -/
theorem smoothMaxWeight_lower {ε u w κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (h : w + κ ≤ smoothMax ε u w) : min 1 (κ/(2*ε)) ≤ smoothMaxWeight ε u w := by
  unfold smoothMax at h
  unfold smoothMaxWeight
  have plus : κ ≤ softPlus ((u - w)/ε) * ε := by linarith [mul_comm ε (softPlus ((u - w)/ε))]
  by_cases big : 1 ≤ (u - w)/ε
  · rw [softStep_of_ge big]
    exact min_le_left _ _
  · have low : -1 ≤ (u - w)/ε := by
      by_contra c
      rw [softPlus_of_le (by linarith), zero_mul] at plus
      linarith
    have b := softPlus_le_mul_softStep low
    have s0 := softStep_nonneg ((u - w)/ε)
    have two : softPlus ((u - w)/ε) ≤ 2 * softStep ((u - w)/ε) := by nlinarith
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right two hε.le
    linarith

/-- A positive continuous function on a compact set has a positive lower
bound. -/
theorem exists_pos_lower_bound {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (cont : ContinuousOn f K) (pos : ∀ x ∈ K, 0 < f x) :
    ∃ c, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl|ne
  · exact ⟨1,one_pos,fun x hx => hx.elim⟩
  · obtain ⟨x₀,hx₀,min⟩ := hK.exists_isMinOn ne cont
    exact ⟨f x₀,pos x₀ hx₀,fun x hx => isMinOn_iff.mp min x hx⟩

/-! ### The profile along a curve -/

section Profile

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_profile {W : X → ℝ} {Ω : Set X} {ε : ℝ} {σ : ℝ → ℝ} (hε : 0 < ε)
    (contW : Continuous W) (openΩ : IsOpen Ω) (smoothW : ContDiffOn ℝ ∞ W Ω)
    (smoothσ : ContDiff ℝ ∞ σ) {p : X × ℝ} (hp : p.1 ∈ Ω ∨ W p.1 + ε < σ p.2) :
    ContDiffAt ℝ ∞ (fun p : X × ℝ => smoothMax ε (σ p.2) (W p.1)) p := by
  have hσ : ContDiffAt ℝ ∞ (fun p : X × ℝ => σ p.2) p :=
    smoothσ.contDiffAt.comp p contDiffAt_snd
  rcases hp with h|h
  · have hW : ContDiffAt ℝ ∞ (fun p : X × ℝ => W p.1) p :=
      (smoothW.contDiffAt (openΩ.mem_nhds h)).comp p contDiffAt_fst
    exact (contDiff_smoothMax ε).contDiffAt.comp p (hσ.prodMk hW)
  · refine hσ.congr_of_eventuallyEq ?_
    have open' : IsOpen {p : X × ℝ | W p.1 + ε < σ p.2} :=
      isOpen_lt ((contW.comp continuous_fst).add continuous_const)
        (smoothσ.continuous.comp continuous_snd)
    filter_upwards [open'.mem_nhds h] with z hz
    exact smoothMax_of_le hε (le_of_lt hz)

/-- The derivative of the profile along a curve. Where the wall function is
not known to be differentiable the weight of the height is one. -/
theorem hasDerivAt_profile {W : X → ℝ} {Ω : Set X} {ε : ℝ} {σ : ℝ → ℝ} (hε : 0 < ε)
    (contW : Continuous W) (openΩ : IsOpen Ω) (smoothW : ContDiffOn ℝ ∞ W Ω)
    (smoothσ : ContDiff ℝ ∞ σ) {γv : ℝ → X} {γt : ℝ → ℝ} {v' : X} {t' s₀ : ℝ}
    (hv : HasDerivAt γv v' s₀) (ht : HasDerivAt γt t' s₀)
    (hp : γv s₀ ∈ Ω ∨ W (γv s₀) + ε < σ (γt s₀)) :
    HasDerivAt (fun s => smoothMax ε (σ (γt s)) (W (γv s)))
      (smoothMaxWeight ε (σ (γt s₀)) (W (γv s₀)) * (deriv σ (γt s₀) * t') +
        (1 - smoothMaxWeight ε (σ (γt s₀)) (W (γv s₀))) * fderiv ℝ W (γv s₀) v') s₀ := by
  have hσ : HasDerivAt (fun s => σ (γt s)) (deriv σ (γt s₀) * t') s₀ :=
    ((smoothσ.differentiable (by simp)).differentiableAt.hasDerivAt).comp s₀ ht
  rcases hp with h|h
  · have dW : HasFDerivAt W (fderiv ℝ W (γv s₀)) (γv s₀) :=
      ((smoothW.contDiffAt (openΩ.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
    have hW : HasDerivAt (fun s => W (γv s)) (fderiv ℝ W (γv s₀) v') s₀ :=
      dW.comp_hasDerivAt s₀ hv
    have key := (hasFDerivAt_smoothMax_comp hε.ne' hσ.hasFDerivAt hW.hasFDerivAt).hasDerivAt
    convert key using 1
    simp
  · have eq : (fun s => smoothMax ε (σ (γt s)) (W (γv s))) =ᶠ[𝓝 s₀] fun s => σ (γt s) := by
      have cont : ContinuousAt (fun s => σ (γt s) - (W (γv s) + ε)) s₀ :=
        (smoothσ.continuous.continuousAt.comp ht.continuousAt).sub
          ((contW.continuousAt.comp hv.continuousAt).add continuousAt_const)
      filter_upwards [cont.eventually (lt_mem_nhds (sub_pos.mpr h))] with s hs
      exact smoothMax_of_le hε (by linarith)
    rw [smoothMaxWeight_of_le hε (le_of_lt h)]
    simpa using hσ.congr_of_eventuallyEq eq

end Profile

/-! ### The wall function -/

variable {m : ℕ}

/-- The wall function vanishes on the sphere. -/
theorem wall_sphere_eq_zero {W : Ambient m → ℝ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (contW : Continuous W) (wall : ∀ v, ‖v‖ ≤ R + r → (W v ≤ 0 ↔ ‖v‖ ≤ R)) {v : Ambient m}
    (hv : ‖v‖ = R) : W v = 0 := by
  refine le_antisymm ((wall v (by linarith)).mpr hv.le) ?_
  have lim : Tendsto (fun s : ℝ => W ((1+s) • v)) (𝓝[>] 0) (𝓝 (W v)) := by
    have c : Continuous fun s : ℝ => W ((1+s) • v) := contW.comp (by fun_prop)
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < r/R by positivity)] with s hs
  have n : ‖(1+s) • v‖ = (1+s)*R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]), hv]
  have up : s * R < r := (lt_div_iff₀ hR).mp hs.2
  by_contra neg
  have inside := (wall ((1+s) • v) (by rw [n]; linarith)).mp (le_of_not_ge neg)
  rw [n] at inside
  nlinarith [hs.1]

/-- The wall function is negative inside the ball. -/
theorem wall_neg {W : Ambient m → ℝ} {R r : ℝ} (hr : 0 < r)
    (wall : ∀ v, ‖v‖ ≤ R + r → (W v ≤ 0 ↔ ‖v‖ ≤ R))
    (regular : ∀ v, ‖v‖ ≤ R → W v = 0 → fderiv ℝ W v ≠ 0) {v : Ambient m} (hv : ‖v‖ < R) :
    W v < 0 := by
  refine lt_of_le_of_ne ((wall v (by linarith)).mpr hv.le) fun eq => ?_
  have lmax : IsLocalMax W v := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)] with z hz
    rw [eq]
    have hz' := mem_ball_zero_iff.mp hz
    exact (wall z (by linarith)).mpr hz'.le
  exact regular v hv.le eq lmax.fderiv_eq_zero

/-- The radial derivative of the wall function is positive on the sphere. -/
theorem wall_radial_pos {W : Ambient m → ℝ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (wall : ∀ v, ‖v‖ ≤ R + r → (W v ≤ 0 ↔ ‖v‖ ≤ R)) {v : Ambient m} (hv : ‖v‖ = R)
    (zero : W v = 0) (diff : DifferentiableAt ℝ W v) (reg : fderiv ℝ W v ≠ 0) :
    0 < fderiv ℝ W v v := by
  have hd : HasFDerivAt W (fderiv ℝ W v) v := diff.hasFDerivAt
  have vv : inner ℝ v v = R^2 := by rw [real_inner_self_eq_norm_sq, hv]
  have inward : ∀ ξ : Ambient m, inner ℝ v ξ < 0 → fderiv ℝ W v ξ ≤ 0 := by
    intro ξ hξ
    have line : HasDerivAt (fun s : ℝ => v + s • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add v
    have hd' : HasFDerivAt W (fderiv ℝ W v) (v + (0:ℝ) • ξ) := by simpa using hd
    have comp : HasDerivAt (fun s : ℝ => W (v + s • ξ)) (fderiv ℝ W v ξ) 0 :=
      hd'.comp_hasDerivAt 0 line
    have lim : Tendsto (slope (fun s : ℝ => W (v + s • ξ)) 0) (𝓝[>] 0) (𝓝 (fderiv ℝ W v ξ)) :=
      (hasDerivAt_iff_tendsto_slope.mp comp).mono_left
        (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
    refine le_of_tendsto lim ?_
    have cpos : 0 < -(2 * inner ℝ v ξ) / (‖ξ‖^2 + 1) := div_pos (by linarith) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT cpos] with s hs
    rw [slope_def_field]
    have bound : s * (‖ξ‖^2 + 1) < -(2 * inner ℝ v ξ) := (lt_div_iff₀ (by positivity)).mp hs.2
    have k : 2 * inner ℝ v ξ + s * ‖ξ‖^2 < 0 := by nlinarith [hs.1]
    have sq : ‖v + s • ξ‖^2 ≤ R^2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hs.1]
      nlinarith [mul_pos hs.1 (neg_pos.mpr k)]
    have le : ‖v + s • ξ‖ ≤ R := (sq_le_sq₀ (norm_nonneg _) hR.le).mp sq
    have neg : W (v + s • ξ) ≤ 0 := (wall _ (by linarith)).mpr le
    simp only [zero_smul, add_zero, sub_zero, zero]
    exact div_nonpos_of_nonpos_of_nonneg neg hs.1.le
  have dv : 0 ≤ fderiv ℝ W v v := by
    have := inward (-v) (by rw [inner_neg_right, vv]; nlinarith)
    rw [map_neg] at this
    linarith
  have closedHalf : ∀ ξ : Ambient m, inner ℝ v ξ ≤ 0 → fderiv ℝ W v ξ ≤ 0 := by
    intro ξ hξ
    refine le_of_forall_pos_le_add fun κ hκ => ?_
    have den : 0 < fderiv ℝ W v v + 1 := by linarith
    have step := inward (ξ - (κ/(fderiv ℝ W v v + 1)) • v) (by
      rw [inner_sub_right, inner_smul_right, vv]
      have : 0 < κ/(fderiv ℝ W v v + 1) * R^2 := by positivity
      linarith)
    rw [map_sub, map_smul, smul_eq_mul] at step
    have small : κ/(fderiv ℝ W v v + 1) * fderiv ℝ W v v ≤ κ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ den]
      nlinarith
    linarith
  have perp : ∀ ξ : Ambient m, inner ℝ v ξ = 0 → fderiv ℝ W v ξ = 0 := by
    intro ξ hξ
    refine le_antisymm (closedHalf ξ hξ.le) ?_
    have := closedHalf (-ξ) (by rw [inner_neg_right, hξ, neg_zero])
    rw [map_neg] at this
    linarith
  refine lt_of_le_of_ne dv fun eq => reg ?_
  refine ContinuousLinearMap.ext fun ξ => ?_
  have decomp : fderiv ℝ W v ξ =
      fderiv ℝ W v (ξ - (inner ℝ v ξ / R^2) • v) + (inner ℝ v ξ / R^2) * fderiv ℝ W v v := by
    rw [map_sub, map_smul, smul_eq_mul]
    ring
  have orth : inner ℝ v (ξ - (inner ℝ v ξ / R^2) • v) = 0 := by
    rw [inner_sub_right, inner_smul_right, vv, div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne'), sub_self]
  rw [decomp, perp _ orth, ← eq, mul_zero, add_zero, zero_apply]

/-- Bounds for a wall function: a collar of the sphere on which it is
smooth with positive radial derivative, a negative upper bound inside the
collar, and a bound of the radial derivative on the rim zone. -/
structure WallBounds (W : Ambient m → ℝ) (Ω : Set (Ambient m)) (R η r₂ δ M : ℝ) : Prop where
  hr₂ : 0 < r₂
  hr₂R : r₂ < R
  hδ : 0 < δ
  hM : 0 ≤ M
  rim : ∀ v, R - r₂ ≤ ‖v‖ → ‖v‖ ≤ R + r₂ → v ∈ Ω ∧ 0 < fderiv ℝ W v v
  deep : ∀ v, ‖v‖ ≤ R - r₂ → W v ≤ -δ
  zone : ∀ v, ‖v‖ ≤ R → -η ≤ W v → v ∈ Ω ∧ |fderiv ℝ W v v| ≤ M

theorem exists_wallBounds {W : Ambient m → ℝ} {Ω : Set (Ambient m)} {R r η : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hη : 0 < η) (contW : Continuous W)
    (wall : ∀ v, ‖v‖ ≤ R + r → (W v ≤ 0 ↔ ‖v‖ ≤ R)) (openΩ : IsOpen Ω)
    (subΩ : {v | ‖v‖ ≤ R ∧ -η ≤ W v} ⊆ Ω) (smoothW : ContDiffOn ℝ ∞ W Ω)
    (regular : ∀ v, ‖v‖ ≤ R → W v = 0 → fderiv ℝ W v ≠ 0) :
    ∃ r₂ δ M, r₂ ≤ r ∧ WallBounds W Ω R η r₂ δ M := by
  have zeroS : ∀ v, ‖v‖ = R → W v = 0 := fun v hv => wall_sphere_eq_zero hR hr contW wall hv
  have sphereΩ : ∀ v, ‖v‖ = R → v ∈ Ω := fun v hv =>
    subΩ ⟨hv.le,by rw [zeroS v hv]; linarith⟩
  have diffΩ : ∀ v ∈ Ω, DifferentiableAt ℝ W v := fun v hv =>
    (smoothW.contDiffAt (openΩ.mem_nhds hv)).differentiableAt (by simp)
  have radial : ∀ v, ‖v‖ = R → 0 < fderiv ℝ W v v := fun v hv =>
    wall_radial_pos hR hr wall hv (zeroS v hv) (diffΩ v (sphereΩ v hv))
      (regular v hv.le (zeroS v hv))
  have contA : ContinuousOn (fun v => fderiv ℝ W v v) Ω :=
    (smoothW.continuousOn_fderiv_of_isOpen openΩ (by simp)).clm_apply continuousOn_id
  let U : Set (Ambient m) := Ω ∩ (fun v => fderiv ℝ W v v) ⁻¹' Ioi 0
  have openU : IsOpen U := contA.isOpen_inter_preimage openΩ isOpen_Ioi
  have sphereU : sphere (0 : Ambient m) R ⊆ U := fun v hv =>
    ⟨sphereΩ v (mem_sphere_zero_iff_norm.mp hv),radial v (mem_sphere_zero_iff_norm.mp hv)⟩
  obtain ⟨d,hd,thick⟩ :=
    (isCompact_sphere (0 : Ambient m) R).exists_thickening_subset_open openU sphereU
  let r₂ := min (d/2) (min r (R/2))
  have hr₂ : 0 < r₂ := lt_min (by linarith) (lt_min hr (by linarith))
  have r₂d : r₂ < d := (min_le_left _ _).trans_lt (by linarith)
  have r₂r : r₂ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have r₂R : r₂ ≤ R/2 := (min_le_right _ _).trans (min_le_right _ _)
  have rim : ∀ v : Ambient m, R - r₂ ≤ ‖v‖ → ‖v‖ ≤ R + r₂ → v ∈ Ω ∧ 0 < fderiv ℝ W v v := by
    intro v lo hi
    have npos : 0 < ‖v‖ := by linarith
    apply thick
    rw [mem_thickening_iff]
    refine ⟨(R/‖v‖) • v,?_,?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR npos),
        div_mul_cancel₀ _ npos.ne']
    · have eq : v - (R/‖v‖) • v = (1 - R/‖v‖) • v := by rw [sub_smul, one_smul]
      have h1 : (1 - R/‖v‖) * ‖v‖ = ‖v‖ - R := by field_simp
      have h2 : |1 - R/‖v‖| * ‖v‖ = |‖v‖ - R| := by
        rw [← h1, abs_mul, abs_of_pos npos]
      rw [dist_eq_norm, eq, norm_smul, Real.norm_eq_abs, h2]
      exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans_lt r₂d
  obtain ⟨δ,hδ,deep⟩ : ∃ δ, 0 < δ ∧ ∀ v : Ambient m, ‖v‖ ≤ R - r₂ → W v ≤ -δ := by
    obtain ⟨c,hc,low⟩ := exists_pos_lower_bound (isCompact_closedBall (0 : Ambient m) (R - r₂))
      (f := fun v => -W v) contW.neg.continuousOn (fun v hv => by
        have := wall_neg hr wall regular (v := v) (by linarith [mem_closedBall_zero_iff.mp hv])
        linarith)
    exact ⟨c,hc,fun v hv => by linarith [low v (mem_closedBall_zero_iff.mpr hv)]⟩
  have compactK : IsCompact {v : Ambient m | ‖v‖ ≤ R ∧ -η ≤ W v} := by
    have closed : IsClosed ({v : Ambient m | ‖v‖ ≤ R} ∩ {v : Ambient m | -η ≤ W v}) :=
      (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const contW)
    exact (isCompact_closedBall (0 : Ambient m) R).of_isClosed_subset closed
      (fun v hv => mem_closedBall_zero_iff.mpr hv.1)
  obtain ⟨C,hC⟩ := compactK.exists_bound_of_continuousOn (contA.mono subΩ)
  refine ⟨r₂,δ,max C 0,r₂r,⟨hr₂,by linarith,hδ,le_max_right _ _,rim,deep,
    fun v hv hη' => ⟨subΩ ⟨hv,hη'⟩,?_⟩⟩⟩
  have := hC v ⟨hv,hη'⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- Near the zero level of the profile, either the wall function is smooth
at the point or the profile is locally the height function. -/
theorem WallBounds.smooth_or_far {W : Ambient m → ℝ} {Ω : Set (Ambient m)} {R η r₂ δ M : ℝ}
    (B : WallBounds W Ω R η r₂ δ M) {ε : ℝ} (hε : 0 < ε) (hη : 3*ε ≤ η) {v : Ambient m} {u : ℝ}
    (hv : ‖v‖ ≤ R + r₂) (hq : -(2*ε) < smoothMax ε u (W v)) : v ∈ Ω ∨ W v + ε < u := by
  by_cases near : R - r₂ ≤ ‖v‖
  · exact Or.inl (B.rim v near hv).1
  · by_cases zone : -η ≤ W v
    · exact Or.inl (B.zone v (by linarith [B.hr₂, not_le.mp near]) zone).1
    · exact Or.inr (lt_of_add_lt_smoothMax hε (by linarith [not_le.mp zone]))

/-- **Transversality.** The derivative of the profile along a vector with
radial part `ρ • v`, `0 < ρ`, and height part of weight `P` is positive at
points where the profile is at least `-T'`, if `ρ * M < min 1 (δ/(4ε)) * P`
wherever the weight of the height is not zero. -/
theorem WallBounds.derivative_pos {W : Ambient m → ℝ} {Ω : Set (Ambient m)} {R η r₂ δ M : ℝ}
    (B : WallBounds W Ω R η r₂ δ M) {ε : ℝ} (hε : 0 < ε) (hη : 3*ε ≤ η) {v : Ambient m}
    {u P ρ T' : ℝ} (hv : ‖v‖ ≤ R + r₂) (hT'δ : T' ≤ δ/2) (hT'ε : T' ≤ ε/2)
    (hq : -T' ≤ smoothMax ε u (W v)) (hρ : 0 < ρ)
    (hP : smoothMaxWeight ε u (W v) ≠ 0 → ρ * M < min 1 (δ/(4*ε)) * P) :
    0 < smoothMaxWeight ε u (W v) * P +
      (1 - smoothMaxWeight ε u (W v)) * (ρ * fderiv ℝ W v v) := by
  have ω0 := smoothMaxWeight_nonneg ε u (W v)
  have ω1 := smoothMaxWeight_le_one ε u (W v)
  have hω₀ : 0 < min 1 (δ/(4*ε)) := lt_min one_pos (div_pos B.hδ (by positivity))
  have Ppos : smoothMaxWeight ε u (W v) ≠ 0 → 0 < P := fun hne =>
    (mul_pos_iff_of_pos_left hω₀).mp (lt_of_le_of_lt (mul_nonneg hρ.le B.hM) (hP hne))
  by_cases near : R - r₂ ≤ ‖v‖
  · have A := (B.rim v near hv).2
    by_cases z : smoothMaxWeight ε u (W v) = 0
    · rw [z, zero_mul, zero_add, sub_zero, one_mul]
      exact mul_pos hρ A
    · have p1 : 0 < smoothMaxWeight ε u (W v) * P :=
        mul_pos (lt_of_le_of_ne ω0 (Ne.symm z)) (Ppos z)
      have p2 : 0 ≤ (1 - smoothMaxWeight ε u (W v)) * (ρ * fderiv ℝ W v v) :=
        mul_nonneg (by linarith) (mul_pos hρ A).le
      linarith
  · have far : ‖v‖ ≤ R - r₂ := (not_le.mp near).le
    have deep := B.deep v far
    have low : min 1 (δ/(4*ε)) ≤ smoothMaxWeight ε u (W v) := by
      have := smoothMaxWeight_lower (u := u) (w := W v) (κ := δ/2) hε (by linarith [B.hδ])
        (by linarith)
      have e : δ/2/(2*ε) = δ/(4*ε) := by
        field_simp
        ring
      rwa [e] at this
    have ne : smoothMaxWeight ε u (W v) ≠ 0 := (lt_of_lt_of_le hω₀ low).ne'
    have Pp := Ppos ne
    by_cases zone : -η ≤ W v
    · have A := (B.zone v (by linarith [B.hr₂]) zone).2
      have h1 : min 1 (δ/(4*ε)) * P ≤ smoothMaxWeight ε u (W v) * P :=
        mul_le_mul_of_nonneg_right low Pp.le
      have a1 : -(ρ * M) ≤ ρ * fderiv ℝ W v v := by nlinarith [abs_le.mp A]
      have a2 : (1 - smoothMaxWeight ε u (W v)) * (-(ρ * M)) ≤
          (1 - smoothMaxWeight ε u (W v)) * (ρ * fderiv ℝ W v v) :=
        mul_le_mul_of_nonneg_left a1 (by linarith)
      have a3 : -(ρ * M) ≤ (1 - smoothMaxWeight ε u (W v)) * (-(ρ * M)) := by
        nlinarith [mul_nonneg hρ.le B.hM, mul_nonneg ω0 (mul_nonneg hρ.le B.hM)]
      linarith [hP ne]
    · have big : W v + ε < u :=
        lt_of_add_lt_smoothMax hε (by linarith [not_le.mp zone])
      rw [smoothMaxWeight_of_le hε big.le, one_mul, sub_self, zero_mul, add_zero]
      exact Pp

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.smoothMax_lt_left,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.smoothMax_neg_of_lt,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.add_le_zero_of_smoothMax_zero_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.smoothMaxWeight_lower,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_pos_lower_bound,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffAt_profile,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasDerivAt_profile,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.wall_sphere_eq_zero,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.wall_neg,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.wall_radial_pos,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_wallBounds,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.WallBounds.smooth_or_far,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.WallBounds.derivative_pos] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
