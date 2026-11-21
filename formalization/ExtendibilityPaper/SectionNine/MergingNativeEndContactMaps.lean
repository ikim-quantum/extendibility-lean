import ExtendibilityPaper.SectionNine.MergingNativeContactChart

/-!
# Three explicit maps of a Euclidean space

Maps used to place an end of the bridge outside the unit ball. `q` is a
unit vector.

* `poleScale q M y = q + M ⟪q,y⟫ • (y - q)`: scaling about the pole `q` by a
  factor depending on the height `⟪q,y⟫`. The new height is
  `1 - M σ (1 - σ)`. It is injective when `M > 0` and the new height is
  strictly increasing, and its differential is injective when
  `M σ - M' σ (1 - σ) ≠ 0`. With `M ≤ 1` it maps the open unit ball into
  itself; with `M ≥ 1` only points of the closed unit ball go to the closed
  unit ball.
* `radialScale w x = w (‖x‖²) • x`: injective with injective differential
  for `w > 0` monotone.
* `sphereInv x = ‖x‖⁻² • x`: the inversion in the unit sphere.

`injective_fderiv_comp`: the chain rule for injective differentials.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem injective_fderiv_comp {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Y → Z} {h : Z → W} {x : Y} (dh : DifferentiableAt ℝ h (f x))
    (df : DifferentiableAt ℝ f x) (ih : Injective (fderiv ℝ h (f x)))
    (i_f : Injective (fderiv ℝ f x)) : Injective (fderiv ℝ (h ∘ f) x) := by
  rw [fderiv_comp x dh df,ContinuousLinearMap.coe_comp]
  exact ih.comp i_f

/-! ### Scaling about the pole -/

/-- Scaling about the pole `q` by a factor depending on the height. -/
def poleScale (q : X) (M : ℝ → ℝ) (y : X) : X := q + M ⟪q,y⟫_ℝ • (y - q)

variable {q : X} {M : ℝ → ℝ}

theorem inner_poleScale (hq : ‖q‖ = 1) (y : X) :
    ⟪q,poleScale q M y⟫_ℝ = 1 - M ⟪q,y⟫_ℝ * (1 - ⟪q,y⟫_ℝ) := by
  unfold poleScale
  rw [inner_add_right,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,hq]
  ring

theorem poleScale_of_one {y : X} (h : M ⟪q,y⟫_ℝ = 1) : poleScale q M y = y := by
  unfold poleScale
  rw [h,one_smul]
  abel

theorem contDiff_poleScale (hM : ContDiff ℝ ∞ M) : ContDiff ℝ ∞ (poleScale q M) :=
  contDiff_const.add ((hM.comp (contDiff_const.inner ℝ contDiff_id)).smul
    (contDiff_id.sub contDiff_const))

theorem poleScale_injective (hq : ‖q‖ = 1) (pos : ∀ σ, 0 < M σ)
    (mono : StrictMono (fun σ => 1 - M σ * (1 - σ))) : Injective (poleScale q M) := by
  intro y y' h
  have heights := congrArg (fun z => ⟪q,z⟫_ℝ) h
  change ⟪q,poleScale q M y⟫_ℝ = ⟪q,poleScale q M y'⟫_ℝ at heights
  rw [inner_poleScale hq,inner_poleScale hq] at heights
  have same : ⟪q,y⟫_ℝ = ⟪q,y'⟫_ℝ := mono.injective heights
  unfold poleScale at h
  rw [same] at h
  have h2 := smul_right_injective X (pos ⟪q,y'⟫_ℝ).ne' (add_left_cancel h)
  exact sub_left_injective h2

theorem hasFDerivAt_poleScale {y : X} {M' : ℝ} (hM : HasDerivAt M M' ⟪q,y⟫_ℝ) :
    HasFDerivAt (poleScale q M) (M ⟪q,y⟫_ℝ • ContinuousLinearMap.id ℝ X +
      (M' • innerSL ℝ q).smulRight (y - q)) y := by
  have hin : HasFDerivAt (fun y : X => ⟪q,y⟫_ℝ) (innerSL ℝ q) y := (innerSL ℝ q).hasFDerivAt
  have hc : HasFDerivAt (fun y : X => M ⟪q,y⟫_ℝ) (M' • innerSL ℝ q) y :=
    hM.comp_hasFDerivAt y hin
  have hf : HasFDerivAt (fun y : X => y - q) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const q
  exact (hc.smul hf).const_add q

theorem poleScale_fderiv_injective (hq : ‖q‖ = 1) {y : X} {M' : ℝ}
    (hM : HasDerivAt M M' ⟪q,y⟫_ℝ) (pos : 0 < M ⟪q,y⟫_ℝ)
    (ne : M ⟪q,y⟫_ℝ - M' * (1 - ⟪q,y⟫_ℝ) ≠ 0) : Injective (fderiv ℝ (poleScale q M) y) := by
  rw [(hasFDerivAt_poleScale hM).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' : M ⟪q,y⟫_ℝ • v + (M' * ⟪q,v⟫_ℝ) • (y - q) = 0 := by
    simpa using hv
  have pair := congrArg (fun z => ⟪q,z⟫_ℝ) hv'
  simp only [inner_add_right,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
    hq,inner_zero_right] at pair
  have factor : ⟪q,v⟫_ℝ * (M ⟪q,y⟫_ℝ - M' * (1 - ⟪q,y⟫_ℝ)) = 0 := by
    rw [← pair]
    ring
  have zero : ⟪q,v⟫_ℝ = 0 := (mul_eq_zero.mp factor).resolve_right ne
  rw [zero,mul_zero,zero_smul,add_zero] at hv'
  exact (smul_eq_zero.mp hv').resolve_left pos.ne'

theorem norm_poleScale_lt (hq : ‖q‖ = 1) {y : X} (h0 : 0 < M ⟪q,y⟫_ℝ) (h1 : M ⟪q,y⟫_ℝ ≤ 1)
    (hy : ‖y‖ < 1) : ‖poleScale q M y‖ < 1 := by
  have eq : poleScale q M y = (1 - M ⟪q,y⟫_ℝ) • q + M ⟪q,y⟫_ℝ • y := by
    unfold poleScale
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,hq,Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg h0.le]
  nlinarith

theorem norm_le_of_norm_poleScale_le (hq : ‖q‖ = 1) {y : X} (h1 : 1 ≤ M ⟪q,y⟫_ℝ)
    (h : ‖poleScale q M y‖ ≤ 1) : ‖y‖ ≤ 1 := by
  have pos : 0 < M ⟪q,y⟫_ℝ := by linarith
  have eq : y = (1 - (M ⟪q,y⟫_ℝ)⁻¹) • q + (M ⟪q,y⟫_ℝ)⁻¹ • poleScale q M y := by
    unfold poleScale
    rw [smul_add,smul_smul,inv_mul_cancel₀ pos.ne',one_smul,sub_smul,one_smul]
    abel
  have inv_le : (M ⟪q,y⟫_ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have inv_pos : 0 < (M ⟪q,y⟫_ℝ)⁻¹ := inv_pos.mpr pos
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hq,Real.norm_of_nonneg (by linarith),Real.norm_of_nonneg inv_pos.le]
  nlinarith

/-! ### Radial rescaling -/

/-- Rescaling by a factor depending on the squared norm. -/
def radialScale (w : ℝ → ℝ) (x : X) : X := w (‖x‖^2) • x

variable {w : ℝ → ℝ}

theorem contDiff_radialScale (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (radialScale (X := X) w) :=
  (hw.comp (contDiff_norm_sq ℝ)).smul contDiff_id

theorem norm_radialScale (x : X) (pos : 0 ≤ w (‖x‖^2)) :
    ‖radialScale w x‖ = w (‖x‖^2) * ‖x‖ := by
  unfold radialScale
  rw [norm_smul,Real.norm_of_nonneg pos]

theorem radialScale_of_one {x : X} (h : w (‖x‖^2) = 1) : radialScale w x = x := by
  unfold radialScale
  rw [h,one_smul]

theorem radialScale_injective (pos : ∀ t, 0 < w t) (mono : Monotone w) :
    Injective (radialScale (X := X) w) := by
  have strict : ∀ r r' : ℝ, 0 ≤ r → r < r' → w (r^2) * r < w (r'^2) * r' := by
    intro r r' hr lt
    have le : w (r^2) ≤ w (r'^2) := mono (by nlinarith)
    have p := pos (r'^2)
    nlinarith [pos (r^2)]
  intro x x' h
  have norms : w (‖x‖^2) * ‖x‖ = w (‖x'‖^2) * ‖x'‖ := by
    rw [← norm_radialScale x (pos _).le,← norm_radialScale x' (pos _).le,h]
  have same : ‖x‖ = ‖x'‖ := by
    rcases lt_trichotomy ‖x‖ ‖x'‖ with lt|eq|gt
    · exact (ne_of_lt (strict _ _ (norm_nonneg x) lt) norms).elim
    · exact eq
    · exact (ne_of_gt (strict _ _ (norm_nonneg x') gt) norms).elim
  unfold radialScale at h
  rw [same] at h
  exact smul_right_injective X (pos _).ne' h

theorem radialScale_fderiv_injective {x : X} {w' : ℝ} (hw : HasDerivAt w w' (‖x‖^2))
    (pos : 0 < w (‖x‖^2)) (nonneg : 0 ≤ w') : Injective (fderiv ℝ (radialScale w) x) := by
  have hsq : HasFDerivAt (fun x : X => ‖x‖^2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hc : HasFDerivAt (fun x : X => w (‖x‖^2)) (w' • (2 • innerSL ℝ x)) x :=
    hw.comp_hasFDerivAt x hsq
  have hd : HasFDerivAt (radialScale w) (w (‖x‖^2) • ContinuousLinearMap.id ℝ X +
      (w' • (2 • innerSL ℝ x)).smulRight x) x := hc.smul (hasFDerivAt_id x)
  rw [hd.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' : w (‖x‖^2) • v + (w' * (2 * ⟪x,v⟫_ℝ)) • x = 0 := by
    simpa using hv
  have pair := congrArg (fun z => ⟪x,z⟫_ℝ) hv'
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    inner_zero_right] at pair
  have factor : ⟪x,v⟫_ℝ * (w (‖x‖^2) + 2 * w' * ‖x‖^2) = 0 := by
    rw [← pair]
    ring
  have big : 0 < w (‖x‖^2) + 2 * w' * ‖x‖^2 := by positivity
  have zero : ⟪x,v⟫_ℝ = 0 := (mul_eq_zero.mp factor).resolve_right big.ne'
  rw [zero,mul_zero,mul_zero,zero_smul,add_zero] at hv'
  exact (smul_eq_zero.mp hv').resolve_left pos.ne'

/-! ### Inversion in the unit sphere -/

/-- The inversion in the unit sphere. -/
def sphereInv (x : X) : X := (‖x‖^2)⁻¹ • x

theorem norm_sphereInv (x : X) : ‖sphereInv x‖ = ‖x‖⁻¹ := by
  unfold sphereInv
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h : ‖x‖ = 0
  · rw [h]
    simp
  · field_simp

theorem sphereInv_ne_zero {x : X} (hx : x ≠ 0) : sphereInv x ≠ 0 := by
  intro h
  have := norm_sphereInv x
  rw [h,norm_zero] at this
  exact (inv_ne_zero (norm_ne_zero_iff.mpr hx)) this.symm

theorem sphereInv_sphereInv {x : X} (hx : x ≠ 0) : sphereInv (sphereInv x) = x := by
  have n : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have e : sphereInv (sphereInv x) = (‖sphereInv x‖^2)⁻¹ • sphereInv x := rfl
  rw [e,norm_sphereInv]
  unfold sphereInv
  rw [smul_smul]
  have one : (‖x‖⁻¹^2)⁻¹ * (‖x‖^2)⁻¹ = 1 := by
    field_simp
  rw [one,one_smul]

theorem sphereInv_of_norm_one {x : X} (h : ‖x‖ = 1) : sphereInv x = x := by
  unfold sphereInv
  rw [h]
  simp

theorem inner_sphereInv (p x : X) : ⟪p,sphereInv x⟫_ℝ = ⟪p,x⟫_ℝ / ‖x‖^2 := by
  unfold sphereInv
  rw [real_inner_smul_right]
  field_simp

theorem contDiffAt_sphereInv {x : X} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (sphereInv (X := X)) x := by
  have n : ‖x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv n).smul contDiffAt_id

theorem sphereInv_fderiv_injective {x : X} (hx : x ≠ 0) :
    Injective (fderiv ℝ (sphereInv (X := X)) x) := by
  apply injective_fderiv_of_leftInverse (g := sphereInv)
    ((contDiffAt_sphereInv hx).differentiableAt (by simp))
    ((contDiffAt_sphereInv (sphereInv_ne_zero hx)).differentiableAt (by simp))
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz
  exact sphereInv_sphereInv hz

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.injective_fderiv_comp,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.poleScale_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.poleScale_fderiv_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.norm_poleScale_lt,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.norm_le_of_norm_poleScale_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.radialScale_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.radialScale_fderiv_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereInv_sphereInv,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereInv_fderiv_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereInv_fderiv_injective
