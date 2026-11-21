import ExtendibilityPaper.SectionNine.BridgeCapRimExtensionWeights
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! One-sided smooth extension across a flat face. A map which is smooth on a
closed half-space, in the sense of derivatives within the half-space, and
supported in a slab is the restriction of a smooth map on the whole space.
The exterior values are a weighted series of dilated reflections. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.RimExtension

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ)

private theorem height_isLinear : IsLinearMap ℝ ℓ := ⟨map_add ℓ, map_smul ℓ⟩

private theorem isOpen_upper : IsOpen {y : E | 0 < ℓ y} := isOpen_lt continuous_const ℓ.continuous

private theorem isOpen_below : IsOpen {y : E | ℓ y < 0} := isOpen_lt ℓ.continuous continuous_const

private theorem below_subset_lower : {y : E | ℓ y < 0} ⊆ {y | ℓ y ≤ 0} :=
  fun y (hy : ℓ y < 0) => (hy.le : ℓ y ≤ 0)

private theorem uniqueDiffOn_lower {n : E} (hn : ℓ n = 1) : UniqueDiffOn ℝ {y : E | ℓ y ≤ 0} := by
  apply uniqueDiffOn_convex (convex_halfSpace_le (height_isLinear ℓ) 0)
  have mem : -n ∈ {y : E | ℓ y < 0} := by
    change ℓ (-n) < 0
    rw [map_neg, hn]
    norm_num
  exact ⟨-n, mem_interior.mpr ⟨{y | ℓ y < 0}, below_subset_lower ℓ, isOpen_below ℓ, mem⟩⟩

section Glue
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The inner map on the closed lower half-space and the outer map above it. -/
private def glue (f G : E → F) (y : E) : F := if ℓ y ≤ 0 then f y else G y

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem glue_of_le {f G : E → F} {y : E} (h : ℓ y ≤ 0) : glue ℓ f G y = f y := by
  simp [glue, h]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem glue_of_pos {f G : E → F} {y : E} (h : 0 < ℓ y) : glue ℓ f G y = G y := by
  simp [glue, not_le.mpr h]

/-- Every derivative of the outer map converges at the face to the
corresponding derivative of the inner map within the lower half-space. -/
private structure Matched (f G : E → F) : Prop where
  inner : ContDiffOn ℝ ∞ f {y | ℓ y ≤ 0}
  outer : ContDiffOn ℝ ∞ G {y | 0 < ℓ y}
  limit : ∀ (j : ℕ) (y : E), ℓ y = 0 → Tendsto (iteratedFDeriv ℝ j G) (𝓝[{y | 0 < ℓ y}] y)
    (𝓝 (iteratedFDerivWithin ℝ j f {y | ℓ y ≤ 0} y))

private theorem curry_one (G : E → F) (w : E) :
    continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 G w) = fderiv ℝ G w := by
  ext v
  simp

private theorem curry_one_within (f : E → F) {s : Set E} {y : E} (h : UniqueDiffWithinAt ℝ s y) :
    continuousMultilinearCurryFin1 ℝ E F (iteratedFDerivWithin ℝ 1 f s y) = fderivWithin ℝ f s y := by
  ext v
  simp [iteratedFDerivWithin_one_apply h]

private theorem hasFDerivAt_glue {n : E} (hn : ℓ n = 1) {f G : E → F} (M : Matched ℓ f G) (y : E) :
    HasFDerivAt (glue ℓ f G) (glue ℓ (fderivWithin ℝ f {y | ℓ y ≤ 0}) (fderiv ℝ G) y) y := by
  have uH := uniqueDiffOn_lower ℓ hn
  have openS := isOpen_upper ℓ
  have dIn (z : E) (hz : ℓ z ≤ 0) : HasFDerivWithinAt (glue ℓ f G)
      (fderivWithin ℝ f {y | ℓ y ≤ 0} z) {y | ℓ y ≤ 0} z :=
    ((M.inner z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.congr
      (fun w hw => glue_of_le ℓ hw) (glue_of_le ℓ hz)
  have dOut (z : E) (hz : 0 < ℓ z) : HasFDerivAt (glue ℓ f G) (fderiv ℝ G z) z := by
    have hd : DifferentiableAt ℝ G z :=
      ((M.outer z hz).contDiffAt (openS.mem_nhds hz)).differentiableAt (by simp)
    refine hd.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [openS.mem_nhds hz] with w hw using glue_of_pos ℓ hw
  rcases lt_trichotomy (ℓ y) 0 with h | h | h
  · rw [glue_of_le ℓ h.le]
    exact (dIn y h.le).hasFDerivAt
      (Filter.mem_of_superset ((isOpen_below ℓ).mem_nhds h) (below_subset_lower ℓ))
  · rw [glue_of_le ℓ h.le]
    have cl : HasFDerivWithinAt (glue ℓ f G) (fderivWithin ℝ f {y | ℓ y ≤ 0} y)
        (closure {y | 0 < ℓ y}) y := by
      apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      · exact fun z hz => (dOut z hz).differentiableAt.differentiableWithinAt
      · exact convex_halfSpace_gt (height_isLinear ℓ) 0
      · exact openS
      · intro z hz
        have hz' : 0 ≤ ℓ z :=
          closure_minimal (s := {y : E | 0 < ℓ y}) (t := {y : E | 0 ≤ ℓ y})
            (fun w (hw : 0 < ℓ w) => (hw.le : 0 ≤ ℓ w))
            (isClosed_le continuous_const ℓ.continuous) hz
        rcases hz'.lt_or_eq with p | p
        · exact (dOut z p).continuousAt.continuousWithinAt
        · have t := ((continuous_eval_const (0 : Fin 0 → E)).tendsto _).comp (M.limit 0 z p.symm)
          simp only [Function.comp_def, iteratedFDeriv_zero_apply, iteratedFDerivWithin_zero_apply] at t
          change Tendsto (glue ℓ f G) _ (𝓝 (glue ℓ f G z))
          rw [glue_of_le ℓ p.symm.le]
          exact t.congr' (eventually_nhdsWithin_of_forall fun w hw => (glue_of_pos ℓ hw).symm)
      · have t := ((continuousMultilinearCurryFin1 ℝ E F).continuous.tendsto _).comp (M.limit 1 y h)
        rw [curry_one_within f (uH y h.le)] at t
        refine t.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
        rw [Function.comp_apply, curry_one]
        exact (dOut w hw).fderiv.symm
    have un := (dIn y h.le).union cl
    have cover : {y : E | ℓ y ≤ 0} ∪ closure {y | 0 < ℓ y} = univ := by
      refine eq_univ_of_forall fun w => ?_
      rcases le_or_gt (ℓ w) 0 with q | q
      · exact mem_union_left _ q
      · exact mem_union_right _ (subset_closure q)
    rw [cover] at un
    exact hasFDerivWithinAt_univ.mp un
  · rw [glue_of_pos ℓ h]
    exact dOut y h

private theorem Matched.deriv {n : E} (hn : ℓ n = 1) {f G : E → F} (M : Matched ℓ f G) :
    Matched ℓ (fderivWithin ℝ f {y | ℓ y ≤ 0}) (fderiv ℝ G) where
  inner := M.inner.fderivWithin (uniqueDiffOn_lower ℓ hn) (by simp)
  outer := M.outer.fderiv_of_isOpen (isOpen_upper ℓ) (by simp)
  limit := by
    intro j y hy
    have t := ((continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.tendsto _).comp
      (M.limit (j+1) y hy)
    rw [iteratedFDerivWithin_succ_eq_comp_right (uniqueDiffOn_lower ℓ hn) hy.le] at t
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at t
    refine t.congr' (Eventually.of_forall fun w => ?_)
    rw [Function.comp_apply, iteratedFDeriv_succ_eq_comp_right]
    simp

private theorem contDiff_glue {n : E} (hn : ℓ n = 1) (N : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f G : E → F},
      Matched ℓ f G → ContDiff ℝ N (glue ℓ f G) := by
  induction N with
  | zero =>
    intro F _ _ f G M
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_glue ℓ hn M y).continuousAt
  | succ N ih =>
    intro F _ _ f G M
    have d := hasFDerivAt_glue ℓ hn M
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_fderiv.mpr ⟨fun y => (d y).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (glue ℓ f G) = glue ℓ (fderivWithin ℝ f {y | ℓ y ≤ 0}) (fderiv ℝ G) from
      funext fun y => (d y).fderiv]
    exact ih (M.deriv ℓ hn)

end Glue

section Series
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : E)

/-- The dilated reflection `y ↦ y - (1 + c) ℓ(y) n` across the face. -/
private def refl (c : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 + c) • ℓ.smulRight n

private theorem refl_apply (c : ℝ) (y : E) : refl ℓ n c y = y - ((1 + c) * ℓ y) • n := by
  simp [refl, mul_smul]

private theorem height_refl (hn : ℓ n = 1) (c : ℝ) (y : E) : ℓ (refl ℓ n c y) = -(c * ℓ y) := by
  rw [refl_apply]
  simp [hn]
  ring

private theorem refl_fixed (c : ℝ) {y : E} (hy : ℓ y = 0) : refl ℓ n c y = y := by
  simp [refl_apply, hy]

private theorem norm_refl_le {c : ℝ} (hc : 1 ≤ c) : ‖refl ℓ n c‖ ≤ (1 + 2 * (‖ℓ‖ * ‖n‖)) * c := by
  have L : 0 ≤ ‖ℓ‖ * ‖n‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖refl ℓ n c‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖(1 + c) • ℓ.smulRight n‖ := norm_sub_le _ _
    _ ≤ 1 + (1 + c) * (‖ℓ‖ * ‖n‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), ContinuousLinearMap.norm_smulRight_apply]
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) L]

/-- The moment identities recover a multilinear map from its dilated reflections. -/
private theorem hasSum_reflected {a : ℕ → ℝ}
    (amom : ∀ m : ℕ, HasSum (fun k => a k * (-(8:ℝ)^k)^m) 1) {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) (v : Fin j → E) :
    HasSum (fun k => a k • M (fun i => refl ℓ n (8^k) (v i))) (M v) := by
  classical
  let q (i : Fin j) : E := ℓ (v i) • n
  let p (i : Fin j) : E := v i - ℓ (v i) • n
  have expand (k : ℕ) : a k • M (fun i => refl ℓ n (8^k) (v i)) =
      ∑ s : Finset (Fin j), (a k * (-(8:ℝ)^k)^s.card) • M (s.piecewise q p) := by
    have e1 : (fun i => refl ℓ n (8^k) (v i)) = (fun i => (-(8:ℝ)^k) • q i) + p := by
      funext i
      simp only [Pi.add_apply, refl_apply, q, p]
      module
    rw [e1, M.map_add_univ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : s.piecewise (fun i => (-(8:ℝ)^k) • q i) p =
        s.piecewise (fun i => (-(8:ℝ)^k) • (s.piecewise q p) i) (s.piecewise q p) := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [e2, M.map_piecewise_smul, Finset.prod_const, smul_smul]
  simp only [expand]
  have total : M v = ∑ s : Finset (Fin j), (1:ℝ) • M (s.piecewise q p) := by
    simp only [one_smul]
    rw [← M.map_add_univ]
    congr 1
    funext i
    simp [q, p]
  rw [total]
  exact hasSum_sum (fun s _ => (amom s.card).smul_const _)

variable [CompleteSpace F]

/-- A smooth map on a closed half-space, with bounded derivatives and vanishing
below a slab, is the restriction of a smooth map on the whole space. -/
theorem exists_contDiff_extension_halfspace (hn : ℓ n = 1) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f {y | ℓ y ≤ 0})
    (bdd : ∀ j : ℕ, ∃ C, ∀ y, ℓ y ≤ 0 → ‖iteratedFDerivWithin ℝ j f {y | ℓ y ≤ 0} y‖ ≤ C)
    {ρ : ℝ} (slab : ∀ y, ℓ y ≤ -ρ → f y = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ y, ℓ y ≤ 0 → g y = f y := by
  obtain ⟨a, asum, amom⟩ := exists_reflection_weights
  let R (k : ℕ) : E →L[ℝ] E := refl ℓ n (8^k)
  let D (j : ℕ) (y : E) := iteratedFDerivWithin ℝ j f {y | ℓ y ≤ 0} y
  let T (j k : ℕ) (y : E) : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
    a k • (D j (R k y)).compContinuousLinearMap (fun _ => R k)
  let G (y : E) : F := ∑' k, a k • f (R k y)
  have uH := uniqueDiffOn_lower ℓ hn
  have openS := isOpen_upper ℓ
  have openI := isOpen_below ℓ
  have p8 (k : ℕ) : (0:ℝ) < 8^k := by positivity
  have RS (k : ℕ) {y : E} (hy : 0 < ℓ y) : ℓ (R k y) < 0 := by
    rw [height_refl ℓ n hn]
    exact neg_neg_of_pos (mul_pos (p8 k) hy)
  have Dzero (j : ℕ) (z : E) (hz : ℓ z < -ρ) : D j z = 0 := by
    have ev : f =ᶠ[𝓝[{y | ℓ y ≤ 0}] z] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt ℓ.continuous continuous_const).mem_nhds hz)] with w hw using slab w (le_of_lt hw)
    change iteratedFDerivWithin ℝ j f {y | ℓ y ≤ 0} z = 0
    rw [ev.iteratedFDerivWithin_eq (slab z hz.le), iteratedFDerivWithin_fun_zero, Pi.zero_apply]
  have cut (y : E) (hy : 0 < ℓ y) : ∃ K : ℕ, ∃ O : Set E, IsOpen O ∧ y ∈ O ∧
      ∀ w ∈ O, ∀ k, K ≤ k → ℓ (R k w) < -ρ := by
    have hε : 0 < ℓ y / 2 := half_pos hy
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (ρ / (ℓ y / 2)) (by norm_num : (1:ℝ) < 8)
    refine ⟨K, {w | ℓ y / 2 < ℓ w}, isOpen_lt continuous_const ℓ.continuous, half_lt_self hy, ?_⟩
    intro w hw k hk
    rw [height_refl ℓ n hn]
    have h8 : (8:ℝ)^K ≤ 8^k := pow_le_pow_right₀ (by norm_num) hk
    have h1 : ρ < 8^K * (ℓ y / 2) := (div_lt_iff₀ hε).mp hK
    have h2 := mul_le_mul_of_nonneg_right h8 hε.le
    have h3 := mul_lt_mul_of_pos_left (show ℓ y / 2 < ℓ w from hw) (p8 k)
    linarith
  have comp (k : ℕ) : ContDiffOn ℝ ∞ (f ∘ R k) {y | 0 < ℓ y} :=
    hf.comp (R k).contDiff.contDiffOn (fun y (hy : 0 < ℓ y) => ((RS k hy).le : ℓ (R k y) ≤ 0))
  have compAt (k : ℕ) {y : E} (hy : 0 < ℓ y) (j : ℕ) : ContDiffAt ℝ j (f ∘ R k) y :=
    ((comp k y hy).contDiffAt (openS.mem_nhds hy)).of_le (mod_cast le_top)
  have compD (j k : ℕ) {y : E} (hy : 0 < ℓ y) : iteratedFDeriv ℝ j (f ∘ R k) y =
      (D j (R k y)).compContinuousLinearMap (fun _ => R k) := by
    have pre : IsOpen (R k ⁻¹' {y | ℓ y < 0}) := openI.preimage (R k).continuous
    have h1 := (R k).iteratedFDerivWithin_comp_right (s := {y | ℓ y < 0})
      (hf.mono (below_subset_lower ℓ)) openI.uniqueDiffOn pre.uniqueDiffOn (x := y) (RS k hy)
      (i := j) (mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j pre (RS k hy)] at h1
    rw [h1, iteratedFDerivWithin_subset (below_subset_lower ℓ) openI.uniqueDiffOn uH
      (hf.of_le (mod_cast le_top)) (RS k hy)]
  have Gfin {K : ℕ} {w : E} (hw : ∀ k, K ≤ k → ℓ (R k w) < -ρ) :
      G w = ∑ k ∈ Finset.range K, (a k • (f ∘ R k)) w := by
    refine tsum_eq_sum (fun k hk => ?_)
    rw [slab _ (hw k (not_lt.mp (fun h => hk (Finset.mem_range.mpr h)))).le, smul_zero]
  have Gsmooth : ContDiffOn ℝ ∞ G {y | 0 < ℓ y} := by
    intro y hy
    obtain ⟨K, O, oO, yO, hO⟩ := cut y hy
    have fin : ContDiffOn ℝ ∞ (fun w => ∑ k ∈ Finset.range K, (a k • (f ∘ R k)) w) {y | 0 < ℓ y} :=
      ContDiffOn.sum (fun k _ => (comp k).const_smul (a k))
    refine (((fin y hy).contDiffAt (openS.mem_nhds hy)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [oO.mem_nhds yO] with w hw using Gfin (hO w hw)
  have Gderiv (j : ℕ) {y : E} (hy : 0 < ℓ y) : iteratedFDeriv ℝ j G y = ∑' k, T j k y := by
    obtain ⟨K, O, oO, yO, hO⟩ := cut y hy
    have ev : G =ᶠ[𝓝 y] fun w => ∑ k ∈ Finset.range K, (a k • (f ∘ R k)) w := by
      filter_upwards [oO.mem_nhds yO] with w hw using Gfin (hO w hw)
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_sum_apply
      (f := fun k => a k • (f ∘ R k)) (fun k _ => (compAt k hy j).const_smul (a k))]
    rw [tsum_eq_sum (s := Finset.range K) (fun k hk => by
      change a k • (D j (R k y)).compContinuousLinearMap (fun _ => R k) = 0
      rw [Dzero j _ (hO y yO k (not_lt.mp (fun h => hk (Finset.mem_range.mpr h))))]
      refine smul_eq_zero.mpr (Or.inr ?_)
      ext v
      rfl)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedFDeriv_const_smul_apply (compAt k hy j), compD j k hy]
  have bound (j : ℕ) : ∃ B : ℕ → ℝ, Summable B ∧ ∀ k y, 0 ≤ ℓ y → ‖T j k y‖ ≤ B k := by
    obtain ⟨C, hC⟩ := bdd j
    refine ⟨fun k => (C * (1 + 2 * (‖ℓ‖ * ‖n‖))^j) * (|a k| * ((8:ℝ)^k)^j), (asum j).mul_left _,
      fun k y hy => ?_⟩
    have hR : ℓ (R k y) ≤ 0 := by
      rw [height_refl ℓ n hn]
      exact neg_nonpos.mpr (mul_nonneg (p8 k).le hy)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hR)
    calc ‖T j k y‖ = |a k| * ‖(D j (R k y)).compContinuousLinearMap fun _ => R k‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |a k| * (‖D j (R k y)‖ * ∏ _i : Fin j, ‖R k‖) := by
          gcongr
          exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ |a k| * (C * ((1 + 2 * (‖ℓ‖ * ‖n‖)) * 8^k)^j) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          gcongr
          · exact hC _ hR
          · exact norm_refl_le ℓ n (one_le_pow₀ (by norm_num))
      _ = _ := by rw [mul_pow]; ring
  have lim (j : ℕ) (y0 : E) (h0 : ℓ y0 = 0) : Tendsto (fun y => ∑' k, T j k y)
      (𝓝[{y | 0 < ℓ y}] y0) (𝓝 (∑' k, T j k y0)) := by
    obtain ⟨B, sB, hB⟩ := bound j
    refine tendsto_tsum_of_dominated_convergence sB (fun k => ?_)
      (eventually_nhdsWithin_of_forall fun y (hy : 0 < ℓ y) k => hB k y hy.le)
    have cD : ContinuousOn (D j) {y | ℓ y ≤ 0} :=
      hf.continuousOn_iteratedFDerivWithin (mod_cast le_top) uH
    have hR0 : ℓ (R k y0) ≤ 0 := by rw [height_refl ℓ n hn, h0]; simp
    have c1 : ContinuousWithinAt (D j ∘ R k) {y | 0 < ℓ y} y0 :=
      (cD (R k y0) hR0).comp (R k).continuous.continuousWithinAt
        (fun y (hy : 0 < ℓ y) => ((RS k hy).le : ℓ (R k y) ≤ 0))
    exact ((ContinuousMultilinearMap.continuous_precomp (fun _ : Fin j => R k)).continuousAt
      |>.comp_continuousWithinAt c1).const_smul (a k)
  have mom (j : ℕ) (y0 : E) (h0 : ℓ y0 = 0) : ∑' k, T j k y0 = D j y0 := by
    obtain ⟨B, sB, hB⟩ := bound j
    have sT : Summable fun k => T j k y0 := Summable.of_norm_bounded sB (fun k => hB k y0 h0.ge)
    ext v
    rw [ContinuousMultilinearMap.tsum_eval sT]
    refine (HasSum.tsum_eq ?_)
    have key := hasSum_reflected ℓ n amom (D j y0) v
    have e : (fun k => (T j k y0) v) =
        fun k => a k • (D j y0) (fun i => refl ℓ n (8^k) (v i)) := by
      funext k
      change a k • (D j (refl ℓ n (8^k) y0)) (fun i => refl ℓ n (8^k) (v i)) = _
      rw [refl_fixed ℓ n _ h0]
    rw [e]
    exact key
  have M : Matched ℓ f G := by
    refine ⟨hf, Gsmooth, fun j y0 h0 => ?_⟩
    have t := lim j y0 h0
    rw [mom j y0 h0] at t
    exact t.congr' (eventually_nhdsWithin_of_forall fun y hy => (Gderiv j hy).symm)
  exact ⟨glue ℓ f G, contDiff_infty.mpr (fun N => contDiff_glue ℓ hn N M), fun y hy => glue_of_le ℓ hy⟩

/-- In finite dimensions a bounded support supplies both the derivative
bounds and the slab. -/
theorem exists_contDiff_extension_halfspace_of_support [FiniteDimensional ℝ E] (hn : ℓ n = 1)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f {y | ℓ y ≤ 0}) {r : ℝ} (supp : ∀ y, r < ‖y‖ → f y = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ y, ℓ y ≤ 0 → g y = f y := by
  refine exists_contDiff_extension_halfspace ℓ n hn hf (fun j => ?_) (ρ := ‖ℓ‖ * r + 1)
    (fun y hy => supp y ?_)
  · have cD := hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top)
      (uniqueDiffOn_lower ℓ hn)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0:E) r).inter_left
      (isClosed_le ℓ.continuous continuous_const)).exists_bound_of_continuousOn
        (cD.mono inter_subset_left)
    refine ⟨max C 0, fun y hy => ?_⟩
    by_cases hr : ‖y‖ ≤ r
    · exact (hC y ⟨hy, mem_closedBall_zero_iff.mpr hr⟩).trans (le_max_left _ _)
    · have ev : f =ᶠ[𝓝[{y | ℓ y ≤ 0}] y] fun _ => 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hr))] with w hw
          using supp w hw
      rw [ev.iteratedFDerivWithin_eq (supp y (not_le.mp hr)), iteratedFDerivWithin_fun_zero,
        Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  · by_contra h
    have h1 := ℓ.le_opNorm y
    have h2 : ‖ℓ‖ * ‖y‖ ≤ ‖ℓ‖ * r := mul_le_mul_of_nonneg_left (not_lt.mp h) (norm_nonneg _)
    rw [Real.norm_eq_abs] at h1
    have h3 := neg_abs_le (ℓ y)
    linarith

end Series

end ExtendibilityPaper.SectionNine.BridgeSpine.RimExtension
