import ExtendibilityPaper.SectionNine.MergingNativeSlabUnionCup
import ExtendibilityPaper.Geometry.SmoothChartStarRoundification

/-!
# The overlap of two sets in slab position is a smooth disk

Let `D₁`, `D₂` be in slab position with a profile. Their intersection is,
in the box, the nonpositive set of `F (v,t) = smoothMax ε (σ t) (W v)`,
where `σ` is `σ₁` above the level `h₀/2`, `σ₂` below `-h₀/2`, and a convex
combination in between (`exists_lens_disk` proves this inside). The
intersection is the image of a smooth disk.

The proof applies the star-shaped roundification
`SmoothChartStarRoundification.exists_round_isotopy` in the chart
`Φ ∘ lensSpread ∘ ι`, where

    lensSpread (y,u) = ((R + r₂) y / √(1 + B u² + ‖y‖²), (2h/π) arctan u)

is a diffeomorphism of `E × ℝ` onto the open box. Along a ray `s ↦ s (y,u)`
the cross-section moves radially with weight `1/(1 + B u² + ‖y‖²)` and the
height with weight `(2h/π) u/(1 + u²)`. On the zero set of `F` the weight of
the height in the differential of `F` vanishes only on the sphere, where
the radial derivative of `W` is positive; elsewhere the heights are at least
`h₀` in absolute value, and for large `B` the height term dominates
(`WallBounds.derivative_pos`). So `F` increases along the rays at its zero
set, which is the hypothesis of the roundification.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry

variable {m : ℕ}
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-! ### The spreading map -/

/-- A diffeomorphism of `E × ℝ` onto `ball 0 c₀ × (-h,h)`. -/
def lensSpread (c₀ h B : ℝ) (p : Ambient m × ℝ) : Ambient m × ℝ :=
  (c₀ • (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph (Ambient m) (Ambient m))
      ((Real.sqrt (1 + B*p.2^2))⁻¹ • p.1),2*h/Real.pi * Real.arctan p.2)

/-- The inverse of `lensSpread` on the open box. -/
def lensGather (c₀ h B : ℝ) (p : Ambient m × ℝ) : Ambient m × ℝ :=
  (Real.sqrt (1 + B*(Real.tan (Real.pi*p.2/(2*h)))^2) •
      (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph (Ambient m) (Ambient m)).symm
        (c₀⁻¹ • p.1),Real.tan (Real.pi*p.2/(2*h)))

theorem contDiff_lensSpread {c₀ h B : ℝ} (hB : 0 ≤ B) :
    ContDiff ℝ ∞ (lensSpread (m := m) c₀ h B) := by
  have pos : ∀ p : E × ℝ, 1 + B*p.2^2 ≠ 0 := fun p => by positivity
  have s1 : ContDiff ℝ ∞ fun p : E × ℝ => 1 + B*p.2^2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_snd.pow 2))
  have s2 : ContDiff ℝ ∞ fun p : E × ℝ => (Real.sqrt (1 + B*p.2^2))⁻¹ • p.1 :=
    ((s1.sqrt pos).inv (fun p => (Real.sqrt_pos.mpr (by positivity)).ne')).smul contDiff_fst
  exact ((contDiff_const (c := c₀)).smul
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp s2)).prodMk
    (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))

theorem lensSpread_mem {c₀ h B : ℝ} (hc₀ : 0 < c₀) (hh : 0 < h) (p : E × ℝ) :
    ‖(lensSpread c₀ h B p).1‖ < c₀ ∧ -h < (lensSpread c₀ h B p).2 ∧
      (lensSpread c₀ h B p).2 < h := by
  have inBall : (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E)
      ((Real.sqrt (1 + B*p.2^2))⁻¹ • p.1) ∈ ball (0 : E) 1 := by
    rw [← OpenPartialHomeomorph.univUnitBall_target]
    exact OpenPartialHomeomorph.map_source _
      (by rw [OpenPartialHomeomorph.univUnitBall_source]; trivial)
  have k : (0:ℝ) < 2*h/Real.pi := by positivity
  have e : 2*h/Real.pi*(Real.pi/2) = h := by
    have := Real.pi_ne_zero
    field_simp
  refine ⟨?_,?_,?_⟩
  · change ‖c₀ • (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E)
      ((Real.sqrt (1 + B*p.2^2))⁻¹ • p.1)‖ < c₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc₀]
    have := mem_ball_zero_iff.mp inBall
    nlinarith
  · have := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan p.2) k
    rw [mul_neg, e] at this
    exact this
  · have := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two p.2) k
    rw [e] at this
    exact this

theorem lensSpread_zero {c₀ h B : ℝ} : lensSpread (m := m) c₀ h B 0 = 0 := by
  refine Prod.ext ?_ ?_
  · change c₀ • (Real.sqrt (1 + ‖(Real.sqrt (1 + B*(0:ℝ)^2))⁻¹ • (0 : E)‖^2))⁻¹ •
      ((Real.sqrt (1 + B*(0:ℝ)^2))⁻¹ • (0 : E)) = 0
    rw [smul_zero, smul_zero, smul_zero]
  · change 2*h/Real.pi * Real.arctan 0 = 0
    rw [Real.arctan_zero, mul_zero]

theorem lensGather_spread {c₀ h B : ℝ} (hc₀ : 0 < c₀) (hh : 0 < h) (hB : 0 ≤ B) (p : E × ℝ) :
    lensGather c₀ h B (lensSpread c₀ h B p) = p := by
  obtain ⟨y,u⟩ := p
  have targ : Real.pi*(2*h/Real.pi*Real.arctan u)/(2*h) = Real.arctan u := by
    have := Real.pi_ne_zero
    have := hh.ne'
    field_simp
  have sq : Real.sqrt (1 + B*u^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [lensGather, lensSpread]
  rw [targ, Real.tan_arctan, inv_smul_smul₀ hc₀.ne',
    OpenPartialHomeomorph.left_inv _
      (by rw [OpenPartialHomeomorph.univUnitBall_source]; trivial),
    smul_inv_smul₀ sq]

theorem angle_mem {h t : ℝ} (hh : 0 < h) (ht₁ : -h < t) (ht₂ : t < h) :
    -(Real.pi/2) < Real.pi*t/(2*h) ∧ Real.pi*t/(2*h) < Real.pi/2 := by
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left ht₁ Real.pi_pos]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left ht₂ Real.pi_pos]

theorem lensSpread_gather {c₀ h B : ℝ} (hc₀ : 0 < c₀) (hh : 0 < h) (hB : 0 ≤ B) {p : E × ℝ}
    (hv : ‖p.1‖ < c₀) (ht₁ : -h < p.2) (ht₂ : p.2 < h) :
    lensSpread c₀ h B (lensGather c₀ h B p) = p := by
  obtain ⟨v,t⟩ := p
  obtain ⟨lo,hi⟩ := angle_mem hh ht₁ ht₂
  have at' : 2*h/Real.pi*(Real.pi*t/(2*h)) = t := by
    have := Real.pi_ne_zero
    have := hh.ne'
    field_simp
  have sq : Real.sqrt (1 + B*(Real.tan (Real.pi*t/(2*h)))^2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have tgt : c₀⁻¹ • v ∈
      (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E).target := by
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hc₀, inv_mul_lt_iff₀ hc₀, mul_one]
    exact hv
  simp only [lensGather, lensSpread]
  rw [Real.arctan_tan lo hi, at', inv_smul_smul₀ sq, OpenPartialHomeomorph.right_inv _ tgt,
    smul_inv_smul₀ hc₀.ne']

theorem contDiffOn_lensGather {c₀ h B : ℝ} (hc₀ : 0 < c₀) (hh : 0 < h) (hB : 0 ≤ B) :
    ContDiffOn ℝ ∞ (lensGather (m := m) c₀ h B) (ball (0 : E) c₀ ×ˢ Ioo (-h) h) := by
  rintro ⟨v,t⟩ ⟨hv,ht⟩
  obtain ⟨lo,hi⟩ := angle_mem hh ht.1 ht.2
  have cosne : Real.cos (Real.pi*t/(2*h)) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨lo,hi⟩).ne'
  have arg : ContDiffAt ℝ ∞ (fun p : E × ℝ => Real.pi*p.2/(2*h)) (v,t) :=
    (contDiffAt_const.mul contDiffAt_snd).div_const _
  have tanAt : ContDiffAt ℝ ∞ (fun p : E × ℝ => Real.tan (Real.pi*p.2/(2*h))) (v,t) :=
    ContDiffAt.comp (g := Real.tan) (f := fun p : E × ℝ => Real.pi*p.2/(2*h)) (v,t)
      (Real.contDiffAt_tan.mpr cosne) arg
  have sqAt : ContDiffAt ℝ ∞
      (fun p : E × ℝ => Real.sqrt (1 + B*(Real.tan (Real.pi*p.2/(2*h)))^2)) (v,t) :=
    (contDiffAt_const.add (contDiffAt_const.mul (tanAt.pow 2))).sqrt
      (show (1:ℝ) + B*(Real.tan (Real.pi*t/(2*h)))^2 ≠ 0 by positivity)
  have tgt : c₀⁻¹ • v ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc₀,
      inv_mul_lt_iff₀ hc₀, mul_one]
    exact mem_ball_zero_iff.mp hv
  have symAt : ContDiffAt ℝ ∞ (fun p : E × ℝ =>
      (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E).symm (c₀⁻¹ • p.1))
      (v,t) :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm).contDiffAt
      (isOpen_ball.mem_nhds tgt)).comp (v,t)
      ((contDiffAt_const (c := c₀⁻¹)).smul contDiffAt_fst)
  exact ((sqAt.smul symAt).prodMk tanAt).contDiffWithinAt

theorem lensSpread_fst {c₀ h B : ℝ} (hB : 0 ≤ B) (y : E) (u : ℝ) :
    (lensSpread c₀ h B (y,u)).1 = (c₀/Real.sqrt (1 + B*u^2 + ‖y‖^2)) • y := by
  have apos : 0 < 1 + B*u^2 := by positivity
  have sa : 0 < Real.sqrt (1 + B*u^2) := Real.sqrt_pos.mpr apos
  have n2 : ‖(Real.sqrt (1 + B*u^2))⁻¹ • y‖^2 = ‖y‖^2/(1 + B*u^2) := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos sa, mul_pow, inv_pow,
      Real.sq_sqrt apos.le]
    ring
  have key : Real.sqrt (1 + ‖y‖^2/(1 + B*u^2)) * Real.sqrt (1 + B*u^2) =
      Real.sqrt (1 + B*u^2 + ‖y‖^2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [add_mul, one_mul, div_mul_cancel₀ _ apos.ne']
  change c₀ • ((Real.sqrt (1 + ‖(Real.sqrt (1 + B*u^2))⁻¹ • y‖^2))⁻¹ •
    ((Real.sqrt (1 + B*u^2))⁻¹ • y)) = _
  rw [n2, smul_smul, smul_smul, mul_assoc, ← mul_inv, key, ← div_eq_mul_inv]

/-- The derivative of the spreading map along a ray. -/
theorem hasDerivAt_lensSpread_ray {c₀ h B : ℝ} (hB : 0 ≤ B) (p : E × ℝ) :
    HasDerivAt (fun s : ℝ => (lensSpread c₀ h B (s • p)).1)
      ((1/(1 + B*p.2^2 + ‖p.1‖^2)) • (lensSpread c₀ h B p).1) 1 ∧
    HasDerivAt (fun s : ℝ => (lensSpread c₀ h B (s • p)).2)
      (2*h/Real.pi * (p.2/(1 + p.2^2))) 1 := by
  obtain ⟨y,u⟩ := p
  constructor
  · obtain ⟨D,hD⟩ : ∃ D : ℝ, D = B*u^2 + ‖y‖^2 := ⟨_,rfl⟩
    have Dnn : 0 ≤ D := by rw [hD]; positivity
    have e1 : 1 + B*u^2 + ‖y‖^2 = 1 + D := by rw [hD]; ring
    have fe : (fun s : ℝ => (lensSpread c₀ h B (s • ((y,u) : E × ℝ))).1) =
        fun s : ℝ => (c₀*s/Real.sqrt (1 + s^2*D)) • y := by
      funext s
      have ns : ‖s • y‖^2 = s^2*‖y‖^2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hX : 1 + B*(s*u)^2 + ‖s • y‖^2 = 1 + s^2*D := by
        rw [ns, hD]
        ring
      rw [Prod.smul_mk, smul_eq_mul, lensSpread_fst hB, hX, smul_smul]
      congr 1
      ring
    have wpos : 0 < Real.sqrt (1 + D) := Real.sqrt_pos.mpr (by linarith)
    have w2 : Real.sqrt (1 + D)^2 = 1 + D := Real.sq_sqrt (by linarith)
    have inner : HasDerivAt (fun s : ℝ => 1 + s^2*D) (2*D) 1 := by
      have := ((hasDerivAt_pow 2 (1:ℝ)).mul_const D).const_add 1
      simpa using this
    have ne1 : (1:ℝ) + 1^2*D ≠ 0 := by rw [one_pow, one_mul]; linarith
    have sq' := inner.sqrt ne1
    have num : HasDerivAt (fun s : ℝ => c₀*s) c₀ 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).const_mul c₀
    have ne2 : Real.sqrt ((1:ℝ) + 1^2*D) ≠ 0 := by rw [one_pow, one_mul]; exact wpos.ne'
    have quot := (num.div sq' ne2).smul_const y
    rw [fe, lensSpread_fst hB, e1, smul_smul]
    convert quot using 1
    congr 1
    rw [one_pow, one_mul, mul_one]
    generalize Real.sqrt (1 + D) = w at wpos w2
    have hDw : D = w^2 - 1 := by linarith
    rw [hDw]
    field_simp
    ring
  · have fe : (fun s : ℝ => (lensSpread c₀ h B (s • ((y,u) : E × ℝ))).2) =
        fun s : ℝ => 2*h/Real.pi * Real.arctan (s*u) := by
      funext s
      rfl
    have lin : HasDerivAt (fun s : ℝ => s*u) u 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).mul_const u
    have atan : HasDerivAt (fun s : ℝ => 2*h/Real.pi * Real.arctan (s*u))
        (2*h/Real.pi * (1/(1 + (1*u)^2) * u)) 1 :=
      ((Real.hasDerivAt_arctan (1*u)).comp 1 lin).const_mul (2*h/Real.pi)
    rw [fe]
    refine atan.congr_deriv ?_
    rw [one_mul]
    ring

/-- The height term dominates the radial term for a large coupling
constant `B`. -/
theorem lens_weight_ineq {M κ B u₀ u n2 : ℝ} (hκ : 0 < κ) (hB : 0 < B)
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (hn : 0 ≤ n2) (hB1 : 2*M+1 ≤ κ*B*u₀^3)
    (hB2 : 2*M+1 ≤ κ*B*u₀) : 1/(1 + B*u^2 + n2) * M < κ*(u/(1 + u^2)) := by
  have upos : 0 < u := lt_of_lt_of_le hu₀ hu
  have d1 : 0 < 1 + B*u^2 + n2 := by positivity
  have d2 : 0 < 1 + u^2 := by positivity
  have e1 : (2*M+1)*u^2 ≤ κ*B*u^3 := by
    have a : κ*B*u₀ ≤ κ*B*u := mul_le_mul_of_nonneg_left hu (mul_pos hκ hB).le
    have := mul_le_mul_of_nonneg_right (hB2.trans a) (sq_nonneg u)
    nlinarith
  have e2 : 2*M+1 ≤ κ*B*u^3 := by
    have a : u₀^3 ≤ u^3 := pow_le_pow_left₀ hu₀.le hu 3
    have := mul_le_mul_of_nonneg_left a (mul_pos hκ hB).le
    linarith
  rw [one_div, inv_mul_eq_div, ← mul_div_assoc, div_lt_div_iff₀ d1 d2]
  nlinarith [mul_pos hκ upos, mul_nonneg (mul_pos hκ upos).le hn, sq_nonneg u]

/-! ### The overlap -/

/-- **The overlap of two sets in slab position with a profile is the image
of a smooth disk.** -/
theorem exists_lens_disk {D₁ D₂ : Set V} {Φ : E × ℝ → V} {R r h h₀ ε η : ℝ} {σ₁ σ₂ : ℝ → ℝ}
    {W : E → ℝ} (S : SlabPosition D₁ D₂ Φ R r h h₀)
    (Pf : SlabProfile D₁ D₂ Φ R r h ε η σ₁ σ₂ W) :
    ∃ L : SmoothDiskEmbedding (m+1), L.image = D₁ ∩ D₂ := by
  obtain ⟨Ω,openΩ,subΩ,smoothW⟩ := Pf.smoothW
  have hR := S.hR
  have hr := S.hr
  have hh₀ := S.hh₀
  have hh := S.hh
  have hε := Pf.hε
  have hη : 0 < η := by linarith [Pf.hη]
  have hh' : 0 < h := by linarith
  have contW := Pf.continuousW
  obtain ⟨r₂,δ,M,r₂r,B⟩ :=
    exists_wallBounds hR hr hη contW Pf.wall openΩ subΩ smoothW Pf.regularW
  have hM := B.hM
  obtain ⟨m₀,hm₀,slope₁⟩ := exists_pos_lower_bound (isCompact_Icc (a := -h) (b := h))
    (f := deriv σ₁) (Pf.smooth₁.continuous_deriv (by simp)).continuousOn Pf.increasing
  obtain ⟨n₀,hn₀,slope₂⟩ := exists_pos_lower_bound (isCompact_Icc (a := -h) (b := h))
    (f := fun t => -deriv σ₂ t) (Pf.smooth₂.continuous_deriv (by simp)).neg.continuousOn
    (fun t ht => neg_pos.mpr (Pf.decreasing t ht))
  have mono₁ : StrictMonoOn σ₁ (Icc (-h) h) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) Pf.smooth₁.continuous.continuousOn
      (fun x hx => Pf.increasing x (interior_subset hx))
  have anti₂ : StrictAntiOn σ₂ (Icc (-h) h) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) Pf.smooth₂.continuous.continuousOn
      (fun x hx => Pf.decreasing x (interior_subset hx))
  have hω₀ : 0 < min 1 (δ/(4*ε)) := lt_min one_pos (div_pos B.hδ (by positivity))
  -- the cutoff and the height function
  let χ : ℝ → ℝ := fun t => softStep (2*t/h₀)
  have χ0 : ∀ t, 0 ≤ χ t := fun t => softStep_nonneg _
  have χ1 : ∀ t, χ t ≤ 1 := fun t => softStep_le_one _
  have χtop : ∀ t, h₀/2 ≤ t → χ t = 1 := fun t ht =>
    softStep_of_ge (by rw [le_div_iff₀ hh₀]; linarith)
  have χbot : ∀ t, t ≤ -(h₀/2) → χ t = 0 := fun t ht =>
    softStep_of_le (by rw [div_le_iff₀ hh₀]; linarith)
  let σ : ℝ → ℝ := fun t => χ t * σ₁ t + (1 - χ t) * σ₂ t
  have smoothχ : ContDiff ℝ ∞ χ :=
    contDiff_softStep.comp ((contDiff_const.mul contDiff_id).div_const _)
  have smoothσ : ContDiff ℝ ∞ σ :=
    (smoothχ.mul Pf.smooth₁).add ((contDiff_const.sub smoothχ).mul Pf.smooth₂)
  have σtop : ∀ t, h₀/2 ≤ t → σ t = σ₁ t := fun t ht => by
    change χ t * σ₁ t + (1 - χ t) * σ₂ t = σ₁ t
    rw [χtop t ht]
    ring
  have σbot : ∀ t, t ≤ -(h₀/2) → σ t = σ₂ t := fun t ht => by
    change χ t * σ₁ t + (1 - χ t) * σ₂ t = σ₂ t
    rw [χbot t ht]
    ring
  have σle : ∀ t, σ t ≤ σ₁ t ∨ σ t ≤ σ₂ t := by
    intro t
    rcases le_total (σ₁ t) (σ₂ t) with le|le
    · right
      change χ t * σ₁ t + (1 - χ t) * σ₂ t ≤ σ₂ t
      nlinarith [mul_nonneg (χ0 t) (sub_nonneg.mpr le)]
    · left
      change χ t * σ₁ t + (1 - χ t) * σ₂ t ≤ σ₁ t
      nlinarith [mul_nonneg (sub_nonneg.mpr (χ1 t)) (sub_nonneg.mpr le)]
  have dσtop : ∀ t, h₀/2 < t → deriv σ t = deriv σ₁ t := fun t ht =>
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      exact σtop τ (le_of_lt hτ))
  have dσbot : ∀ t, t < -(h₀/2) → deriv σ t = deriv σ₂ t := fun t ht =>
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Iio_mem_nhds ht] with τ hτ
      exact σbot τ (le_of_lt hτ))
  -- the profile of the overlap
  let F : E × ℝ → ℝ := fun p => smoothMax ε (σ p.2) (W p.1)
  have contF : Continuous F := (contDiff_smoothMax ε).continuous.comp
    ((smoothσ.continuous.comp continuous_snd).prodMk (contW.comp continuous_fst))
  have Fle : ∀ v t, F (v,t) ≤ smoothMax ε (σ₁ t) (W v) ∨ F (v,t) ≤ smoothMax ε (σ₂ t) (W v) :=
    fun v t => (σle t).imp (fun le => smoothMax_mono_left hε le _)
      (fun le => smoothMax_mono_left hε le _)
  have slab₁ : ∀ v t, ‖v‖ ≤ R → t ∈ Icc (-h₀) h₀ → smoothMax ε (σ₁ t) (W v) ≤ 0 :=
    fun v t hv ht => (Pf.lower v t (by linarith) ⟨by linarith [ht.1],by linarith [ht.2]⟩).mp
      (S.slab v t hv ht).1
  have slab₂ : ∀ v t, ‖v‖ ≤ R → t ∈ Icc (-h₀) h₀ → smoothMax ε (σ₂ t) (W v) ≤ 0 :=
    fun v t hv ht => (Pf.upper v t (by linarith) ⟨by linarith [ht.1],by linarith [ht.2]⟩).mp
      (S.slab v t hv ht).2
  have memF : ∀ v t, ‖v‖ ≤ R + r → t ∈ Icc (-h) h → (Φ (v,t) ∈ D₁ ∩ D₂ ↔ F (v,t) ≤ 0) := by
    intro v t hv ht
    constructor
    · rintro ⟨d₁,d₂⟩
      rcases Fle v t with le|le
      · exact le.trans ((Pf.lower v t hv ht).mp d₁)
      · exact le.trans ((Pf.upper v t hv ht).mp d₂)
    · intro hF
      have Wle : W v ≤ 0 := (le_smoothMax_right hε _ _).trans hF
      have vR : ‖v‖ ≤ R := (Pf.wall v hv).mp Wle
      by_cases top : h₀/2 ≤ t
      · have q₁ : smoothMax ε (σ₁ t) (W v) ≤ 0 := by
          rw [← σtop t top]
          exact hF
        refine ⟨(Pf.lower v t hv ht).mpr q₁,?_⟩
        by_cases le : t ≤ h₀
        · exact (S.slab v t vR ⟨by linarith,le⟩).2
        · exact (S.upper v h₀ hv ⟨by linarith,hh.le⟩
            (S.slab v h₀ vR ⟨by linarith,le_rfl⟩).2).2.2 t ⟨(not_le.mp le).le,ht.2⟩
      · by_cases bot : t ≤ -(h₀/2)
        · have q₂ : smoothMax ε (σ₂ t) (W v) ≤ 0 := by
            rw [← σbot t bot]
            exact hF
          refine ⟨?_,(Pf.upper v t hv ht).mpr q₂⟩
          by_cases ge : -h₀ ≤ t
          · exact (S.slab v t vR ⟨ge,by linarith⟩).1
          · exact (S.lower v (-h₀) hv ⟨by linarith,by linarith⟩
              (S.slab v (-h₀) vR ⟨le_rfl,by linarith⟩).1).2.2 t ⟨ht.1,(not_le.mp ge).le⟩
        · exact S.slab v t vR ⟨by linarith [not_le.mp bot],by linarith [not_le.mp top]⟩
  have Fneg : ∀ v t, ‖v‖ ≤ R → W v < 0 → -h₀ < t → t < h₀ → F (v,t) < 0 := by
    intro v t vR Wneg lo hi
    rcases Fle v t with le|le
    · refine lt_of_le_of_lt le
        (smoothMax_neg_of_lt hε ?_ Wneg (slab₁ v h₀ vR ⟨by linarith,le_rfl⟩))
      exact mono₁ ⟨by linarith,by linarith⟩ ⟨by linarith,hh.le⟩ hi
    · refine lt_of_le_of_lt le
        (smoothMax_neg_of_lt hε ?_ Wneg (slab₂ v (-h₀) vR ⟨le_rfl,by linarith⟩))
      exact anti₂ ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ lo
  have weight0 : ∀ v t, ‖v‖ ≤ R + r → -h₀ < t → t < h₀ → F (v,t) = 0 →
      smoothMaxWeight ε (σ t) (W v) = 0 := by
    intro v t hv lo hi hF
    have Wle : W v ≤ 0 := (le_smoothMax_right hε _ _).trans hF.le
    have vR := (Pf.wall v hv).mp Wle
    have W0 : W v = 0 := by
      by_contra ne
      exact absurd hF (Fneg v t vR (lt_of_le_of_ne Wle ne) lo hi).ne
    have e₁ : σ₁ t + ε ≤ 0 := add_le_zero_of_smoothMax_zero_le hε (by
      have := slab₁ v t vR ⟨lo.le,hi.le⟩
      rwa [W0] at this)
    have e₂ : σ₂ t + ε ≤ 0 := add_le_zero_of_smoothMax_zero_le hε (by
      have := slab₂ v t vR ⟨lo.le,hi.le⟩
      rwa [W0] at this)
    have low : σ t + ε ≤ 0 := by
      change χ t * σ₁ t + (1 - χ t) * σ₂ t + ε ≤ 0
      nlinarith [mul_nonneg (χ0 t) (sub_nonneg.mpr e₁),
        mul_nonneg (sub_nonneg.mpr (χ1 t)) (sub_nonneg.mpr e₂)]
    exact smoothMaxWeight_of_ge hε (by rw [W0]; exact low)
  -- the constants of the chart
  have hc₀ : 0 < R + r₂ := by linarith [B.hr₂]
  have ang0 : 0 < Real.pi*h₀/(2*h) := by positivity
  have ang1 : Real.pi*h₀/(2*h) < Real.pi/2 := (angle_mem hh' (by linarith) hh).2
  obtain ⟨u₀,hu₀,atu₀⟩ : ∃ u₀ : ℝ, 0 < u₀ ∧ Real.arctan u₀ = Real.pi*h₀/(2*h) :=
    ⟨Real.tan (Real.pi*h₀/(2*h)),Real.tan_pos_of_pos_of_lt_pi_div_two ang0 ang1,
      Real.arctan_tan (by linarith [Real.pi_pos]) ang1⟩
  have k : (0:ℝ) < 2*h/Real.pi := by positivity
  have kh₀ : 2*h/Real.pi*(Real.pi*h₀/(2*h)) = h₀ := by
    have := Real.pi_ne_zero
    have := hh'.ne'
    field_simp
  obtain ⟨m₁,hm₁,m₁m,m₁n⟩ : ∃ m₁, 0 < m₁ ∧ m₁ ≤ m₀ ∧ m₁ ≤ n₀ :=
    ⟨min m₀ n₀,lt_min hm₀ hn₀,min_le_left _ _,min_le_right _ _⟩
  obtain ⟨κ,hκdef⟩ : ∃ κ : ℝ, κ = min 1 (δ/(4*ε)) * m₁ * (2*h/Real.pi) := ⟨_,rfl⟩
  have hκ : 0 < κ := by
    rw [hκdef]
    exact mul_pos (mul_pos hω₀ hm₁) k
  obtain ⟨Bc,hBc,B1,B2⟩ : ∃ Bc, 0 < Bc ∧ 2*M+1 ≤ κ*Bc*u₀^3 ∧ 2*M+1 ≤ κ*Bc*u₀ := by
    refine ⟨(2*M+1)/(κ*u₀^3) + (2*M+1)/(κ*u₀),by positivity,?_,?_⟩
    · have e : κ*((2*M+1)/(κ*u₀^3))*u₀^3 = 2*M+1 := by field_simp
      have nn : 0 ≤ κ*((2*M+1)/(κ*u₀))*u₀^3 := by positivity
      linarith [show κ*((2*M+1)/(κ*u₀^3) + (2*M+1)/(κ*u₀))*u₀^3 =
        κ*((2*M+1)/(κ*u₀^3))*u₀^3 + κ*((2*M+1)/(κ*u₀))*u₀^3 by ring]
    · have e : κ*((2*M+1)/(κ*u₀))*u₀ = 2*M+1 := by field_simp
      have nn : 0 ≤ κ*((2*M+1)/(κ*u₀^3))*u₀ := by positivity
      linarith [show κ*((2*M+1)/(κ*u₀^3) + (2*M+1)/(κ*u₀))*u₀ =
        κ*((2*M+1)/(κ*u₀^3))*u₀ + κ*((2*M+1)/(κ*u₀))*u₀ by ring]
  -- the chart
  let Sp : E × ℝ → E × ℝ := lensSpread (R + r₂) h Bc
  let Ga : E × ℝ → E × ℝ := lensGather (R + r₂) h Bc
  have SpMem : ∀ p : E × ℝ, ‖(Sp p).1‖ < R + r₂ ∧ -h < (Sp p).2 ∧ (Sp p).2 < h :=
    fun p => lensSpread_mem hc₀ hh' p
  let ι : V ≃L[ℝ] E × ℝ := ContinuousLinearEquiv.ofFinrankEq finrank_slab_eq.symm
  let G₀ : V → V := fun z => Φ (Sp (ι z))
  have smoothSpι : ContDiff ℝ ∞ (fun z : V => Sp (ι z)) :=
    (contDiff_lensSpread hBc.le).comp ι.contDiff
  have smoothG₀ : ContDiff ℝ ∞ G₀ := S.smooth.comp smoothSpι
  have boxSp : ∀ p : E × ℝ, Sp p ∈ closedBall (0 : E) (R+r) ×ˢ Icc (-h) h := fun p =>
    ⟨mem_closedBall_zero_iff.mpr (by linarith [(SpMem p).1]),
      ⟨(SpMem p).2.1.le,(SpMem p).2.2.le⟩⟩
  have left : ∀ p : E × ℝ, Ga (Sp p) = p := lensGather_spread hc₀ hh' hBc.le
  have injG₀ : Injective G₀ := by
    intro z z' eq
    have key : Sp (ι z) = Sp (ι z') := S.inj (boxSp _) (boxSp _) eq
    have key' := congrArg Ga key
    rw [left, left] at key'
    exact ι.injective key'
  have immG₀ : ∀ z, Injective (fderiv ℝ G₀ z) := by
    intro z
    have dS : DifferentiableAt ℝ (fun z : V => Sp (ι z)) z :=
      (smoothSpι.differentiable (by simp)).differentiableAt
    have dΦ : DifferentiableAt ℝ Φ (Sp (ι z)) :=
      (S.smooth.differentiable (by simp)).differentiableAt
    have chain : fderiv ℝ G₀ z =
        (fderiv ℝ Φ (Sp (ι z))).comp (fderiv ℝ (fun z : V => Sp (ι z)) z) :=
      fderiv_comp z dΦ dS
    rw [chain]
    refine (S.regular _ (boxSp _)).comp ?_
    have dGa : DifferentiableAt ℝ (fun p : E × ℝ => ι.symm (Ga p)) (Sp (ι z)) := by
      have mem : Sp (ι z) ∈ ball (0 : E) (R+r₂) ×ˢ Ioo (-h) h :=
        ⟨mem_ball_zero_iff.mpr (SpMem _).1,(SpMem _).2⟩
      have := ((contDiffOn_lensGather hc₀ hh' hBc.le).contDiffAt
        ((isOpen_ball.prod isOpen_Ioo).mem_nhds mem)).differentiableAt (by simp)
      exact ι.symm.differentiableAt.comp _ this
    exact injective_fderiv_of_leftInverse dS dGa (Eventually.of_forall fun z' => by
      rw [left, ι.symm_apply_apply])
  obtain ⟨e,srce,eqe,sce,sice⟩ := exists_chart_of_injOn_immersion_on
    (rfl : Module.finrank ℝ V = Module.finrank ℝ V) isOpen_univ smoothG₀.contDiffOn
    injG₀.injOn (fun z _ => immG₀ z)
  -- the defining function
  let Fz : V → ℝ := fun z => F (Sp (ι z))
  have contFz : Continuous Fz := contF.comp smoothSpι.continuous
  have normSp : ∀ z : V, ‖(Sp (ι z)).1‖ ≤ R + r₂ := fun z => (SpMem _).1.le
  have smoothFz : ∀ z, -(2*ε) < Fz z → ContDiffAt ℝ ∞ Fz z := by
    intro z hz
    have far := B.smooth_or_far hε Pf.hη (v := (Sp (ι z)).1) (u := σ (Sp (ι z)).2)
      (normSp z) hz
    exact ContDiffAt.comp (g := F) z
      (contDiffAt_profile hε contW openΩ smoothW smoothσ (p := Sp (ι z)) far)
      smoothSpι.contDiffAt
  have hε2 : 0 < ε/2 := by linarith
  let f : V → ℝ := fun z => smoothMax (ε/2) (Fz z) (-ε)
  have feq : ∀ z, -(ε/2) ≤ Fz z → f z = Fz z := fun z hz =>
    smoothMax_of_le hε2 (by linarith)
  have fneg : ∀ z, Fz z < 0 → f z < 0 := by
    intro z hz
    by_cases c : -(ε/2) ≤ Fz z
    · rw [feq z c]
      exact hz
    · have := smoothMax_le_add hε2 (by linarith [not_le.mp c] : Fz z ≤ -ε + ε/2)
      change smoothMax (ε/2) (Fz z) (-ε) < 0
      linarith
  have fle : ∀ z, f z ≤ 0 ↔ Fz z ≤ 0 := by
    intro z
    constructor
    · exact fun hf => (le_smoothMax_left hε2 _ _).trans hf
    · intro hF
      rcases hF.lt_or_eq with lt|eq
      · exact (fneg z lt).le
      · rw [feq z (by linarith), eq]
  have fzero : ∀ z, f z = 0 → Fz z = 0 := by
    intro z hf
    have le : Fz z ≤ 0 := (fle z).mp hf.le
    by_contra ne
    exact absurd hf (fneg z (lt_of_le_of_ne le ne)).ne
  have smoothf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases c : -(2*ε) < Fz z
    · exact (contDiff_smoothMax (ε/2)).contDiffAt.comp z
        ((smoothFz z c).prodMk contDiffAt_const)
    · have ev : f =ᶠ[𝓝 z] fun _ => -ε := by
        filter_upwards [contFz.continuousAt.eventually
          (gt_mem_nhds (show Fz z < -(3*ε/2) by linarith [not_lt.mp c]))] with z' hz'
        exact smoothMax_of_ge hε2 (by linarith)
      exact contDiffAt_const.congr_of_eventuallyEq ev
  -- the sublevel set
  let Kp : Set (E × ℝ) := (closedBall (0 : E) R ×ˢ Icc (-h) h) ∩ {p | F p ≤ 0}
  have compactKp : IsCompact Kp := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_le contF continuous_const)
  have KpOpen : Kp ⊆ ball (0 : E) (R+r₂) ×ˢ Ioo (-h) h := by
    rintro ⟨v,t⟩ ⟨⟨hv,ht⟩,hF⟩
    have vR := mem_closedBall_zero_iff.mp hv
    have mem := (memF v t (by linarith) ht).mpr hF
    exact ⟨mem_ball_zero_iff.mpr (by linarith [B.hr₂]),
      ⟨(S.upper v t (by linarith) ht mem.2).2.1,(S.lower v t (by linarith) ht mem.1).2.1⟩⟩
  have right : ∀ p ∈ Kp, Sp (Ga p) = p := fun p hp =>
    lensSpread_gather hc₀ hh' hBc.le (mem_ball_zero_iff.mp (KpOpen hp).1) (KpOpen hp).2.1
      (KpOpen hp).2.2
  have setEq : {z : V | f z ≤ 0} = (fun p => ι.symm (Ga p)) '' Kp := by
    ext z
    constructor
    · intro hz
      have hF : F (Sp (ι z)) ≤ 0 := (fle z).mp hz
      have Wle : W (Sp (ι z)).1 ≤ 0 := (le_smoothMax_right hε _ _).trans hF
      have vR := (Pf.wall _ (by linarith [normSp z])).mp Wle
      refine ⟨Sp (ι z),⟨⟨mem_closedBall_zero_iff.mpr vR,(boxSp _).2⟩,hF⟩,?_⟩
      change ι.symm (Ga (Sp (ι z))) = z
      rw [left, ι.symm_apply_apply]
    · rintro ⟨p,hp,rfl⟩
      refine (fle _).mpr ?_
      change F (Sp (ι (ι.symm (Ga p)))) ≤ 0
      rw [ι.apply_symm_apply, right p hp]
      exact hp.2
  have compactSub : IsCompact (e.source ∩ {z | f z ≤ 0}) := by
    rw [srce, univ_inter, setEq]
    exact compactKp.image_of_continuousOn (ι.symm.continuous.comp_continuousOn
      ((contDiffOn_lensGather hc₀ hh' hBc.le).continuousOn.mono KpOpen))
  have Sp0 : Sp (ι 0) = 0 := by
    rw [map_zero]
    exact lensSpread_zero
  have hzero : f 0 < 0 := by
    refine fneg 0 ?_
    change F (Sp (ι 0)) < 0
    rw [Sp0]
    exact Fneg 0 0 (by rw [norm_zero]; exact hR.le)
      (wall_neg hr Pf.wall Pf.regularW (by rw [norm_zero]; exact hR)) (by linarith) hh₀
  have hrad : ∀ z ∈ e.source, f z = 0 → 0 < fderiv ℝ f z z := by
    intro z _ hf
    have F0 : Fz z = 0 := fzero z hf
    have evEq : f =ᶠ[𝓝 z] Fz := by
      filter_upwards [contFz.continuousAt.eventually
        (lt_mem_nhds (show -(ε/2) < Fz z by rw [F0]; linarith))] with z' hz'
      exact feq z' hz'.le
    rw [evEq.fderiv_eq]
    have sm : ContDiffAt ℝ ∞ Fz z := smoothFz z (by rw [F0]; linarith)
    have hFz : HasFDerivAt Fz (fderiv ℝ Fz z) ((1:ℝ) • z) := by
      rw [one_smul]
      exact (sm.differentiableAt (by simp)).hasFDerivAt
    have line : HasDerivAt (fun s : ℝ => s • z) z 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const z
    have d1 : HasDerivAt (fun s : ℝ => Fz (s • z)) (fderiv ℝ Fz z z) 1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • z) (l := Fz) 1 hFz line
    obtain ⟨rv,rt⟩ := hasDerivAt_lensSpread_ray (c₀ := R + r₂) (h := h) hBc.le (ι z)
    have far : (Sp ((1:ℝ) • ι z)).1 ∈ Ω ∨
        W (Sp ((1:ℝ) • ι z)).1 + ε < σ (Sp ((1:ℝ) • ι z)).2 := by
      rw [one_smul]
      exact B.smooth_or_far hε Pf.hη (normSp z) (by
        change -(2*ε) < Fz z
        rw [F0]
        linarith)
    have d2 := hasDerivAt_profile hε contW openΩ smoothW smoothσ rv rt far
    have fe : (fun s : ℝ => Fz (s • z)) =
        fun s : ℝ => smoothMax ε (σ (Sp (s • ι z)).2) (W (Sp (s • ι z)).1) := by
      funext s
      change F (Sp (ι (s • z))) = _
      rw [map_smul]
    rw [fe] at d1
    have eq := d1.unique d2
    rw [eq, one_smul, map_smul, smul_eq_mul]
    have ρpos : 0 < 1/(1 + Bc*(ι z).2^2 + ‖(ι z).1‖^2) := by positivity
    refine B.derivative_pos hε Pf.hη (normSp z) (by linarith [B.hδ] : (0:ℝ) ≤ δ/2)
      (by linarith : (0:ℝ) ≤ ε/2) (by rw [neg_zero]; exact F0.ge) ρpos fun hω => ?_
    have tmem : (Sp (ι z)).2 ∈ Icc (-h) h := (boxSp _).2
    have out : ¬(-h₀ < (Sp (ι z)).2 ∧ (Sp (ι z)).2 < h₀) := fun ⟨lo,hi⟩ =>
      hω (weight0 _ _ (by linarith [normSp z]) lo hi F0)
    have tdef : (Sp (ι z)).2 = 2*h/Real.pi * Real.arctan (ι z).2 := rfl
    by_cases hi : h₀ ≤ (Sp (ι z)).2
    · have ule : u₀ ≤ (ι z).2 := by
        have a : 2*h/Real.pi * Real.arctan u₀ ≤ 2*h/Real.pi * Real.arctan (ι z).2 := by
          rw [atu₀, kh₀, ← tdef]
          exact hi
        exact Real.arctan_strictMono.le_iff_le.mp (le_of_mul_le_mul_left a k)
      have upos : 0 < (ι z).2 := lt_of_lt_of_le hu₀ ule
      have ds : m₁ ≤ deriv σ (Sp (ι z)).2 := by
        rw [dσtop _ (by linarith)]
        exact m₁m.trans (slope₁ _ tmem)
      have weight := lens_weight_ineq hκ hBc hu₀ ule (sq_nonneg ‖(ι z).1‖) B1 B2
      have tpos : 0 ≤ 2*h/Real.pi * ((ι z).2/(1 + (ι z).2^2)) := by positivity
      have s1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ds tpos) hω₀.le
      have κe : κ*((ι z).2/(1 + (ι z).2^2)) =
          min 1 (δ/(4*ε)) * (m₁ * (2*h/Real.pi * ((ι z).2/(1 + (ι z).2^2)))) := by
        rw [hκdef]
        ring
      linarith
    · have lo : (Sp (ι z)).2 ≤ -h₀ := by
        by_contra c
        exact out ⟨not_le.mp c,not_le.mp hi⟩
      have ule : u₀ ≤ -(ι z).2 := by
        have a : 2*h/Real.pi * Real.arctan (ι z).2 ≤ 2*h/Real.pi * Real.arctan (-u₀) := by
          rw [Real.arctan_neg, atu₀, mul_neg, kh₀, ← tdef]
          exact lo
        have := Real.arctan_strictMono.le_iff_le.mp (le_of_mul_le_mul_left a k)
        linarith
      have upos : 0 < -(ι z).2 := lt_of_lt_of_le hu₀ ule
      have ds : m₁ ≤ -deriv σ (Sp (ι z)).2 := by
        rw [dσbot _ (by linarith)]
        exact m₁n.trans (slope₂ _ tmem)
      have weight := lens_weight_ineq hκ hBc hu₀ ule (sq_nonneg ‖(ι z).1‖) B1 B2
      rw [neg_sq] at weight
      have tpos : 0 ≤ 2*h/Real.pi * (-(ι z).2/(1 + (ι z).2^2)) := by positivity
      have s1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ds tpos) hω₀.le
      have κe : κ*(-(ι z).2/(1 + (ι z).2^2)) =
          min 1 (δ/(4*ε)) * (m₁ * (2*h/Real.pi * (-(ι z).2/(1 + (ι z).2^2)))) := by
        rw [hκdef]
        ring
      have flip : -deriv σ (Sp (ι z)).2 * (2*h/Real.pi * (-(ι z).2/(1 + (ι z).2^2))) =
          deriv σ (Sp (ι z)).2 * (2*h/Real.pi * ((ι z).2/(1 + (ι z).2^2))) := by ring
      rw [flip] at s1
      linarith
  have e0 : (e : V → V) = G₀ := funext eqe
  have hD : Bijective (fderiv ℝ e 0) := by
    rw [e0]
    exact ⟨immG₀ 0,(LinearMap.injective_iff_surjective
      (f := (fderiv ℝ G₀ 0).toLinearMap)).mp (immG₀ 0)⟩
  obtain ⟨Bd,-,hround⟩ := SmoothChartStarRoundification.exists_round_isotopy e sce sice
    (by rw [srce]; trivial) hD smoothf compactSub hzero hrad (by rw [srce]; exact subset_univ _)
  obtain ⟨rr,hrr,-,H,-,-,-,closedEq,-,-⟩ := hround 1 one_pos
  obtain ⟨L,hL⟩ := exists_disk_comp (SmoothDiskEmbedding.round (e 0) rr hrr) (H 1).symm
    (fun y _ => (H 1).symm.contDiff.contDiffAt)
    (fun y _ => diffeomorph_fderiv_injective (H 1).symm y) (H 1).symm.injective.injOn
  refine ⟨L,?_⟩
  rw [disk_comp_image hL, SmoothDiskEmbedding.round_image, ← closedEq, srce, univ_inter]
  ext y
  constructor
  · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    rw [(H 1).symm_apply_apply, eqe]
    have nz : ‖(Sp (ι z)).1‖ ≤ R + r := by linarith [normSp z]
    exact (memF (Sp (ι z)).1 (Sp (ι z)).2 nz (boxSp _).2).mpr ((fle z).mp hz)
  · intro hy
    obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := S.meet hy
    have vR : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp hv
    have hF : F (v,t) ≤ 0 := (memF v t (by linarith) ht).mp hy
    have inK : ((v,t) : E × ℝ) ∈ Kp := ⟨⟨hv,ht⟩,hF⟩
    have back : Sp (ι (ι.symm (Ga (v,t)))) = (v,t) := by
      rw [ι.apply_symm_apply, right _ inK]
    refine ⟨H 1 (e (ι.symm (Ga (v,t)))),⟨_,⟨ι.symm (Ga (v,t)),?_,rfl⟩,rfl⟩,?_⟩
    · refine (fle _).mpr ?_
      change F (Sp (ι (ι.symm (Ga (v,t))))) ≤ 0
      rw [back]
      exact hF
    · rw [(H 1).symm_apply_apply, eqe]
      change Φ (Sp (ι (ι.symm (Ga (v,t))))) = Φ (v,t)
      rw [back]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_lensSpread,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lensSpread_mem,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lensGather_spread,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lensSpread_gather,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffOn_lensGather,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.hasDerivAt_lensSpread_ray,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lens_weight_ineq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_lens_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
