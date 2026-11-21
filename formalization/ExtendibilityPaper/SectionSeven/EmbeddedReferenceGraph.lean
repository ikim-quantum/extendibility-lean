import ExtendibilityPaper.Geometry.NormalNearestOrthogonality

/-!
# The local graph of a boundary with two-sided tangent balls of radius `R`

Manuscript reference: the local graph `h` of Eq. `local_bmap`, the slope bound
`hprime_bound` and the distortion bound `distortion_bound` of Section
`sec:macro`, at the curvature radius `R` itself.

A region `Y` has, at each boundary point `q` with unit normal `ν q`, an open
ball of radius `R` inside `Y` and one outside `Y`, both tangent at `q`. This
is the content of an embedded inner and outer normal collar of width `R`.
In the tangent coordinates at a boundary point `y` the boundary is then a
graph over the whole disc of radius `7R/40 > R/6`: it has height at most
`(20/39)‖x‖²/R`, slope at most `2/11`, and the normal offset map
`(x, t) ↦ p(x) + t ν(p(x))` differs from the identity by a map of Lipschitz
constant `2/5` on the disc times `[-R/6, R/6]`. No larger radius is used.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Elementary tools -/

/-- A path from a point of `Y` to a point outside `Y` meets the frontier. -/
theorem exists_mem_frontier_of_path {X : Type*} [TopologicalSpace X] {Y : Set X}
    {γ : ℝ → X} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) (ha : γ a ∈ Y) (hb : γ b ∉ Y) :
    ∃ t ∈ Icc a b, γ t ∈ frontier Y := by
  by_contra hcon
  push Not at hcon
  have hU : IsOpen (γ ⁻¹' interior Y) := isOpen_interior.preimage hγ
  have hV : IsOpen (γ ⁻¹' (closure Y)ᶜ) := isClosed_closure.isOpen_compl.preimage hγ
  have hcover : Icc a b ⊆ γ ⁻¹' interior Y ∪ γ ⁻¹' (closure Y)ᶜ := by
    intro t ht
    by_cases hc : γ t ∈ closure Y
    · left
      by_contra hi
      exact hcon t ht ⟨hc, hi⟩
    · right
      exact hc
  have hane : (Icc a b ∩ γ ⁻¹' interior Y).Nonempty := by
    refine ⟨a, left_mem_Icc.mpr hab, ?_⟩
    by_contra hi
    exact hcon a (left_mem_Icc.mpr hab) ⟨subset_closure ha, hi⟩
  have hbne : (Icc a b ∩ γ ⁻¹' (closure Y)ᶜ).Nonempty := by
    refine ⟨b, right_mem_Icc.mpr hab, ?_⟩
    intro hc
    exact hcon b (right_mem_Icc.mpr hab) ⟨hc, fun hi => hb (interior_subset hi)⟩
  obtain ⟨t, _, htU, htV⟩ := isPreconnected_Icc _ _ hU hV hcover hane hbne
  exact htV (subset_closure (interior_subset htU))

theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith

theorem lt_of_sq_lt_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a^2 < b^2) : a < b := by
  by_contra hle
  push Not at hle
  nlinarith

/-- Pythagoras for a horizontal vector and a multiple of a unit normal. -/
theorem norm_add_smul_sq {x ν : E} (hν : ‖ν‖ = 1) (hx : inner ℝ x ν = 0) (s : ℝ) :
    ‖x + s • ν‖^2 = ‖x‖^2 + s^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, hx, norm_smul, hν, Real.norm_eq_abs,
    mul_one, mul_zero, mul_zero, add_zero, sq_abs]

/-- Disjoint open balls of radius `R` have centers at distance at least `2R`. -/
theorem two_mul_le_dist_of_disjoint_balls {c₁ c₂ : E} {R : ℝ}
    (hd : Disjoint (ball c₁ R) (ball c₂ R)) : 2*R ≤ dist c₁ c₂ := by
  by_contra hlt
  push Not at hlt
  let m : E := c₁ + (1/2 : ℝ) • (c₂ - c₁)
  have h1 : dist m c₁ = dist c₁ c₂ / 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : m - c₁ = (1/2 : ℝ) • (c₂ - c₁) := by simp only [m, add_sub_cancel_left]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      ← norm_neg (c₂ - c₁), neg_sub]
    ring
  have h2 : dist m c₂ = dist c₁ c₂ / 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : m - c₂ = (1/2 : ℝ) • (c₁ - c₂) := by
      simp only [m]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  exact Set.disjoint_left.mp hd (mem_ball.mpr (by rw [h1]; linarith))
    (mem_ball.mpr (by rw [h2]; linarith))

/-- A function on a convex set that is `κ`-Lipschitz at scale `δ` is
`κ`-Lipschitz. -/
theorem lipschitz_of_local {D : Set E} (hD : Convex ℝ D) {g : E → ℝ} {κ δ : ℝ}
    (hδ : 0 < δ)
    (hloc : ∀ a ∈ D, ∀ b ∈ D, ‖b - a‖ ≤ δ → |g b - g a| ≤ κ * ‖b - a‖) :
    ∀ a ∈ D, ∀ b ∈ D, |g b - g a| ≤ κ * ‖b - a‖ := by
  intro a ha b hb
  obtain ⟨N, hN⟩ := exists_nat_gt (‖b - a‖ / δ)
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hstep : ‖b - a‖ / N ≤ δ := by
    rw [div_le_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  let z (k : ℕ) : E := a + ((k:ℝ)/N) • (b - a)
  have hz (k : ℕ) (hk : k ≤ N) : z k ∈ D := by
    apply hD.add_smul_sub_mem ha hb
    constructor
    · positivity
    · rw [div_le_one hNpos]
      exact_mod_cast hk
  have key : ∀ k : ℕ, k ≤ N → |g (z k) - g a| ≤ κ * ((k:ℝ)/N) * ‖b - a‖ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : z 0 = a := by simp [z]
      rw [h0]
      simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      have hdiff : z (k+1) - z k = (1/(N:ℝ)) • (b - a) := by
        simp only [z]
        push_cast
        module
      have hnorm : ‖z (k+1) - z k‖ = ‖b - a‖ / N := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      have h1 := hloc (z k) (hz k hk') (z (k+1)) (hz (k+1) hk) (by rw [hnorm]; exact hstep)
      rw [hnorm] at h1
      have h2 := ih hk'
      have htri : |g (z (k+1)) - g a| ≤ |g (z (k+1)) - g (z k)| + |g (z k) - g a| := by
        have := abs_add_le (g (z (k+1)) - g (z k)) (g (z k) - g a)
        simpa only [sub_add_sub_cancel] using this
      have hcast : (((k+1 : ℕ) : ℝ)) = (k:ℝ) + 1 := by push_cast; ring
      rw [hcast]
      calc |g (z (k+1)) - g a| ≤ κ * (‖b - a‖ / N) + κ * ((k:ℝ)/N) * ‖b - a‖ :=
            htri.trans (add_le_add h1 h2)
        _ = κ * (((k:ℝ) + 1)/N) * ‖b - a‖ := by ring
  have hzN : z N = b := by
    simp only [z]
    rw [div_self hNpos.ne', one_smul]
    abel
  have h := key N le_rfl
  rw [hzN, div_self hNpos.ne', mul_one] at h
  exact h

/-! ### Two-sided tangent balls -/

/-- At every boundary point the open balls of radius `R` centered at
`q - R ν q` and `q + R ν q` lie inside and outside `Y`. -/
structure TwoSidedBalls (Y : Set E) (ν : E → E) (R : ℝ) : Prop where
  pos : 0 < R
  unit : ∀ q ∈ frontier Y, ‖ν q‖ = 1
  ballIn : ∀ q ∈ frontier Y, ball (q - R • ν q) R ⊆ Y
  ballOut : ∀ q ∈ frontier Y, Disjoint (ball (q + R • ν q) R) Y

namespace TwoSidedBalls

variable {Y : Set E} {ν : E → E} {R : ℝ} (h : TwoSidedBalls Y ν R)
include h

theorem le_dist_inner {p q : E} (hp : p ∈ frontier Y) (hq : q ∈ frontier Y) :
    R ≤ dist p (q - R • ν q) := by
  by_contra hlt
  push Not at hlt
  exact hp.2 (interior_maximal (h.ballIn q hq) isOpen_ball (mem_ball.mpr hlt))

theorem le_dist_outer {p q : E} (hp : p ∈ frontier Y) (hq : q ∈ frontier Y) :
    R ≤ dist p (q + R • ν q) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz, hzY⟩ := mem_closure_iff.mp hp.1 _ isOpen_ball (mem_ball.mpr hlt)
  exact Set.disjoint_left.mp (h.ballOut q hq) hz hzY

/-- The boundary leaves the tangent hyperplane at most quadratically. -/
theorem two_mul_inner_le {p q : E} (hp : p ∈ frontier Y) (hq : q ∈ frontier Y) :
    2 * R * |inner ℝ (p - q) (ν q)| ≤ ‖p - q‖^2 := by
  have hR := h.pos
  have hν := h.unit q hq
  have h1 := h.le_dist_inner hp hq
  have h2 := h.le_dist_outer hp hq
  rw [dist_eq_norm] at h1 h2
  have e1 : p - (q - R • ν q) = (p - q) + R • ν q := by abel
  have e2 : p - (q + R • ν q) = (p - q) - R • ν q := by abel
  rw [e1] at h1
  rw [e2] at h2
  have s1 : R^2 ≤ ‖(p - q) + R • ν q‖^2 := pow_le_pow_left₀ hR.le h1 2
  have s2 : R^2 ≤ ‖(p - q) - R • ν q‖^2 := pow_le_pow_left₀ hR.le h2 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hν, Real.norm_eq_abs,
    abs_of_pos hR, mul_one] at s1
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hν, Real.norm_eq_abs,
    abs_of_pos hR, mul_one] at s2
  rcases abs_cases (inner ℝ (p - q) (ν q)) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> linarith

/-- The unit normal is `1/R`-Lipschitz for the chord distance. -/
theorem normal_sub_le {q y : E} (hq : q ∈ frontier Y) (hy : y ∈ frontier Y) :
    R * ‖ν q - ν y‖ ≤ ‖q - y‖ := by
  have hR := h.pos
  have d1 : Disjoint (ball (q - R • ν q) R) (ball (y + R • ν y) R) :=
    ((h.ballOut y hy).mono_right (h.ballIn q hq)).symm
  have d2 : Disjoint (ball (y - R • ν y) R) (ball (q + R • ν q) R) :=
    ((h.ballOut q hq).mono_right (h.ballIn y hy)).symm
  have h1 := two_mul_le_dist_of_disjoint_balls d1
  have h2 := two_mul_le_dist_of_disjoint_balls d2
  rw [dist_eq_norm] at h1 h2
  have e1 : (q - R • ν q) - (y + R • ν y) = (q - y) - R • (ν q + ν y) := by module
  have e2 : (y - R • ν y) - (q + R • ν q) = -((q - y) + R • (ν q + ν y)) := by module
  rw [e1] at h1
  rw [e2, norm_neg] at h2
  have s1 : (2*R)^2 ≤ ‖(q - y) - R • (ν q + ν y)‖^2 := pow_le_pow_left₀ (by positivity) h1 2
  have s2 : (2*R)^2 ≤ ‖(q - y) + R • (ν q + ν y)‖^2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at s1
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at s2
  have hpar := parallelogram_law_with_norm ℝ (ν q) (ν y)
  rw [h.unit q hq, h.unit y hy] at hpar
  have hp2 : (R * ‖ν q + ν y‖)^2 + (R * ‖ν q - ν y‖)^2 = 4 * R^2 := by
    have he : (R * ‖ν q + ν y‖)^2 + (R * ‖ν q - ν y‖)^2 =
        R^2 * (‖ν q + ν y‖^2 + ‖ν q - ν y‖^2) := by ring
    rw [he, hpar]
    ring
  apply le_of_sq_le_sq_of_nonneg (norm_nonneg _)
  nlinarith

/-- A boundary point at height `t` over the horizontal vector `x`. -/
theorem height_bound {y x : E} {t : ℝ} (hy : y ∈ frontier Y) (hx : inner ℝ x (ν y) = 0)
    (hp : y + x + t • ν y ∈ frontier Y) : 2 * R * |t| ≤ ‖x‖^2 + t^2 := by
  have hν := h.unit y hy
  have h1 := h.le_dist_inner hp hy
  have h2 := h.le_dist_outer hp hy
  rw [dist_eq_norm] at h1 h2
  have e1 : y + x + t • ν y - (y - R • ν y) = x + (t + R) • ν y := by module
  have e2 : y + x + t • ν y - (y + R • ν y) = x + (t - R) • ν y := by module
  rw [e1] at h1
  rw [e2] at h2
  have s1 := pow_le_pow_left₀ h.pos.le h1 2
  have s2 := pow_le_pow_left₀ h.pos.le h2 2
  rw [norm_add_smul_sq hν hx] at s1 s2
  rcases abs_cases t with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> nlinarith

/-- **Coverage.** Over every horizontal vector of length at most `7R/40`
there is a boundary point at height at most `R/20`. -/
theorem exists_height {y x : E} (hy : y ∈ frontier Y) (hx : inner ℝ x (ν y) = 0)
    (hxn : ‖x‖ ≤ 7*R/40) : ∃ t : ℝ, |t| ≤ R/20 ∧ y + x + t • ν y ∈ frontier Y := by
  have hR := h.pos
  have hR2 : 0 < R^2 := pow_pos hR 2
  have hν := h.unit y hy
  have hx2 : ‖x‖^2 ≤ (7*R/40)^2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
  let γ : ℝ → E := fun t => y + x + t • ν y
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have ha : γ (-(R/20)) ∈ Y := by
    apply h.ballIn y hy
    rw [mem_ball, dist_eq_norm]
    have e : γ (-(R/20)) - (y - R • ν y) = x + (-(R/20) + R) • ν y := by
      simp only [γ]
      module
    rw [e]
    apply lt_of_sq_lt_sq_of_nonneg hR.le
    rw [norm_add_smul_sq hν hx]
    nlinarith
  have hb : γ (R/20) ∉ Y := by
    intro hmem
    refine Set.disjoint_left.mp (h.ballOut y hy) ?_ hmem
    rw [mem_ball, dist_eq_norm]
    have e : γ (R/20) - (y + R • ν y) = x + (R/20 - R) • ν y := by
      simp only [γ]
      module
    rw [e]
    apply lt_of_sq_lt_sq_of_nonneg hR.le
    rw [norm_add_smul_sq hν hx]
    nlinarith
  obtain ⟨t, ht, hf⟩ := exists_mem_frontier_of_path hγ (by linarith) ha hb
  exact ⟨t, abs_le.mpr ⟨ht.1, ht.2⟩, hf⟩

/-- A boundary point of the patch about `y`: horizontal part of length at most
`7R/40`, height at most `R/20`. -/
def InPatch (Y : Set E) (ν : E → E) (R : ℝ) (y x : E) (t : ℝ) : Prop :=
  inner ℝ x (ν y) = 0 ∧ ‖x‖ ≤ 7*R/40 ∧ |t| ≤ R/20 ∧ y + x + t • ν y ∈ frontier Y

/-- The height is quadratically small: `|t| ≤ (20/39) ‖x‖² / R`. -/
theorem patch_height {y x : E} {t : ℝ} (hy : y ∈ frontier Y) (hp : InPatch Y ν R y x t) :
    39 * R * |t| ≤ 20 * ‖x‖^2 := by
  have hb := h.height_bound hy hp.1 hp.2.2.2
  have ht2 : t^2 ≤ |t| * (R/20) := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left hp.2.2.1 (abs_nonneg t)
  nlinarith

/-- Patch points lie within `22R/125` of the base point. -/
theorem patch_dist {y x : E} {t : ℝ} (hy : y ∈ frontier Y) (hp : InPatch Y ν R y x t) :
    ‖y + x + t • ν y - y‖ ≤ 22*R/125 := by
  have hR := h.pos
  have hR2 : 0 < R^2 := pow_pos hR 2
  have hx2 : ‖x‖^2 ≤ (7*R/40)^2 := pow_le_pow_left₀ (norm_nonneg _) hp.2.1 2
  have hh := h.patch_height hy hp
  have ht : |t| ≤ 49*R/3120 := by
    have h1 : 39 * R * |t| ≤ 39 * R * (49*R/3120) := by nlinarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have ht2 : t^2 ≤ (49*R/3120)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have e : y + x + t • ν y - y = x + t • ν y := by module
  rw [e]
  apply le_of_sq_le_sq_of_nonneg (by positivity)
  rw [norm_add_smul_sq (h.unit y hy) hp.1]
  nlinarith

/-- On the patch the normal deviates from `ν y` by at most `22/125`. -/
theorem patch_normal {y x : E} {t : ℝ} (hy : y ∈ frontier Y) (hp : InPatch Y ν R y x t) :
    ‖ν (y + x + t • ν y) - ν y‖ ≤ 22/125 := by
  have h1 := h.normal_sub_le hp.2.2.2 hy
  have h2 := h.patch_dist hy hp
  have h3 : R * ‖ν (y + x + t • ν y) - ν y‖ ≤ R * (22/125) := by linarith
  exact le_of_mul_le_mul_left h3 h.pos

/-- The basic two-point estimate on the patch. -/
theorem patch_star {y x₁ x₂ : E} {t₁ t₂ : ℝ} (hy : y ∈ frontier Y)
    (h₁ : InPatch Y ν R y x₁ t₁) (h₂ : InPatch Y ν R y x₂ t₂) :
    R * |t₂ - t₁| ≤ ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖^2 / 2 +
      (22/125) * R * ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖ := by
  have hR := h.pos
  have hν := h.unit y hy
  set Δ : E := (x₂ - x₁) + (t₂ - t₁) • ν y with hΔ
  have hΔ' : (y + x₂ + t₂ • ν y) - (y + x₁ + t₁ • ν y) = Δ := by
    rw [hΔ]
    module
  have hin : inner ℝ Δ (ν y) = t₂ - t₁ := by
    rw [hΔ, inner_add_left, inner_sub_left, h₂.1, h₁.1, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν]
    ring
  have ha := h.two_mul_inner_le h₂.2.2.2 h₁.2.2.2
  rw [hΔ'] at ha
  have hb : |inner ℝ Δ (ν y - ν (y + x₁ + t₁ • ν y))| ≤ ‖Δ‖ * (22/125) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_sub_rev]
    exact h.patch_normal hy h₁
  have hsplit : t₂ - t₁ = inner ℝ Δ (ν (y + x₁ + t₁ • ν y)) +
      inner ℝ Δ (ν y - ν (y + x₁ + t₁ • ν y)) := by
    rw [inner_sub_right, hin]
    ring
  have habs : |t₂ - t₁| ≤ |inner ℝ Δ (ν (y + x₁ + t₁ • ν y))| +
      |inner ℝ Δ (ν y - ν (y + x₁ + t₁ • ν y))| := by
    rw [hsplit]
    exact abs_add_le _ _
  nlinarith [abs_nonneg (inner ℝ Δ (ν (y + x₁ + t₁ • ν y))), norm_nonneg Δ]

/-- Size relations between the horizontal and vertical separation. -/
theorem patch_norm_sq {y x₁ x₂ : E} {t₁ t₂ : ℝ} (hy : y ∈ frontier Y)
    (h₁ : InPatch Y ν R y x₁ t₁) (h₂ : InPatch Y ν R y x₂ t₂) :
    ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖^2 = ‖x₂ - x₁‖^2 + |t₂ - t₁|^2 := by
  rw [norm_add_smul_sq (h.unit y hy) (by rw [inner_sub_left, h₂.1, h₁.1, sub_zero]), sq_abs]

/-- **Crude slope.** Heights differ by at most the horizontal separation. -/
theorem patch_crude {y x₁ x₂ : E} {t₁ t₂ : ℝ} (hy : y ∈ frontier Y)
    (h₁ : InPatch Y ν R y x₁ t₁) (h₂ : InPatch Y ν R y x₂ t₂) :
    |t₂ - t₁| ≤ ‖x₂ - x₁‖ := by
  have hR := h.pos
  have hstar := h.patch_star hy h₁ h₂
  have hsq := h.patch_norm_sq hy h₁ h₂
  set n := ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖ with hn
  set U := ‖x₂ - x₁‖ with hU
  set V := |t₂ - t₁| with hV
  have hn0 : 0 ≤ n := norm_nonneg _
  have hU0 : 0 ≤ U := norm_nonneg _
  have hV0 : 0 ≤ V := abs_nonneg _
  have hnUV : n ≤ U + V := by
    apply le_of_sq_le_sq_of_nonneg (by positivity)
    nlinarith
  have hUb : U ≤ 7*R/20 := by
    have := norm_sub_le x₂ x₁
    linarith [h₁.2.1, h₂.2.1]
  have hVb : V ≤ R/10 := by
    have := abs_sub (t₂) (t₁)
    linarith [h₁.2.2.1, h₂.2.2.1]
  have hnR : n ≤ 9*R/20 := by linarith
  have hn2 : n^2 ≤ n * (9*R/20) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hnR hn0
  have h1 : R * V ≤ R * ((401/1000) * n) := by nlinarith
  have h2 : V ≤ (401/1000) * n := le_of_mul_le_mul_left h1 hR
  linarith

/-- **Uniqueness.** Over one horizontal vector the patch has one point. -/
theorem patch_unique {y x : E} {t₁ t₂ : ℝ} (hy : y ∈ frontier Y)
    (h₁ : InPatch Y ν R y x t₁) (h₂ : InPatch Y ν R y x t₂) : t₂ = t₁ := by
  have hc := h.patch_crude hy h₁ h₂
  rw [sub_self, norm_zero] at hc
  have := abs_nonneg (t₂ - t₁)
  have h0 : |t₂ - t₁| = 0 := le_antisymm hc this
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- **Slope at small scale.** For horizontal separation at most `R/500` the
heights differ by at most `2/11` of it. -/
theorem patch_local {y x₁ x₂ : E} {t₁ t₂ : ℝ} (hy : y ∈ frontier Y)
    (h₁ : InPatch Y ν R y x₁ t₁) (h₂ : InPatch Y ν R y x₂ t₂)
    (hclose : ‖x₂ - x₁‖ ≤ R/500) : |t₂ - t₁| ≤ (2/11) * ‖x₂ - x₁‖ := by
  have hR := h.pos
  have hstar := h.patch_star hy h₁ h₂
  have hsq := h.patch_norm_sq hy h₁ h₂
  have hcr := h.patch_crude hy h₁ h₂
  set n := ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖ with hn
  set U := ‖x₂ - x₁‖ with hU
  set V := |t₂ - t₁| with hV
  have hn0 : 0 ≤ n := norm_nonneg _
  have hU0 : 0 ≤ U := norm_nonneg _
  have hV0 : 0 ≤ V := abs_nonneg _
  have hn2U : n ≤ 2 * U := by
    apply le_of_sq_le_sq_of_nonneg (by positivity)
    nlinarith
  have hnR : n ≤ R/250 := by linarith
  have hn2 : n^2 ≤ n * (R/250) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hnR hn0
  have h1 : R * V ≤ R * ((89/500) * n) := by nlinarith
  have h2 : V ≤ (89/500) * n := le_of_mul_le_mul_left h1 hR
  have h3 : V^2 ≤ ((89/500) * n)^2 := pow_le_pow_left₀ hV0 h2 2
  have h4 : (11 * V)^2 ≤ (2 * U)^2 := by nlinarith
  have h5 := le_of_sq_le_sq_of_nonneg (by positivity : (0:ℝ) ≤ 2 * U) h4
  linarith

/-- **The local graph on the disc of radius `7R/40`.** In the tangent
coordinates at a boundary point `y` there is a height function `g` such that
`y + x + g x • ν y` is the unique boundary point of height at most `R/20`
over `x`, with `|g x| ≤ (20/39) ‖x‖² / R` and slope at most `2/11`. -/
theorem exists_localGraph {y : E} (hy : y ∈ frontier Y) :
    ∃ g : E → ℝ,
      (∀ x, inner ℝ x (ν y) = 0 → ‖x‖ ≤ 7*R/40 →
        InPatch Y ν R y x (g x) ∧ 39 * R * |g x| ≤ 20 * ‖x‖^2 ∧
        ∀ t : ℝ, InPatch Y ν R y x t → t = g x) ∧
      (∀ x₁, inner ℝ x₁ (ν y) = 0 → ‖x₁‖ ≤ 7*R/40 →
        ∀ x₂, inner ℝ x₂ (ν y) = 0 → ‖x₂‖ ≤ 7*R/40 →
          |g x₂ - g x₁| ≤ (2/11) * ‖x₂ - x₁‖) := by
  classical
  have hR := h.pos
  let D : Set E := {x | inner ℝ x (ν y) = 0 ∧ ‖x‖ ≤ 7*R/40}
  have hex : ∀ x : D, ∃ t : ℝ, |t| ≤ R/20 ∧ y + (x : E) + t • ν y ∈ frontier Y :=
    fun x => h.exists_height hy x.property.1 x.property.2
  choose g₀ hg₀ using hex
  let g : E → ℝ := fun x => if hx : x ∈ D then g₀ ⟨x, hx⟩ else 0
  have hg : ∀ x (hx : x ∈ D), InPatch Y ν R y x (g x) := by
    intro x hx
    have he : g x = g₀ ⟨x, hx⟩ := by simp only [g, hx, ↓reduceDIte]
    rw [he]
    exact ⟨hx.1, hx.2, (hg₀ ⟨x, hx⟩).1, (hg₀ ⟨x, hx⟩).2⟩
  have hD : Convex ℝ D := by
    intro a ha b hb s t hs ht hst
    refine ⟨?_, ?_⟩
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha.1, hb.1]
      ring
    · calc ‖s • a + t • b‖ ≤ ‖s • a‖ + ‖t • b‖ := norm_add_le _ _
        _ = s * ‖a‖ + t * ‖b‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
            abs_of_nonneg ht]
        _ ≤ s * (7*R/40) + t * (7*R/40) :=
          add_le_add (mul_le_mul_of_nonneg_left ha.2 hs) (mul_le_mul_of_nonneg_left hb.2 ht)
        _ = 7*R/40 := by rw [← add_mul, hst, one_mul]
  refine ⟨g, ?_, ?_⟩
  · intro x hx hxn
    have hp := hg x ⟨hx, hxn⟩
    exact ⟨hp, h.patch_height hy hp, fun t ht => h.patch_unique hy hp ht⟩
  · intro x₁ hx₁ hn₁ x₂ hx₂ hn₂
    exact lipschitz_of_local hD (δ := R/500) (by positivity)
      (fun a ha b hb hab => h.patch_local hy (hg a ha) (hg b hb) hab)
      x₁ ⟨hx₁, hn₁⟩ x₂ ⟨hx₂, hn₂⟩

/-- **Distortion of the normal offset map.** For patch points `p₁`, `p₂`
whose heights satisfy the slope bound, and offsets of size at most `R/6`,
the map `(x, t) ↦ p(x) + t • ν (p x)` differs from `(x, t) ↦ y + x + t • ν y`
by a map of Lipschitz constant `2/5`. -/
theorem offset_distortion {y x₁ x₂ : E} {s₁ s₂ t₁ t₂ : ℝ} (hy : y ∈ frontier Y)
    (h₁ : InPatch Y ν R y x₁ s₁) (h₂ : InPatch Y ν R y x₂ s₂)
    (hslope : |s₂ - s₁| ≤ (2/11) * ‖x₂ - x₁‖)
    (ht₂ : |t₂| ≤ R/6) :
    ‖((y + x₂ + s₂ • ν y) + t₂ • ν (y + x₂ + s₂ • ν y)) -
        ((y + x₁ + s₁ • ν y) + t₁ • ν (y + x₁ + s₁ • ν y)) -
        ((x₂ - x₁) + (t₂ - t₁) • ν y)‖ ≤
      (2/5) * ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖ := by
  have hR := h.pos
  have hν := h.unit y hy
  set p₁ : E := y + x₁ + s₁ • ν y with hp₁
  set p₂ : E := y + x₂ + s₂ • ν y with hp₂
  set U := ‖x₂ - x₁‖ with hU
  set W := |t₂ - t₁| with hW
  have hU0 : 0 ≤ U := norm_nonneg _
  have hW0 : 0 ≤ W := abs_nonneg _
  have hlin : ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖^2 = U^2 + W^2 := by
    rw [norm_add_smul_sq hν (by rw [inner_sub_left, h₂.1, h₁.1, sub_zero]), sq_abs]
  have hpp : ‖p₂ - p₁‖^2 = U^2 + |s₂ - s₁|^2 := by
    have e : p₂ - p₁ = (x₂ - x₁) + (s₂ - s₁) • ν y := by
      rw [hp₁, hp₂]
      module
    rw [e]
    exact h.patch_norm_sq hy h₁ h₂
  have hppU : ‖p₂ - p₁‖ ≤ (51/50) * U := by
    apply le_of_sq_le_sq_of_nonneg (by positivity)
    have hs2 : |s₂ - s₁|^2 ≤ ((2/11) * U)^2 := pow_le_pow_left₀ (abs_nonneg _) hslope 2
    nlinarith
  have hνν : R * ‖ν p₂ - ν p₁‖ ≤ ‖p₂ - p₁‖ := h.normal_sub_le h₂.2.2.2 h₁.2.2.2
  have hνy : ‖ν p₁ - ν y‖ ≤ 22/125 := h.patch_normal hy h₁
  have e : (p₂ + t₂ • ν p₂) - (p₁ + t₁ • ν p₁) - ((x₂ - x₁) + (t₂ - t₁) • ν y) =
      (s₂ - s₁) • ν y + t₂ • (ν p₂ - ν p₁) + (t₂ - t₁) • (ν p₁ - ν y) := by
    rw [hp₁, hp₂]
    module
  rw [e]
  have hb1 : ‖(s₂ - s₁) • ν y‖ ≤ (2/11) * U := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
    exact hslope
  have hb2 : ‖t₂ • (ν p₂ - ν p₁)‖ ≤ (17/100) * U := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |t₂| * ‖ν p₂ - ν p₁‖ ≤ (R/6) * ‖ν p₂ - ν p₁‖ :=
      mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _)
    nlinarith
  have hb3 : ‖(t₂ - t₁) • (ν p₁ - ν y)‖ ≤ (22/125) * W := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hνy hW0
  have htot : ‖(s₂ - s₁) • ν y + t₂ • (ν p₂ - ν p₁) + (t₂ - t₁) • (ν p₁ - ν y)‖ ≤
      (387/1100) * U + (22/125) * W := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le ((s₂ - s₁) • ν y) (t₂ • (ν p₂ - ν p₁))
    linarith
  apply le_of_sq_le_sq_of_nonneg (by positivity)
  have hsq : ‖(s₂ - s₁) • ν y + t₂ • (ν p₂ - ν p₁) + (t₂ - t₁) • (ν p₁ - ν y)‖^2 ≤
      ((387/1100) * U + (22/125) * W)^2 := pow_le_pow_left₀ (norm_nonneg _) htot 2
  rw [mul_pow, hlin]
  nlinarith [sq_nonneg ((22/125) * U - (387/1100) * W)]

/-- The offset map is injective where its distortion is controlled: equal
offset points have equal horizontal part and equal offset. -/
theorem offset_injective {y x₁ x₂ : E} {s₁ s₂ t₁ t₂ : ℝ} (hy : y ∈ frontier Y)
    (h₁ : InPatch Y ν R y x₁ s₁) (h₂ : InPatch Y ν R y x₂ s₂)
    (hslope : |s₂ - s₁| ≤ (2/11) * ‖x₂ - x₁‖) (ht₂ : |t₂| ≤ R/6)
    (heq : (y + x₂ + s₂ • ν y) + t₂ • ν (y + x₂ + s₂ • ν y) =
      (y + x₁ + s₁ • ν y) + t₁ • ν (y + x₁ + s₁ • ν y)) :
    x₂ = x₁ ∧ t₂ = t₁ := by
  have hd := h.offset_distortion (t₁ := t₁) hy h₁ h₂ hslope ht₂
  rw [heq, sub_self, zero_sub, norm_neg] at hd
  have hn0 : ‖(x₂ - x₁) + (t₂ - t₁) • ν y‖ = 0 := by
    have := norm_nonneg ((x₂ - x₁) + (t₂ - t₁) • ν y)
    linarith
  have hsq := norm_add_smul_sq (h.unit y hy)
    (show inner ℝ (x₂ - x₁) (ν y) = 0 by rw [inner_sub_left, h₂.1, h₁.1, sub_zero]) (t₂ - t₁)
  rw [hn0] at hsq
  have hx0 : ‖x₂ - x₁‖^2 = 0 := by nlinarith [sq_nonneg ‖x₂ - x₁‖, sq_nonneg (t₂ - t₁)]
  have ht0 : (t₂ - t₁)^2 = 0 := by nlinarith [sq_nonneg ‖x₂ - x₁‖, sq_nonneg (t₂ - t₁)]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hx0)),
    sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ht0)⟩

end TwoSidedBalls

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.exists_mem_frontier_of_path,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.lipschitz_of_local,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.two_mul_inner_le,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.normal_sub_le,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.exists_height,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.patch_local,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.exists_localGraph,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.offset_distortion,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraph.TwoSidedBalls.offset_injective] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
