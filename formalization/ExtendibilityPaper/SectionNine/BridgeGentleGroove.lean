import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! The profile of a gentle groove.

A smooth function `P` which vanishes on the nonpositive reals, is the
identity from some `b > 0` on, and satisfies `0 ≤ P x ≤ max x 0`, cannot
have its derivative in `[0, 1]` throughout. A groove profile with band `b`
and tilt `ε` is such a function with derivative in `[-ε, 1 + ε]`. This file
constructs one for every `b > 0` and `ε > 0`.

The switch `switch v` is zero for `v ≤ 1` and one for `v ≥ 2`. The branch
correction `branch v = v * switch v` is zero for `v ≤ 1` and the identity
for `v ≥ 2`. Its derivative is zero or one off `[1, 2]` and lies in
`[-overshoot, 1 + overshoot]` there. The copy at scale `c` is
`c * branch (x / c)`, with transition interval `[c, 2 c]` and the same
bounds on the derivative. The scales `r / 4 ^ j` have pairwise disjoint
transition intervals, so at each point at most one of the derivatives of
`N` copies leaves `[0, 1]`. The average `profile r N` of the `N` copies
therefore has derivative in `[-overshoot / N, 1 + overshoot / N]`. It
vanishes up to `r / 4 ^ N` and is the identity from `2 r` on.

For the diagonal graph of a corner, `grooveGraph P s = s + 2 * P (-s)`
satisfies `s ≤ grooveGraph P s ≤ |s|`, equals `|s|` for `s ≥ 0` and for
`s ≤ -b`, and has derivative of absolute value at most `1 + 2 ε`. The body
under this graph is contained in the raw corner `h ≤ |s|`, so the groove
removes material and adds none. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
namespace GentleGroove

/-! ### The switch and the branch correction -/

/-- The switch: zero up to one, and one from two on. -/
def switch (v : ℝ) : ℝ := Real.smoothTransition (v - 1)

theorem contDiff_switch : ContDiff ℝ ∞ switch :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem switch_of_le {v : ℝ} (h : v ≤ 1) : switch v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem switch_of_ge {v : ℝ} (h : 2 ≤ v) : switch v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem switch_nonneg (v : ℝ) : 0 ≤ switch v := Real.smoothTransition.nonneg _

theorem switch_le_one (v : ℝ) : switch v ≤ 1 := Real.smoothTransition.le_one _

/-- The branch correction at unit scale. -/
def branch (v : ℝ) : ℝ := v * switch v

theorem contDiff_branch : ContDiff ℝ ∞ branch := contDiff_id.mul contDiff_switch

theorem branch_of_le {v : ℝ} (h : v ≤ 1) : branch v = 0 := by
  rw [branch,switch_of_le h,mul_zero]

theorem branch_of_ge {v : ℝ} (h : 2 ≤ v) : branch v = v := by
  rw [branch,switch_of_ge h,mul_one]

theorem branch_nonneg (v : ℝ) : 0 ≤ branch v := by
  rcases le_total v 1 with h|h
  · rw [branch_of_le h]
  · exact mul_nonneg (by linarith) (switch_nonneg v)

theorem branch_le {v : ℝ} (h : 0 ≤ v) : branch v ≤ v := by
  have := mul_le_mul_of_nonneg_left (switch_le_one v) h
  rw [mul_one] at this
  exact this

theorem deriv_branch_of_lt {v : ℝ} (h : v < 1) : deriv branch v = 0 := by
  have eq : branch =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
    filter_upwards [Iio_mem_nhds h] with w hw using branch_of_le (le_of_lt hw)
  rw [eq.deriv_eq,deriv_const]

theorem deriv_branch_of_gt {v : ℝ} (h : 2 < v) : deriv branch v = 1 := by
  have eq : branch =ᶠ[𝓝 v] fun w => w := by
    filter_upwards [Ioi_mem_nhds h] with w hw using branch_of_ge (le_of_lt hw)
  rw [eq.deriv_eq]
  exact deriv_id v

theorem exists_overshoot :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, -M ≤ deriv branch v ∧ deriv branch v ≤ 1 + M := by
  have cont : Continuous (deriv branch) := contDiff_branch.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ :=
    (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨|B|,abs_nonneg B,fun v => ?_⟩
  have B0 := abs_nonneg B
  by_cases h1 : v < 1
  · rw [deriv_branch_of_lt h1]
    constructor <;> linarith
  · by_cases h2 : 2 < v
    · rw [deriv_branch_of_gt h2]
      constructor <;> linarith
    · have bound := hB v ⟨not_lt.mp h1,not_lt.mp h2⟩
      rw [Real.norm_eq_abs] at bound
      obtain ⟨lo,hi⟩ := abs_le.mp (bound.trans (le_abs_self B))
      constructor <;> linarith

/-- The overshoot of the derivative of the branch correction. -/
def overshoot : ℝ := exists_overshoot.choose

theorem overshoot_nonneg : 0 ≤ overshoot := exists_overshoot.choose_spec.1

theorem deriv_branch_bounds (v : ℝ) :
    -overshoot ≤ deriv branch v ∧ deriv branch v ≤ 1 + overshoot :=
  exists_overshoot.choose_spec.2 v

/-! ### Geometrically spaced copies -/

/-- The scale of the copy of index `j`. -/
def scale (r : ℝ) (j : ℕ) : ℝ := r / 4 ^ j

theorem scale_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < scale r j := div_pos hr (by positivity)

theorem scale_le {r : ℝ} (hr : 0 < r) (j : ℕ) : scale r j ≤ r :=
  div_le_self hr.le (one_le_pow₀ (by norm_num))

theorem scale_antitone {r : ℝ} (hr : 0 < r) {j k : ℕ} (h : j ≤ k) : scale r k ≤ scale r j :=
  div_le_div_of_nonneg_left hr.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem scale_succ (r : ℝ) (j : ℕ) : 4 * scale r (j + 1) = scale r j := by
  unfold scale
  rw [pow_succ]
  field_simp

/-- Distinct scales differ by a factor of at least four. -/
theorem four_mul_scale_le {r : ℝ} (hr : 0 < r) {j k : ℕ} (h : j < k) :
    4 * scale r k ≤ scale r j := by
  have step := scale_antitone hr (Nat.succ_le_of_lt h)
  have := scale_succ r j
  linarith

/-- The copy of the branch correction at scale `c`. -/
def branchAt (c x : ℝ) : ℝ := c * branch (x / c)

theorem contDiff_branchAt (c : ℝ) : ContDiff ℝ ∞ (branchAt c) :=
  contDiff_const.mul (contDiff_branch.comp (contDiff_id.div_const c))

theorem branchAt_of_le {c x : ℝ} (hc : 0 < c) (h : x ≤ c) : branchAt c x = 0 := by
  rw [branchAt,branch_of_le ((div_le_one hc).mpr h),mul_zero]

theorem branchAt_of_ge {c x : ℝ} (hc : 0 < c) (h : 2 * c ≤ x) : branchAt c x = x := by
  rw [branchAt,branch_of_ge ((le_div_iff₀ hc).mpr h)]
  field_simp

theorem branchAt_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ branchAt c x :=
  mul_nonneg hc.le (branch_nonneg _)

theorem branchAt_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : branchAt c x ≤ x := by
  have := mul_le_mul_of_nonneg_left (branch_le (div_nonneg hx hc.le)) hc.le
  rwa [mul_div_cancel₀ x hc.ne'] at this

theorem hasDerivAt_branchAt {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (branchAt c) (deriv branch (x / c)) x := by
  have inner : HasDerivAt (fun x : ℝ => x / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have outer : HasDerivAt branch (deriv branch (x / c)) (x / c) :=
    ((contDiff_branch.differentiable (by simp)) (x / c)).hasDerivAt
  have comp := (HasDerivAt.comp x outer inner).const_mul c
  have eq : c * (deriv branch (x / c) * (1 / c)) = deriv branch (x / c) := by
    field_simp
  rw [eq] at comp
  exact comp

/-- At each point at most one copy is in its transition interval. -/
theorem exists_exceptional {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∃ j₀ : ℕ, ∀ k : ℕ, k ≠ j₀ → x / scale r k < 1 ∨ 2 < x / scale r k := by
  by_cases ex : ∃ j : ℕ, 1 ≤ x / scale r j ∧ x / scale r j ≤ 2
  · obtain ⟨j₀,lo,hi⟩ := ex
    refine ⟨j₀,fun k hk => ?_⟩
    by_contra both
    obtain ⟨klo,khi⟩ := not_or.mp both
    have klo' := not_lt.mp klo
    have khi' := not_lt.mp khi
    have p₀ := scale_pos hr j₀
    have pk := scale_pos hr k
    have a₀ : scale r j₀ ≤ x := (one_le_div p₀).mp lo
    have b₀ : x ≤ 2 * scale r j₀ := (div_le_iff₀ p₀).mp hi
    have ak : scale r k ≤ x := (one_le_div pk).mp klo'
    have bk : x ≤ 2 * scale r k := (div_le_iff₀ pk).mp khi'
    rcases Nat.lt_or_gt_of_ne hk with lt|gt
    · have := four_mul_scale_le hr lt
      linarith
    · have := four_mul_scale_le hr gt
      linarith
  · refine ⟨0,fun k _ => ?_⟩
    by_contra both
    obtain ⟨klo,khi⟩ := not_or.mp both
    exact ex ⟨k,not_lt.mp klo,not_lt.mp khi⟩

/-! ### The averaged profile -/

/-- The average of `N` copies of the branch correction at the scales
`r, r / 4, …, r / 4 ^ (N - 1)`. -/
def profile (r : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, branchAt (scale r j) x) / N

theorem contDiff_profile (r : ℝ) (N : ℕ) : ContDiff ℝ ∞ (profile r N) :=
  (ContDiff.sum (fun j _ => contDiff_branchAt (scale r j))).div_const _

theorem profile_nonneg {r : ℝ} (hr : 0 < r) (N : ℕ) (x : ℝ) : 0 ≤ profile r N x :=
  div_nonneg (Finset.sum_nonneg fun j _ => branchAt_nonneg (scale_pos hr j) x) (Nat.cast_nonneg N)

/-- The profile vanishes up to the smallest scale. -/
theorem profile_eq_zero {r : ℝ} (hr : 0 < r) {N : ℕ} {x : ℝ} (h : x ≤ r / 4 ^ N) :
    profile r N x = 0 := by
  have terms : ∀ j ∈ Finset.range N, branchAt (scale r j) x = 0 := fun j hj =>
    branchAt_of_le (scale_pos hr j)
      (h.trans (scale_antitone hr (Finset.mem_range.mp hj).le))
  rw [profile,Finset.sum_eq_zero terms,zero_div]

theorem profile_of_nonpos {r : ℝ} (hr : 0 < r) (N : ℕ) {x : ℝ} (h : x ≤ 0) :
    profile r N x = 0 :=
  profile_eq_zero hr (h.trans (div_pos hr (by positivity)).le)

/-- The profile is the identity from twice the largest scale on. -/
theorem profile_eq_self {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) {x : ℝ} (h : 2 * r ≤ x) :
    profile r N x = x := by
  have terms : ∀ j ∈ Finset.range N, branchAt (scale r j) x = x := fun j _ =>
    branchAt_of_ge (scale_pos hr j) (by linarith [scale_le hr j])
  have cast : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [profile,Finset.sum_congr rfl terms,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem profile_le {r : ℝ} (hr : 0 < r) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) : profile r N x ≤ x := by
  rcases Nat.eq_zero_or_pos N with rfl|hN
  · simpa [profile] using hx
  · have cast : (0:ℝ) < N := Nat.cast_pos.mpr hN
    have sum : ∑ j ∈ Finset.range N, branchAt (scale r j) x ≤ N * x := by
      have := Finset.sum_le_sum (s:=Finset.range N)
        (fun j _ => branchAt_le (x:=x) (scale_pos hr j) hx)
      rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at this
    rw [profile,div_le_iff₀ cast]
    linarith

theorem hasDerivAt_profile {r : ℝ} (hr : 0 < r) (N : ℕ) (x : ℝ) :
    HasDerivAt (profile r N)
      ((∑ j ∈ Finset.range N, deriv branch (x / scale r j)) / N) x :=
  (HasDerivAt.fun_sum fun j _ => hasDerivAt_branchAt (scale_pos hr j) x).div_const _

/-- The derivative of the average of `N` copies leaves `[0, 1]` by at most
the `N`-th part of the overshoot. -/
theorem deriv_profile_bounds {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    -(overshoot / N) ≤ deriv (profile r N) x ∧ deriv (profile r N) x ≤ 1 + overshoot / N := by
  classical
  have cast : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have M0 := overshoot_nonneg
  obtain ⟨j₀,rest⟩ := exists_exceptional hr x
  have lower : ∀ j ∈ Finset.range N,
      -(if j = j₀ then overshoot else 0) ≤ deriv branch (x / scale r j) := by
    intro j _
    by_cases hj : j = j₀
    · simp only [hj,↓reduceIte]
      exact (deriv_branch_bounds _).1
    · simp only [hj,↓reduceIte,neg_zero]
      rcases rest j hj with lt|gt
      · rw [deriv_branch_of_lt lt]
      · rw [deriv_branch_of_gt gt]
        norm_num
  have upper : ∀ j ∈ Finset.range N,
      deriv branch (x / scale r j) ≤ 1 + (if j = j₀ then overshoot else 0) := by
    intro j _
    by_cases hj : j = j₀
    · simp only [hj,↓reduceIte]
      exact (deriv_branch_bounds _).2
    · simp only [hj,↓reduceIte,add_zero]
      rcases rest j hj with lt|gt
      · rw [deriv_branch_of_lt lt]
        norm_num
      · rw [deriv_branch_of_gt gt]
  have one : (∑ j ∈ Finset.range N, if j = j₀ then overshoot else 0) ≤ overshoot := by
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact M0
  have sumLower := Finset.sum_le_sum lower
  have sumUpper := Finset.sum_le_sum upper
  rw [Finset.sum_neg_distrib] at sumLower
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    at sumUpper
  rw [(hasDerivAt_profile hr N x).deriv]
  constructor
  · rw [← neg_div,div_le_div_iff_of_pos_right cast]
    linarith
  · rw [show 1 + overshoot / N = (N + overshoot) / N by field_simp,
      div_le_div_iff_of_pos_right cast]
    linarith

/-! ### Groove profiles -/

/-- A groove profile with band `b` and tilt `ε`: a smooth function which
vanishes on the nonpositive reals, is the identity from `b` on, lies
between zero and the positive part, and has derivative in `[-ε, 1 + ε]`. -/
structure GrooveProfile (P : ℝ → ℝ) (b ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  nonneg : ∀ x, 0 ≤ P x
  le_self : ∀ x, 0 ≤ x → P x ≤ x
  eq_zero : ∀ x, x ≤ 0 → P x = 0
  eq_self : ∀ x, b ≤ x → P x = x
  deriv_lower : ∀ x, -ε ≤ deriv P x
  deriv_upper : ∀ x, deriv P x ≤ 1 + ε

theorem GrooveProfile.mono {P : ℝ → ℝ} {b b' ε ε' : ℝ} (H : GrooveProfile P b ε) (hb : b ≤ b')
    (hε : ε ≤ ε') : GrooveProfile P b' ε' where
  smooth := H.smooth
  nonneg := H.nonneg
  le_self := H.le_self
  eq_zero := H.eq_zero
  eq_self x hx := H.eq_self x (hb.trans hx)
  deriv_lower x := (neg_le_neg hε).trans (H.deriv_lower x)
  deriv_upper x := (H.deriv_upper x).trans (by linarith)

/-- A groove profile is strictly below the identity at arbitrarily small
positive arguments: its derivative at zero is zero. -/
theorem GrooveProfile.exists_lt {P : ℝ → ℝ} {b ε : ℝ} (H : GrooveProfile P b ε) {c : ℝ}
    (hc : 0 < c) : ∃ x : ℝ, 0 < x ∧ x < c ∧ P x < x := by
  by_contra none
  have id1 : ∀ x ∈ Ioo (0:ℝ) c, P x = x := fun x hx =>
    le_antisymm (H.le_self x hx.1.le) (not_lt.mp fun lt => none ⟨x,hx.1,hx.2,lt⟩)
  have id0 : P 0 = 0 := H.eq_zero 0 le_rfl
  have d := (H.smooth.differentiable (by simp)) 0
  have dl : HasDerivWithinAt P 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0:ℝ)).congr (fun x hx => H.eq_zero x hx) id0
  have dr : HasDerivWithinAt P 1 (Ici 0) 0 := by
    refine (hasDerivWithinAt_id (0:ℝ) (Ici 0)).congr_of_eventuallyEq ?_ id0
    filter_upwards [inter_mem_nhdsWithin (Ici (0:ℝ)) (Iio_mem_nhds hc)] with x hx
    rcases (mem_Ici.mp hx.1).eq_or_lt with eq|pos
    · rw [← eq,id0]
      rfl
    · exact id1 x ⟨pos,hx.2⟩
  have a := (uniqueDiffWithinAt_Iic (0:ℝ)).eq_deriv _ d.hasDerivAt.hasDerivWithinAt dl
  have e := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ d.hasDerivAt.hasDerivWithinAt dr
  exact zero_ne_one' ℝ (a.symm.trans e)

/-- The band of a groove profile is positive. -/
theorem GrooveProfile.band_pos {P : ℝ → ℝ} {b ε : ℝ} (H : GrooveProfile P b ε) : 0 < b := by
  by_contra h
  obtain ⟨x,pos,-,lt⟩ := H.exists_lt one_pos
  exact lt.ne (H.eq_self x ((not_lt.mp h).trans pos.le))

/-- The averaged profile is a groove profile with band `2 r` and tilt
`overshoot / N`. -/
theorem grooveProfile_profile {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) :
    GrooveProfile (profile r N) (2 * r) (overshoot / N) where
  smooth := contDiff_profile r N
  nonneg := profile_nonneg hr N
  le_self _ hx := profile_le hr N hx
  eq_zero _ hx := profile_of_nonpos hr N hx
  eq_self _ hx := profile_eq_self hr hN hx
  deriv_lower x := (deriv_profile_bounds hr hN x).1
  deriv_upper x := (deriv_profile_bounds hr hN x).2

/-- The number of copies for a prescribed tilt. -/
theorem exists_count {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N → overshoot / N ≤ ε := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (overshoot / ε)
  have pos : (0:ℝ) < N₀ := (div_nonneg overshoot_nonneg hε.le).trans_lt hN₀
  refine ⟨N₀,Nat.cast_pos.mp pos,fun N hN => ?_⟩
  have le : (N₀:ℝ) ≤ N := Nat.cast_le.mpr hN
  have Npos : (0:ℝ) < N := pos.trans_le le
  rw [div_le_iff₀ Npos]
  have := (div_lt_iff₀ hε).mp hN₀
  nlinarith

/-- Groove profiles exist with arbitrarily small band and tilt. -/
theorem exists_grooveProfile {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) : ∃ P : ℝ → ℝ, GrooveProfile P b ε := by
  obtain ⟨N₀,hN₀,small⟩ := exists_count hε
  exact ⟨profile (b / 2) N₀,(grooveProfile_profile (half_pos hb) hN₀).mono (by linarith)
    (small N₀ le_rfl)⟩

/-! ### The diagonal graph -/

/-- The diagonal graph of the groove. The raw corner is the graph of the
absolute value. -/
def grooveGraph (P : ℝ → ℝ) (s : ℝ) : ℝ := s + 2 * P (-s)

section Graph
variable {P : ℝ → ℝ} {b ε : ℝ}

theorem contDiff_grooveGraph (H : GrooveProfile P b ε) : ContDiff ℝ ∞ (grooveGraph P) :=
  contDiff_id.add (contDiff_const.mul (H.smooth.comp contDiff_neg))

/-- The graph stays above the extended first face. -/
theorem le_grooveGraph (H : GrooveProfile P b ε) (s : ℝ) : s ≤ grooveGraph P s := by
  have := H.nonneg (-s)
  unfold grooveGraph
  linarith

/-- The graph stays below the raw corner: the groove removes material. -/
theorem grooveGraph_le_abs (H : GrooveProfile P b ε) (s : ℝ) : grooveGraph P s ≤ |s| := by
  unfold grooveGraph
  rcases le_total 0 s with h|h
  · rw [H.eq_zero (-s) (by linarith),abs_of_nonneg h]
    linarith
  · have := H.le_self (-s) (by linarith)
    rw [abs_of_nonpos h]
    linarith

/-- The graph is the raw corner off the band `(-b, 0)`. -/
theorem grooveGraph_eq_abs (H : GrooveProfile P b ε) {s : ℝ} (h : 0 ≤ s ∨ s ≤ -b) :
    grooveGraph P s = |s| := by
  unfold grooveGraph
  rcases h with h|h
  · rw [H.eq_zero (-s) (by linarith),abs_of_nonneg h]
    ring
  · rw [H.eq_self (-s) (by linarith),abs_of_nonpos (by linarith [H.band_pos])]
    ring

/-- The groove is not empty: the graph is strictly below the raw corner at
points arbitrarily close to the corner. -/
theorem exists_grooveGraph_lt_abs (H : GrooveProfile P b ε) {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, -c < s ∧ s < 0 ∧ grooveGraph P s < |s| := by
  obtain ⟨x,pos,small,lt⟩ := H.exists_lt hc
  refine ⟨-x,by linarith,by linarith,?_⟩
  rw [grooveGraph,neg_neg,abs_neg,abs_of_pos pos]
  linarith

theorem hasDerivAt_grooveGraph (H : GrooveProfile P b ε) (s : ℝ) :
    HasDerivAt (grooveGraph P) (1 - 2 * deriv P (-s)) s := by
  have dP : HasDerivAt P (deriv P (-s)) (-s) :=
    ((H.smooth.differentiable (by simp)) (-s)).hasDerivAt
  have inner : HasDerivAt (fun s : ℝ => -s) (-1) s := (hasDerivAt_id s).neg
  have sum := (hasDerivAt_id s).add ((HasDerivAt.comp s dP inner).const_mul 2)
  have eq : (1:ℝ) + 2 * (deriv P (-s) * -1) = 1 - 2 * deriv P (-s) := by ring
  rw [eq] at sum
  exact sum

/-- The slope of the graph exceeds one by at most twice the tilt. -/
theorem abs_deriv_grooveGraph_le (H : GrooveProfile P b ε) (s : ℝ) :
    |deriv (grooveGraph P) s| ≤ 1 + 2 * ε := by
  rw [(hasDerivAt_grooveGraph H s).deriv,abs_le]
  have lo := H.deriv_lower (-s)
  have hi := H.deriv_upper (-s)
  constructor <;> linarith

/-- The defining function `v - P (v - u)` of the groove in two face
coordinates `u`, `v` is half the height `u + v` above the diagonal graph
over `u - v`. -/
theorem sub_profile_eq_graph (P : ℝ → ℝ) (u v : ℝ) :
    v - P (v - u) = ((u + v) - grooveGraph P (u - v)) / 2 := by
  unfold grooveGraph
  rw [neg_sub]
  ring

end Graph
end GentleGroove
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.deriv_profile_bounds,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.grooveProfile_profile,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.exists_grooveProfile,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.grooveGraph_le_abs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.grooveGraph_eq_abs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.exists_grooveGraph_lt_abs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.abs_deriv_grooveGraph_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
