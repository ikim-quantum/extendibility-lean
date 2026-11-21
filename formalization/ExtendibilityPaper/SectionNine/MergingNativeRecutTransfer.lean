import ExtendibilityPaper.SectionNine.MergingNativeRecutMotion

/-!
# The re-cut motion of a product chart

A chart `e` of the ambient space whose source is a product `H × (-η,η)`, a
drop profile with plateau `[-k,k]` and ramps of scale `w` supported in
`(-η,η)`, a weight `ν` on `H` equal to one on the closed ball of radius `R`
and to zero off the closed ball of radius `R'`, and a drop `0 ≤ ℓ ≤ 7w/4`
(`RecutData`). The re-cut motion `recutMotion e ν k w ℓ` is the vertical
shear `(v,t) ↦ (v, t - ν v · recutDrop k w ℓ t)` in the chart and the
identity off its target.

* `RecutData.contDiffAt`, `RecutData.regular`, `RecutData.injective`: the
  motion is smooth and injective with injective differential on the whole
  ambient space.
* `RecutData.mem_image_column`: over the ball of radius `R` the image of a
  set `S` at height `t` is `S` at the height `t'` with
  `t' - recutDrop k w ℓ t' = t`.
* `RecutData.mem_image_band`, `RecutData.mem_image_low`,
  `RecutData.not_mem_image_high`: for `-k ≤ t + ℓ ≤ k` that height is
  `t + ℓ`; for `t ≤ -k - ℓ` it is at most `-k`; for `k - ℓ ≤ t` it is at
  least `k`.
* `RecutData.bijective`, `RecutData.eq_self`,
  `RecutData.image_eq_of_saturated`: the motion is a bijection of the
  ambient space, the identity off the closed cylinder of radius `R'`, and it
  preserves every set which is a union of fibers of that cylinder.
* `RecutData.mem_image_off`: off the closed cylinder
  `e '' (closedBall 0 R × [-(k + 4w),k + 4w])` the image of `S` is `S`, for
  every `S` containing the annular part `R < ‖v‖ ≤ R'` of the cylinder.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Function Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

/-! ### The shifted height -/

section Height
variable {k w ℓ : ℝ}

/-- The height `t + ℓ` is lowered to `t` when it is on the plateau of the
drop. -/
theorem recutShift_eq_iff (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hℓw : ℓ ≤ 7/4*w) {t : ℝ}
    (lo : -k ≤ t + ℓ) (hi : t + ℓ ≤ k) {t' : ℝ} :
    t' - recutDrop k w ℓ t' = t ↔ t' = t + ℓ := by
  have mono := recutShift_strictMono (k := k) hw hℓ hℓw (θ := 1) zero_le_one le_rfl
  have plateau : recutDrop k w ℓ (t + ℓ) = ℓ := recutDrop_of_mem hw lo hi
  constructor
  · intro eq
    apply mono.injective
    change t' - 1 * recutDrop k w ℓ t' = t + ℓ - 1 * recutDrop k w ℓ (t + ℓ)
    rw [plateau]
    linarith
  · rintro rfl
    rw [plateau]
    ring

/-- A height whose shifted height is at most `-k - ℓ` is at most `-k`. -/
theorem recutShift_le_plateau (hw : 0 < w) (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) (hℓw : ℓ ≤ 7/4*w)
    {t' : ℝ} (low : t' - recutDrop k w ℓ t' ≤ -k - ℓ) : t' ≤ -k := by
  have mono := recutShift_strictMono (k := k) hw hℓ hℓw (θ := 1) zero_le_one le_rfl
  have plateau : recutDrop k w ℓ (-k) = ℓ := recutDrop_of_mem hw le_rfl (by linarith)
  by_contra no
  have lt := mono (lt_of_not_ge no)
  change -k - 1 * recutDrop k w ℓ (-k) < t' - 1 * recutDrop k w ℓ t' at lt
  rw [plateau] at lt
  linarith

/-- A height whose shifted height is at least `k - ℓ` is at least `k`. -/
theorem recutShift_ge_plateau (hw : 0 < w) (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) (hℓw : ℓ ≤ 7/4*w)
    {t' : ℝ} (high : k - ℓ ≤ t' - recutDrop k w ℓ t') : k ≤ t' := by
  have mono := recutShift_strictMono (k := k) hw hℓ hℓw (θ := 1) zero_le_one le_rfl
  have plateau : recutDrop k w ℓ k = ℓ := recutDrop_of_mem hw (by linarith) le_rfl
  by_contra no
  have lt := mono (lt_of_not_ge no)
  change t' - 1 * recutDrop k w ℓ t' < k - 1 * recutDrop k w ℓ k at lt
  rw [plateau] at lt
  linarith

/-- A solution of the shifted height equation is between `t` and `t + ℓ`. -/
theorem recutShift_bounds (hw : 0 < w) (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) {t t' : ℝ}
    (eq : t' - recutDrop k w ℓ t' = t) : t ≤ t' ∧ t' ≤ t + ℓ := by
  have h0 := recutDrop_nonneg hw hk hℓ t'
  have h1 := recutDrop_le (k := k) (w := w) hℓ t'
  constructor <;> linarith

/-- Every height is the shifted height of a height between `t` and `t + ℓ`,
for every weight `θ` between zero and one. -/
theorem exists_recutShift_eq (hw : 0 < w) (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (t : ℝ) : ∃ t', t ≤ t' ∧ t' ≤ t + ℓ ∧ t' - θ * recutDrop k w ℓ t' = t := by
  have cont : ContinuousOn (fun x : ℝ => x - θ * recutDrop k w ℓ x) (Icc t (t + ℓ)) :=
    (continuous_id.sub (continuous_const.mul (contDiff_recutDrop k w ℓ).continuous)).continuousOn
  have mem : t ∈ Icc (t - θ * recutDrop k w ℓ t) (t + ℓ - θ * recutDrop k w ℓ (t + ℓ)) := by
    have a0 := recutDrop_nonneg hw hk hℓ t
    have b0 := recutDrop_nonneg hw hk hℓ (t + ℓ)
    have b1 := recutDrop_le (k := k) (w := w) hℓ (t + ℓ)
    constructor
    · nlinarith [mul_nonneg h0 a0]
    · nlinarith [mul_le_mul_of_nonneg_right h1 b0]
  obtain ⟨t',ht',eq⟩ := intermediate_value_Icc (by linarith) cont mem
  exact ⟨t',ht'.1,ht'.2,eq⟩

/-- A height in the support interval of the drop is the shifted height of a
height in that interval. -/
theorem exists_recutShift_eq_Icc (hw : 0 < w) (hk : 0 ≤ k) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (-(k + 4*w)) (k + 4*w)) :
    ∃ t' ∈ Icc (-(k + 4*w)) (k + 4*w), t' - θ * recutDrop k w ℓ t' = t := by
  have cont : ContinuousOn (fun x : ℝ => x - θ * recutDrop k w ℓ x)
      (Icc (-(k + 4*w)) (k + 4*w)) :=
    (continuous_id.sub (continuous_const.mul (contDiff_recutDrop k w ℓ).continuous)).continuousOn
  have lo : -(k + 4*w) - θ * recutDrop k w ℓ (-(k + 4*w)) = -(k + 4*w) := by
    rw [recutDrop_of_le hw hk le_rfl,mul_zero,sub_zero]
  have hi : k + 4*w - θ * recutDrop k w ℓ (k + 4*w) = k + 4*w := by
    rw [recutDrop_of_ge hw hk le_rfl,mul_zero,sub_zero]
  have mem : t ∈ Icc (-(k + 4*w) - θ * recutDrop k w ℓ (-(k + 4*w)))
      (k + 4*w - θ * recutDrop k w ℓ (k + 4*w)) := by
    rw [lo,hi]
    exact ht
  obtain ⟨t',ht',eq⟩ := intermediate_value_Icc (by linarith) cont mem
  exact ⟨t',ht',eq⟩

end Height

/-! ### The motion -/

section Motion
variable {Hy Y : Type*} [NormedAddCommGroup Hy] [NormedSpace ℝ Hy] [ProperSpace Hy]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The re-cut motion: the weighted vertical shear in the chart `e`. -/
def recutMotion (e : OpenPartialHomeomorph (Hy × ℝ) Y) (ν : Hy → ℝ) (k w ℓ : ℝ) : Y → Y :=
  chartMotion e (recutShear ν k w ℓ)

/-- The data of a re-cut: a smooth product chart of height `η`, a drop
profile with plateau `[-k,k]` and ramps of scale `w` supported in the chart,
a smooth weight between zero and one which is one on the ball of radius `R`
and zero off the ball of radius `R'`, and a drop `ℓ` between zero and
`7w/4`. -/
structure RecutData (e : OpenPartialHomeomorph (Hy × ℝ) Y) (ν : Hy → ℝ)
    (k w ℓ η R R' : ℝ) : Prop where
  src : e.source = univ ×ˢ Ioo (-η) η
  se : ContDiffOn ℝ ∞ e e.source
  si : ContDiffOn ℝ ∞ e.symm e.target
  immersion : ∀ p ∈ e.source, Injective (fderiv ℝ e p)
  hw : 0 < w
  hk : 0 ≤ k
  hη : k + 4*w < η
  hℓ : 0 ≤ ℓ
  hℓw : ℓ ≤ 7/4*w
  sν : ContDiff ℝ ∞ ν
  ν0 : ∀ v, 0 ≤ ν v
  ν1 : ∀ v, ν v ≤ 1
  one : ∀ v, ‖v‖ ≤ R → ν v = 1
  zero : ∀ v, R' ≤ ‖v‖ → ν v = 0

namespace RecutData
variable {e : OpenPartialHomeomorph (Hy × ℝ) Y} {ν : Hy → ℝ} {k w ℓ η R R' : ℝ}
  (P : RecutData e ν k w ℓ η R R')
include P

theorem mem_source {p : Hy × ℝ} : p ∈ e.source ↔ p.2 ∈ Ioo (-η) η := by
  rw [P.src]
  simp

theorem mapsTo : MapsTo (recutShear ν k w ℓ) e.source e.source := by
  intro p hp
  rw [P.mem_source] at hp ⊢
  exact recutShear_snd_mem_Ioo P.hw P.hk P.hℓ P.hℓw P.ν0 P.ν1 P.hη hp

theorem compact : IsCompact (closedBall (0 : Hy) R' ×ˢ Icc (-(k + 4*w)) (k + 4*w)) :=
  (isCompact_closedBall 0 R').prod isCompact_Icc

theorem subset_source : closedBall (0 : Hy) R' ×ˢ Icc (-(k + 4*w)) (k + 4*w) ⊆ e.source := by
  rintro p ⟨-,h2⟩
  rw [P.mem_source]
  have hη := P.hη
  exact ⟨by linarith [h2.1],by linarith [h2.2]⟩

theorem fix (p : Hy × ℝ) (hp : p ∉ closedBall (0 : Hy) R' ×ˢ Icc (-(k + 4*w)) (k + 4*w)) :
    recutShear ν k w ℓ p = p := by
  by_cases h1 : p.1 ∈ closedBall (0 : Hy) R'
  · have h2 : p.2 ∉ Icc (-(k + 4*w)) (k + 4*w) := fun h => hp ⟨h1,h⟩
    apply recutShear_of_drop_zero
    by_cases low : p.2 ≤ -(k + 4*w)
    · exact recutDrop_of_le P.hw P.hk low
    · exact recutDrop_of_ge P.hw P.hk
        (le_of_lt (lt_of_not_ge fun high => h2 ⟨(lt_of_not_ge low).le,high⟩))
  · apply recutShear_of_weight_zero
    apply P.zero
    rw [mem_closedBall,dist_zero_right,not_le] at h1
    exact h1.le

/-- The motion is smooth at every point of the ambient space. -/
theorem contDiffAt (y : Y) : ContDiffAt ℝ ∞ (recutMotion e ν k w ℓ) y :=
  contDiffAt_chartMotion P.se P.si (contDiff_recutShear P.sν) P.mapsTo P.compact P.subset_source
    P.fix y

/-- The differential of the motion is injective at every point. -/
theorem regular (y : Y) : Injective (fderiv ℝ (recutMotion e ν k w ℓ) y) :=
  chartMotion_regular P.se P.si (contDiff_recutShear P.sν) P.mapsTo P.compact P.subset_source
    P.fix P.immersion (recutShear_regular P.hw P.hk P.hℓ P.hℓw P.ν0 P.ν1 P.sν) y

/-- The motion is injective. -/
theorem injective : Injective (recutMotion e ν k w ℓ) :=
  chartMotion_injective P.mapsTo (recutShear_injective P.hw P.hk P.hℓ P.hℓw P.ν0 P.ν1)

/-- The motion in the chart. -/
theorem apply {v : Hy} {t : ℝ} (ht : t ∈ Ioo (-η) η) :
    recutMotion e ν k w ℓ (e (v,t)) = e (v,t - ν v * recutDrop k w ℓ t) :=
  chartMotion_apply e _ (P.mem_source.mpr ht)

/-- A fixed point of the motion is in the image of a set exactly when it is
in the set. -/
theorem mem_image_of_fixed (S : Set Y) {y : Y} (fixed : recutMotion e ν k w ℓ y = y) :
    y ∈ recutMotion e ν k w ℓ '' S ↔ y ∈ S := by
  constructor
  · rintro ⟨z,zS,eq⟩
    have same : z = y := P.injective (eq.trans fixed.symm)
    exact same ▸ zS
  · intro yS
    exact ⟨y,yS,fixed⟩

/-- **The image of a set over the ball of radius `R`.** -/
theorem mem_image_column (S : Set Y) {v : Hy} (hv : ‖v‖ ≤ R) {t : ℝ} (ht : t ∈ Ioo (-η) η) :
    e (v,t) ∈ recutMotion e ν k w ℓ '' S ↔
      ∃ t' ∈ Ioo (-η) η, t' - recutDrop k w ℓ t' = t ∧ e (v,t') ∈ S := by
  have src : (v,t) ∈ e.source := P.mem_source.mpr ht
  constructor
  · rintro ⟨y,yS,eq⟩
    by_cases hy : y ∈ e.target
    · have hp := e.map_target hy
      have val : recutMotion e ν k w ℓ y = e (recutShear ν k w ℓ (e.symm y)) :=
        chartMotion_of_mem e _ hy
      rw [val] at eq
      have same : recutShear ν k w ℓ (e.symm y) = (v,t) := e.injOn (P.mapsTo hp) src eq
      have e1 : (e.symm y).1 = v := congrArg Prod.fst same
      have e2 : (e.symm y).2 - ν (e.symm y).1 * recutDrop k w ℓ (e.symm y).2 = t :=
        congrArg Prod.snd same
      rw [e1,P.one v hv,one_mul] at e2
      refine ⟨(e.symm y).2,P.mem_source.mp hp,e2,?_⟩
      have back : e (v,(e.symm y).2) = y := by
        rw [← e1]
        exact e.right_inv hy
      rw [back]
      exact yS
    · have val : recutMotion e ν k w ℓ y = y := chartMotion_of_not_mem e _ hy
      rw [val] at eq
      exact (hy (eq ▸ e.map_source src)).elim
  · rintro ⟨t',ht',eq,hS⟩
    refine ⟨e (v,t'),hS,?_⟩
    rw [P.apply ht',P.one v hv,one_mul,eq]

/-- At a height `t` with `t + ℓ` on the plateau the image is the set raised
by `ℓ`. -/
theorem mem_image_band (S : Set Y) {v : Hy} (hv : ‖v‖ ≤ R) {t : ℝ} (lo : -k ≤ t + ℓ)
    (hi : t + ℓ ≤ k) : e (v,t) ∈ recutMotion e ν k w ℓ '' S ↔ e (v,t + ℓ) ∈ S := by
  have hw := P.hw
  have hk := P.hk
  have hℓ := P.hℓ
  have hℓw := P.hℓw
  have hη := P.hη
  rw [P.mem_image_column S hv ⟨by linarith,by linarith⟩]
  constructor
  · rintro ⟨t',-,eq,hS⟩
    rw [(recutShift_eq_iff hw hℓ hℓw lo hi).mp eq] at hS
    exact hS
  · intro hS
    exact ⟨t + ℓ,⟨by linarith,by linarith⟩,(recutShift_eq_iff hw hℓ hℓw lo hi).mpr rfl,hS⟩

/-- Below the lowered plateau the image contains the column, when `S`
contains the column below the plateau. -/
theorem mem_image_low (S : Set Y) {v : Hy} (hv : ‖v‖ ≤ R) {t : ℝ} (ht : t ∈ Ioo (-η) η)
    (low : t ≤ -k - ℓ) (below : ∀ t' ∈ Ioo (-η) η, t' ≤ -k → e (v,t') ∈ S) :
    e (v,t) ∈ recutMotion e ν k w ℓ '' S := by
  have hw := P.hw
  have hk := P.hk
  have hη := P.hη
  rw [P.mem_image_column S hv ht]
  obtain ⟨t',lo,hi,eq⟩ := exists_recutShift_eq hw hk P.hℓ (θ := 1) zero_le_one le_rfl t
  rw [one_mul] at eq
  have top : t' ≤ -k := recutShift_le_plateau hw hk P.hℓ P.hℓw (by rw [eq]; exact low)
  have mem : t' ∈ Ioo (-η) η := ⟨by linarith [ht.1],by linarith⟩
  exact ⟨t',mem,eq,below t' mem top⟩

/-- Above the lowered plateau the image misses the column, when `S` misses
the column above the plateau. -/
theorem not_mem_image_high (S : Set Y) {v : Hy} (hv : ‖v‖ ≤ R) {t : ℝ} (ht : t ∈ Ioo (-η) η)
    (high : k - ℓ ≤ t) (above : ∀ t' ∈ Ioo (-η) η, k ≤ t' → e (v,t') ∉ S) :
    e (v,t) ∉ recutMotion e ν k w ℓ '' S := by
  rw [P.mem_image_column S hv ht]
  rintro ⟨t',mem,eq,hS⟩
  exact above t' mem (recutShift_ge_plateau P.hw P.hk P.hℓ P.hℓw (by rw [eq]; exact high)) hS

/-- **The image of a set off the cylinder.** If `S` contains the annular
part of the cylinder of radius `R'`, its image and `S` have the same points
off the closed cylinder of radius `R`. -/
theorem mem_image_off (S : Set Y)
    (annulus : ∀ v : Hy, R < ‖v‖ → ‖v‖ ≤ R' → ∀ t ∈ Icc (-(k + 4*w)) (k + 4*w), e (v,t) ∈ S)
    {y : Y} (hy : y ∉ e '' (closedBall (0 : Hy) R ×ˢ Icc (-(k + 4*w)) (k + 4*w))) :
    y ∈ recutMotion e ν k w ℓ '' S ↔ y ∈ S := by
  have hη := P.hη
  by_cases yt : y ∈ e.target
  · have hp := e.map_target yt
    have val : recutMotion e ν k w ℓ y = e (recutShear ν k w ℓ (e.symm y)) :=
      chartMotion_of_mem e _ yt
    by_cases hK : e.symm y ∈ closedBall (0 : Hy) R' ×ˢ Icc (-(k + 4*w)) (k + 4*w)
    · obtain ⟨h1,h2⟩ := hK
      rw [mem_closedBall,dist_zero_right] at h1
      have far : R < ‖(e.symm y).1‖ := by
        by_contra no
        apply hy
        refine ⟨e.symm y,⟨?_,h2⟩,e.right_inv yt⟩
        rw [mem_closedBall,dist_zero_right]
        exact not_lt.mp no
      have yS : y ∈ S := by
        have := annulus (e.symm y).1 far h1 (e.symm y).2 h2
        rw [Prod.mk.eta,e.right_inv yt] at this
        exact this
      refine iff_of_true ?_ yS
      obtain ⟨t',ht',eq⟩ := exists_recutShift_eq_Icc (ℓ := ℓ) P.hw P.hk (ν (e.symm y).1) h2
      refine ⟨e ((e.symm y).1,t'),annulus _ far h1 t' ht',?_⟩
      rw [P.apply ⟨by linarith [ht'.1],by linarith [ht'.2]⟩,eq,Prod.mk.eta,e.right_inv yt]
    · apply P.mem_image_of_fixed
      rw [val,P.fix _ hK,e.right_inv yt]
  · exact P.mem_image_of_fixed S (chartMotion_of_not_mem e _ yt)

/-- Off the closed cylinder of radius `R'` the motion is the identity. -/
theorem eq_self {y : Y}
    (hy : y ∉ e '' (closedBall (0 : Hy) R' ×ˢ Icc (-(k + 4*w)) (k + 4*w))) :
    recutMotion e ν k w ℓ y = y := by
  by_cases yt : y ∈ e.target
  · have val : recutMotion e ν k w ℓ y = e (recutShear ν k w ℓ (e.symm y)) :=
      chartMotion_of_mem e _ yt
    have out : e.symm y ∉ closedBall (0 : Hy) R' ×ˢ Icc (-(k + 4*w)) (k + 4*w) :=
      fun h => hy ⟨e.symm y,h,e.right_inv yt⟩
    rw [val,P.fix _ out,e.right_inv yt]
  · exact chartMotion_of_not_mem e _ yt

/-- A point which the motion moves is in the chart, over the ball of radius
`R'`, at a height in the support interval; so is its image, in the same
fiber. -/
theorem moved {y : Y} (hy : recutMotion e ν k w ℓ y ≠ y) :
    ∃ v : Hy, ‖v‖ ≤ R' ∧ ∃ t ∈ Icc (-(k + 4*w)) (k + 4*w), ∃ t' ∈ Icc (-(k + 4*w)) (k + 4*w),
      y = e (v,t) ∧ recutMotion e ν k w ℓ y = e (v,t') := by
  have hη := P.hη
  have inBox : y ∈ e '' (closedBall (0 : Hy) R' ×ˢ Icc (-(k + 4*w)) (k + 4*w)) := by
    by_contra out
    exact hy (P.eq_self out)
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := inBox
  rw [mem_closedBall,dist_zero_right] at hv
  refine ⟨v,hv,t,ht,t - ν v * recutDrop k w ℓ t,?_,rfl,?_⟩
  · exact recutShear_snd_mem_Icc P.hw P.hk P.hℓ P.hℓw P.ν0 P.ν1 (p := (v,t)) ht.1 ht.2
  · exact P.apply ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- The motion is surjective. -/
theorem surjective : Surjective (recutMotion e ν k w ℓ) := by
  intro y
  have hη := P.hη
  by_cases yt : y ∈ e.target
  · have hp := P.mem_source.mp (e.map_target yt)
    by_cases mid : (e.symm y).2 ∈ Icc (-(k + 4*w)) (k + 4*w)
    · obtain ⟨t',ht',eq⟩ := exists_recutShift_eq_Icc (ℓ := ℓ) P.hw P.hk (ν (e.symm y).1) mid
      refine ⟨e ((e.symm y).1,t'),?_⟩
      rw [P.apply ⟨by linarith [ht'.1],by linarith [ht'.2]⟩,eq,Prod.mk.eta,e.right_inv yt]
    · refine ⟨y,?_⟩
      have val : recutMotion e ν k w ℓ y = e (recutShear ν k w ℓ (e.symm y)) :=
        chartMotion_of_mem e _ yt
      rw [val,P.fix _ (fun h => mid h.2),e.right_inv yt]
  · exact ⟨y,chartMotion_of_not_mem e _ yt⟩

/-- The motion is a bijection of the ambient space. -/
theorem bijective : Bijective (recutMotion e ν k w ℓ) := ⟨P.injective,P.surjective⟩

/-- **The motion preserves every set which is a union of fibers of the
cylinder.** -/
theorem image_eq_of_saturated (S : Set Y)
    (saturated : ∀ v : Hy, ‖v‖ ≤ R' → ∀ t ∈ Icc (-(k + 4*w)) (k + 4*w),
      ∀ t' ∈ Icc (-(k + 4*w)) (k + 4*w), e (v,t) ∈ S → e (v,t') ∈ S) :
    recutMotion e ν k w ℓ '' S = S := by
  apply Subset.antisymm
  · rintro _ ⟨z,zS,rfl⟩
    by_cases same : recutMotion e ν k w ℓ z = z
    · rw [same]
      exact zS
    · obtain ⟨v,hv,t,ht,t',ht',ez,eq⟩ := P.moved same
      rw [eq]
      exact saturated v hv t ht t' ht' (ez ▸ zS)
  · intro y yS
    obtain ⟨z,rfl⟩ := P.surjective y
    refine ⟨z,?_,rfl⟩
    by_cases same : recutMotion e ν k w ℓ z = z
    · rw [same] at yS
      exact yS
    · obtain ⟨v,hv,t,ht,t',ht',ez,eq⟩ := P.moved same
      rw [eq] at yS
      rw [ez]
      exact saturated v hv t' ht' t ht yS

end RecutData
end Motion

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShift_eq_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_recutShift_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShift_le_plateau,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.recutShift_ge_plateau,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_recutShift_eq_Icc,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.contDiffAt,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.apply,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.mem_image_column,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.mem_image_band,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.mem_image_low,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.not_mem_image_high,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.mem_image_off,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.eq_self,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.bijective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.RecutData.image_eq_of_saturated] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
