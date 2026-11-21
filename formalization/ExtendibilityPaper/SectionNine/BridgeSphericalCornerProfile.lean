import ExtendibilityPaper.SectionNine.BridgeSphericalCornerChart
import ExtendibilityPaper.SectionNine.BridgeConcreteHandleInstanceRounding

/-! Profile roundings of the capped handle as graphs in the spherical
corner chart.

Write `U = z 0` and `V = z 1` for the two normal coordinates of the chart
and put `s = (U - V) / 2`, `h = (U + V) / 2`. The difference `U - V` is the
height offset `|t| - 3` divided by the scale, so `s` is a function of the
height alone, and the common positive factor of `U` and `V` is a function
of `s`. The squared radius is therefore affine in `h` on every line
`s = const`:

  `‖x‖² = scale * gapSlope (2 * scale * s) * h + midSq (2 * scale * s)`.

Hence a sublevel `‖x‖² ≤ ρ t` is the subgraph `h ≤ profileGraph ρ σ s`, for
every function `ρ` and with `σ` the sign of the height. The capped handle
is `h ≤ |s|`, the wall profile gives `-s` and the cap profile gives `s`.
The body `ConcreteHandle.profileBody` is the subgraph of `bodyGraph`, which
is the profile graph in the band and `|s|` off it. This needs no hypothesis
on `ρ`.

For a seam profile the body graph is smooth and equal to `|s|` off the
interval `|s| < δ / (2 * scale)`, and it is bounded by `6 * δ / scale` on
it. If `ρ` is even the graph is the same over both rims. The groove
profile has the closed form `s * (1 - 2 * softStep ..)`. It lies between
`s` and `|s|`, so the body contains both caps and is contained in the
capped handle, it is `|s|` off the interval `-δ / (4 * scale) < s < 0`,
and it is strictly below `|s|` at a point of that interval. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.StandardMerging
namespace SphericalCorner

/-! ### The height profile on the quarter band -/

theorem scale_pos : 0 < scale := by norm_num [scale]

theorem two_scale (s : ℝ) : 2 * scale * s = s / 50 := by
  unfold scale
  ring

/-- The common factor is at least one on the whole band of every seam
profile. -/
theorem gapSlope_ge_one {a : ℝ} (h : |a| ≤ 1/4) : 1 ≤ gapSlope a := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have b0 : 0 ≤ 2/3 + a/9 := by linarith
  have b1 : 2/3 + a/9 ≤ 25/36 := by linarith
  have hB : (2/3 + a/9)^2 ≤ 1/2 := (pow_le_pow_left₀ b0 b1 2).trans (by norm_num)
  have hA : 0 ≤ (2/3 + a/9)^2 := sq_nonneg _
  unfold gapSlope
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hA]

theorem factor_pos' {a : ℝ} (h : |a| ≤ 1/4) : 0 < scale * gapSlope a :=
  mul_pos scale_pos (lt_of_lt_of_le zero_lt_one (gapSlope_ge_one h))

/-- The mean of the continued wall and cap squared radii at the height
offset `a`. -/
def midSq (a : ℝ) : ℝ := (wallSq a + (1 - a^2)) / 2

theorem wallSq_sub_midSq (a : ℝ) : wallSq a - midSq a = -(a * gapSlope a) / 2 := by
  have g := gap_factor a
  unfold midSq
  linarith

theorem capSq_sub_midSq (a : ℝ) : (1 - a^2) - midSq a = a * gapSlope a / 2 := by
  have g := gap_factor a
  unfold midSq
  linarith

theorem contDiff_midSq : ContDiff ℝ ∞ midSq := by
  unfold midSq
  exact (contDiff_wallSq.add (contDiff_const.sub (contDiff_id.pow 2))).div_const 2

/-- The continued wall profile of the concrete handle in the height
offset. -/
theorem concrete_wallSq (t : ℝ) : ConcreteHandle.wallSq t = wallSq (|t| - 3) := by
  unfold ConcreteHandle.wallSq wallSq
  rw [show 3 + (|t| - 3) = |t| by ring,div_pow,div_pow,sq_abs]

/-- The continued cap profile of the concrete handle in the height
offset. -/
theorem concrete_capSq (t : ℝ) : ConcreteHandle.capSq t = 1 - (|t| - 3)^2 := rfl

theorem abs_height_sub {σ a : ℝ} (hσ : |σ| = 1) (ha : |a| ≤ 1/4) : |σ * (3 + a)| - 3 = a := by
  have pos : 0 < 3 + a := by linarith [(abs_le.mp ha).1]
  rw [abs_mul,hσ,one_mul,abs_of_pos pos]
  ring

/-! ### The squared radius in diagonal coordinates -/

variable {n : ℕ}
local notation "D" => Ambient 2
local notation "Y" => sphere (0 : Ambient (n+1)) 1 ⊕ sphere (0 : Ambient (n+1)) 1

theorem abs_rimSign (c : Y) : |rimSign c| = 1 := by
  cases c <;> simp [rimSign]

/-- The height offset is the anti-diagonal coordinate up to the scale. -/
theorem offset_eq (z : D) : offset z = 2 * scale * ((z 0 - z 1) / 2) := by
  unfold offset
  ring

theorem abs_diag_scale {z : D} (hz : ‖z‖ < 3) : |2 * scale * ((z 0 - z 1) / 2)| ≤ 1/4 := by
  rw [← offset_eq]
  exact (abs_offset_le' hz).trans (by norm_num)

/-- On every line `s = const` of the corner plane the squared radius is
affine in the diagonal coordinate, with slope the common positive factor. -/
theorem radiusSq_eq (z : D) :
    radiusSq z = scale * gapSlope (offset z) * ((z 0 + z 1) / 2) + midSq (offset z) := by
  have g := gap_factor (offset z)
  have o : offset z = scale * (z 0 - z 1) := rfl
  unfold radiusSq midSq
  linear_combination (-1/2) * g - (gapSlope (offset z) / 2) * o

/-- The capped handle is the subgraph of the absolute value. -/
theorem raw_iff (z : D) : (z 0 ≤ 0 ∨ z 1 ≤ 0) ↔ (z 0 + z 1) / 2 ≤ |(z 0 - z 1) / 2| := by
  constructor
  · rintro (h|h)
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  · intro h
    rcases le_abs.mp h with h|h
    · right
      linarith
    · left
      linarith

/-! ### The graph of a squared radius -/

/-- The graph function of the squared radius `ρ` over the rim on which the
height has sign `σ`. -/
def profileGraph (ρ : ℝ → ℝ) (σ s : ℝ) : ℝ :=
  (ρ (σ * (3 + 2 * scale * s)) - midSq (2 * scale * s)) / (scale * gapSlope (2 * scale * s))

/-- A sublevel of the squared radius is a subgraph in the diagonal
coordinates, for an arbitrary function of the height. -/
theorem chart_sublevel (ρ : ℝ → ℝ) (c : Y) {z : D} (hz : ‖z‖ < 3) :
    ‖(chart n (c,z)).2‖^2 ≤ ρ (chart n (c,z)).1 ↔
      (z 0 + z 1) / 2 ≤ profileGraph ρ (rimSign c) ((z 0 - z 1) / 2) := by
  have pos : 0 < scale * gapSlope (offset z) := mul_pos scale_pos (gapSlope_offset_pos hz)
  have t : (cornerMap (c,z)).1 = rimSign c * (3 + offset z) := rfl
  rw [chart_apply,norm_sq_snd_cornerMap c hz,radiusSq_eq,t]
  unfold profileGraph
  rw [← offset_eq,le_div_iff₀ pos]
  constructor <;> intro h <;> linarith

/-- An even squared radius has the same graph over both rims. -/
theorem profileGraph_even {ρ : ℝ → ℝ} (even : ∀ t, ρ (-t) = ρ t) {σ : ℝ} (hσ : |σ| = 1)
    (s : ℝ) : profileGraph ρ σ s = profileGraph ρ 1 s := by
  unfold profileGraph
  rcases (abs_eq zero_le_one).mp hσ with rfl|rfl
  · rfl
  · rw [neg_one_mul,even,one_mul]

/-- Where the squared radius is the wall profile the graph is `-s`. -/
theorem profileGraph_of_wall {ρ : ℝ → ℝ} {σ s : ℝ} (hσ : |σ| = 1) (ha : |2 * scale * s| ≤ 1/4)
    (h : ρ (σ * (3 + 2 * scale * s)) = ConcreteHandle.wallSq (σ * (3 + 2 * scale * s))) :
    profileGraph ρ σ s = -s := by
  have pos := (lt_of_lt_of_le zero_lt_one (gapSlope_ge_one ha)).ne'
  have sc := scale_pos.ne'
  unfold profileGraph
  rw [h,concrete_wallSq,abs_height_sub hσ ha,wallSq_sub_midSq]
  field_simp

/-- Where the squared radius is the cap profile the graph is `s`. -/
theorem profileGraph_of_cap {ρ : ℝ → ℝ} {σ s : ℝ} (hσ : |σ| = 1) (ha : |2 * scale * s| ≤ 1/4)
    (h : ρ (σ * (3 + 2 * scale * s)) = ConcreteHandle.capSq (σ * (3 + 2 * scale * s))) :
    profileGraph ρ σ s = s := by
  have pos := (lt_of_lt_of_le zero_lt_one (gapSlope_ge_one ha)).ne'
  have sc := scale_pos.ne'
  unfold profileGraph
  rw [h,concrete_capSq,abs_height_sub hσ ha,capSq_sub_midSq]
  field_simp

/-- The graph is monotone in the squared radius. -/
theorem profileGraph_le {ρ₁ ρ₂ : ℝ → ℝ} {σ s : ℝ} (ha : |2 * scale * s| ≤ 1/4)
    (h : ρ₁ (σ * (3 + 2 * scale * s)) ≤ ρ₂ (σ * (3 + 2 * scale * s))) :
    profileGraph ρ₁ σ s ≤ profileGraph ρ₂ σ s :=
  div_le_div_of_nonneg_right (by linarith) (factor_pos' ha).le

/-! ### The graph of a profile body -/

/-- The graph function of the rounding with squared radius `ρ` at band
width `δ`: the profile graph in the band and the capped handle off it. -/
def bodyGraph (δ : ℝ) (ρ : ℝ → ℝ) (σ s : ℝ) : ℝ :=
  if |2 * scale * s| < 2 * δ then profileGraph ρ σ s else |s|

/-- In the chart every profile body is a subgraph in the diagonal
coordinates, on the whole disk of radius three. There is no hypothesis on
the squared radius or on the band width. -/
theorem chart_mem_profileBody (δ : ℝ) (ρ : ℝ → ℝ) (c : Y) {z : D} (hz : ‖z‖ < 3) :
    chart n (c,z) ∈ ConcreteHandle.profileBody (n+1) δ ρ ↔
      (z 0 + z 1) / 2 ≤ bodyGraph δ ρ (rimSign c) ((z 0 - z 1) / 2) := by
  have a : abs (|(chart n (c,z)).1| - 3) = |2 * scale * ((z 0 - z 1) / 2)| := by
    rw [chart_apply,abs_fst_cornerMap c hz,offset_eq]
  change (abs (|(chart n (c,z)).1| - 3) < 2 * δ ∧ ‖(chart n (c,z)).2‖^2 ≤ ρ (chart n (c,z)).1) ∨
    (2 * δ ≤ abs (|(chart n (c,z)).1| - 3) ∧ chart n (c,z) ∈ handleBody (n+1)) ↔ _
  rw [a,chart_sublevel ρ c hz,chart_mem_handleBody c hz,raw_iff]
  unfold bodyGraph
  by_cases band : |2 * scale * ((z 0 - z 1) / 2)| < 2 * δ
  · simp only [band,↓reduceIte,true_and,not_le.mpr band,false_and,or_false]
  · simp only [band,↓reduceIte,false_and,not_lt.mp band,true_and,false_or]

theorem bodyGraph_even {ρ : ℝ → ℝ} (even : ∀ t, ρ (-t) = ρ t) {σ : ℝ} (hσ : |σ| = 1)
    (δ s : ℝ) : bodyGraph δ ρ σ s = bodyGraph δ ρ 1 s := by
  unfold bodyGraph
  rw [profileGraph_even even hσ]

/-- For an even squared radius the graph does not depend on the base point
of the rim, including the choice of rim. -/
theorem chart_mem_profileBody_even (δ : ℝ) {ρ : ℝ → ℝ} (even : ∀ t, ρ (-t) = ρ t) (c : Y)
    {z : D} (hz : ‖z‖ < 3) :
    chart n (c,z) ∈ ConcreteHandle.profileBody (n+1) δ ρ ↔
      (z 0 + z 1) / 2 ≤ bodyGraph δ ρ 1 ((z 0 - z 1) / 2) := by
  rw [chart_mem_profileBody δ ρ c hz,bodyGraph_even even (abs_rimSign c)]

/-! ### Seam profiles -/

variable {δ : ℝ} {ρ : ℝ → ℝ}

/-- The graph of a seam profile is the capped handle off the interval
`|s| < δ / (2 * scale)`. Only the two exact ranges of the profile enter. -/
theorem bodyGraph_eq_abs (P : ConcreteHandle.SeamProfile δ ρ) (hδ : 0 < δ) (small : δ ≤ 1/8)
    {σ : ℝ} (hσ : |σ| = 1) {s : ℝ} (far : δ ≤ |2 * scale * s|) : bodyGraph δ ρ σ s = |s| := by
  unfold bodyGraph
  split_ifs with band
  · have ha : |2 * scale * s| ≤ 1/4 := by linarith
    have ht := abs_height_sub hσ ha
    have e := two_scale s
    obtain ⟨lo,hi⟩ := abs_le.mp ha
    rcases le_abs.mp far with up|down
    · rw [profileGraph_of_cap hσ ha (P.beyond _ (by rw [ht]; exact up) (by rw [ht]; linarith)),
        abs_of_nonneg (by linarith)]
    · rw [profileGraph_of_wall hσ ha (P.below _ (by rw [ht]; linarith) (by rw [ht]; linarith)),
        abs_of_nonpos (by linarith)]
  · rfl

/-- The graph of a seam profile is smooth on the whole line. -/
theorem contDiff_bodyGraph (P : ConcreteHandle.SeamProfile δ ρ) (hδ : 0 < δ) (small : δ ≤ 1/8)
    {σ : ℝ} (hσ : |σ| = 1) : ContDiff ℝ ∞ (bodyGraph δ ρ σ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have cont : Continuous fun r : ℝ => |2 * scale * r| := (continuous_const.mul continuous_id).abs
  have lin : ContDiff ℝ ∞ fun r : ℝ => 2 * scale * r := contDiff_const.mul contDiff_id
  by_cases band : |2 * scale * s| < 2 * δ
  · have ha : |2 * scale * s| ≤ 1/4 := by linarith
    have ev : bodyGraph δ ρ σ =ᶠ[𝓝 s] profileGraph ρ σ := by
      filter_upwards [(isOpen_lt cont continuous_const).mem_nhds band] with r hr
      have hr' : |2 * scale * r| < 2 * δ := hr
      simp only [bodyGraph,hr',↓reduceIte]
    refine ContDiffAt.congr_of_eventuallyEq ?_ ev
    have tne : σ * (3 + 2 * scale * s) ≠ 0 := by
      intro h0
      have ht := abs_height_sub hσ ha
      rw [h0,abs_zero] at ht
      linarith [(abs_le.mp ha).1]
    have inner : ContDiffAt ℝ ∞ (fun r : ℝ => σ * (3 + 2 * scale * r)) s :=
      (contDiff_const.mul (contDiff_const.add lin)).contDiffAt
    have num : ContDiffAt ℝ ∞ (fun r : ℝ => ρ (σ * (3 + 2 * scale * r)) - midSq (2 * scale * r)) s :=
      ((P.smooth _ tne).comp s inner).sub (contDiff_midSq.comp lin).contDiffAt
    have den : ContDiffAt ℝ ∞ (fun r : ℝ => scale * gapSlope (2 * scale * r)) s :=
      (contDiff_const.mul (contDiff_gapSlope.comp lin)).contDiffAt
    exact num.div den (factor_pos' ha).ne'
  · have far : 2 * δ ≤ |2 * scale * s| := not_lt.mp band
    have sne : s ≠ 0 := by
      rintro rfl
      rw [mul_zero,abs_zero] at far
      linarith
    have ev : bodyGraph δ ρ σ =ᶠ[𝓝 s] fun r => |r| := by
      filter_upwards [(isOpen_lt continuous_const cont).mem_nhds
        (show δ < |2 * scale * s| by linarith)] with r hr
      have hr' : δ < |2 * scale * r| := hr
      exact bodyGraph_eq_abs P hδ small hσ hr'.le
    exact (contDiffAt_abs sne).congr_of_eventuallyEq ev

/-- The graph of a seam profile is bounded on the interval where it can
differ from the capped handle. Only the two window bounds of the profile
enter. -/
theorem abs_bodyGraph_le (P : ConcreteHandle.SeamProfile δ ρ) (hδ : 0 < δ) (small : δ ≤ 1/8)
    {σ : ℝ} (hσ : |σ| = 1) {s : ℝ} (near : |2 * scale * s| ≤ δ) :
    |bodyGraph δ ρ σ s| ≤ 6 * δ / scale := by
  have band : |2 * scale * s| < 2 * δ := by linarith
  have ha : |2 * scale * s| ≤ 1/4 := by linarith
  have ht := abs_height_sub hσ ha
  have lo := P.low (σ * (3 + 2 * scale * s)) (by rw [ht]; exact near)
  have hi := P.high (σ * (3 + 2 * scale * s)) (by rw [ht]; exact near)
  have g1 := gapSlope_ge_one ha
  have sc := scale_pos
  obtain ⟨alo,ahi⟩ := abs_le.mp near
  simp only [bodyGraph,band,↓reduceIte,profileGraph]
  set a := 2 * scale * s
  have d8 : 0 ≤ δ * (1/8 - δ) := mul_nonneg hδ.le (by linarith)
  have a2 : a^2 ≤ δ/8 := by nlinarith [mul_nonneg (sub_nonneg.mpr ahi) (show 0 ≤ δ + a by linarith)]
  have a0 := sq_nonneg a
  have id : wallSq a - 1 = (2*a/3 + a^2/9)^2 - 2 * (2*a/3 + a^2/9) := by
    unfold wallSq
    ring
  have ulo : -(7/10 * δ) ≤ 2*a/3 + a^2/9 := by linarith
  have uhi : 2*a/3 + a^2/9 ≤ 7/10 * δ := by linarith
  have u2 : (2*a/3 + a^2/9)^2 ≤ δ/10 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr uhi) (show 0 ≤ 7/10 * δ + (2*a/3 + a^2/9) by linarith)]
  have u0 := sq_nonneg (2*a/3 + a^2/9)
  have mlo : -δ ≤ midSq a - 1 := by
    unfold midSq
    linarith
  have mhi : midSq a - 1 ≤ δ := by
    unfold midSq
    linarith
  have num : |ρ (σ * (3 + a)) - midSq a| ≤ 6 * δ := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_div,abs_of_pos (mul_pos sc (by linarith)),div_le_div_iff₀ (mul_pos sc (by linarith)) sc]
  have h1 := mul_le_mul_of_nonneg_right num sc.le
  have h2 := mul_nonneg (mul_nonneg (show 0 ≤ 6 * δ by linarith) sc.le) (sub_nonneg.mpr g1)
  linarith

/-! ### The groove -/

theorem wallSq_even (t : ℝ) : ConcreteHandle.wallSq (-t) = ConcreteHandle.wallSq t := by
  unfold ConcreteHandle.wallSq
  ring

theorem capSq_even (t : ℝ) : ConcreteHandle.capSq (-t) = ConcreteHandle.capSq t := by
  unfold ConcreteHandle.capSq
  rw [abs_neg]

/-- The groove profile is even. -/
theorem grooveSq_even (δ t : ℝ) : ConcreteHandle.grooveSq δ (-t) = ConcreteHandle.grooveSq δ t := by
  unfold ConcreteHandle.grooveSq
  rw [wallSq_even,capSq_even]

/-- The additive profile is even. -/
theorem filletSq_even (δ t : ℝ) : ConcreteHandle.filletSq δ (-t) = ConcreteHandle.filletSq δ t := by
  unfold ConcreteHandle.filletSq
  rw [wallSq_even,capSq_even]

/-- The graph function of the groove at band width `δ`. -/
def grooveGraph (δ s : ℝ) : ℝ :=
  s * (1 - 2 * softStep (-(8 * scale * s * gapSlope (2 * scale * s)) / δ - 1))

/-- The profile graph of the groove in closed form. -/
theorem profileGraph_grooveSq (δ : ℝ) {σ s : ℝ} (hσ : |σ| = 1) (ha : |2 * scale * s| ≤ 1/4) :
    profileGraph (ConcreteHandle.grooveSq δ) σ s = grooveGraph δ s := by
  have pos := (lt_of_lt_of_le zero_lt_one (gapSlope_ge_one ha)).ne'
  have sc := scale_pos.ne'
  have g := gap_factor (2 * scale * s)
  have diff : wallSq (2 * scale * s) - (1 - (2 * scale * s)^2) =
      -(2 * scale * s * gapSlope (2 * scale * s)) := by linarith
  have arg : -(2 * scale * s * gapSlope (2 * scale * s)) / (δ/4) - 1 =
      -(8 * scale * s * gapSlope (2 * scale * s)) / δ - 1 := by
    rw [div_div_eq_mul_div]
    ring
  have w : wallSq (2 * scale * s) =
      (1 - (2 * scale * s)^2) - 2 * scale * s * gapSlope (2 * scale * s) := by linarith
  unfold profileGraph ConcreteHandle.grooveSq grooveGraph
  rw [concrete_wallSq,concrete_capSq,abs_height_sub hσ ha,diff,arg]
  unfold midSq
  rw [w]
  field_simp
  ring

theorem grooveGraph_of_nonneg (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) (ha : |2 * scale * s| ≤ 1/4) :
    grooveGraph δ s = s := by
  have g1 := gapSlope_ge_one ha
  have x : 0 ≤ 8 * scale * s * gapSlope (2 * scale * s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) scale_pos.le) hs) (by linarith)
  have q := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr x) hδ.le
  unfold grooveGraph
  rw [softStep_of_le (by linarith)]
  ring

theorem grooveGraph_of_le (hδ : 0 < δ) {s : ℝ} (hs : 2 * scale * s ≤ -(δ/2))
    (ha : |2 * scale * s| ≤ 1/4) : grooveGraph δ s = -s := by
  have g1 := gapSlope_ge_one ha
  have big : 2 ≤ -(8 * scale * s * gapSlope (2 * scale * s)) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  unfold grooveGraph
  rw [softStep_of_ge (by linarith)]
  ring

/-- The groove graph is the capped handle off the interval
`-δ / (4 * scale) < s < 0`. -/
theorem grooveGraph_eq_abs (hδ : 0 < δ) {s : ℝ} (ha : |2 * scale * s| ≤ 1/4)
    (out : 0 ≤ s ∨ 2 * scale * s ≤ -(δ/2)) : grooveGraph δ s = |s| := by
  have e := two_scale s
  rcases out with h|h
  · rw [grooveGraph_of_nonneg hδ h ha,abs_of_nonneg h]
  · rw [grooveGraph_of_le hδ h ha,abs_of_nonpos (by linarith)]

/-- The groove keeps both caps. -/
theorem le_grooveGraph (hδ : 0 < δ) {s : ℝ} (ha : |2 * scale * s| ≤ 1/4) :
    s ≤ grooveGraph δ s := by
  by_cases hs : 0 ≤ s
  · rw [grooveGraph_of_nonneg hδ hs ha]
  · unfold grooveGraph
    nlinarith [softStep_nonneg (-(8 * scale * s * gapSlope (2 * scale * s)) / δ - 1),
      mul_nonneg (neg_nonneg.mpr (not_le.mp hs).le)
        (softStep_nonneg (-(8 * scale * s * gapSlope (2 * scale * s)) / δ - 1))]

/-- The groove only removes material. -/
theorem grooveGraph_le_abs (hδ : 0 < δ) {s : ℝ} (ha : |2 * scale * s| ≤ 1/4) :
    grooveGraph δ s ≤ |s| := by
  by_cases hs : 0 ≤ s
  · rw [grooveGraph_of_nonneg hδ hs ha,abs_of_nonneg hs]
  · rw [abs_of_neg (not_le.mp hs)]
    unfold grooveGraph
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_le.mp hs).le) (sub_nonneg.mpr
      (softStep_le_one (-(8 * scale * s * gapSlope (2 * scale * s)) / δ - 1)))]

theorem softStep_lt_one {t : ℝ} (ht : t < 1) : softStep t < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

/-- The groove is strictly below the capped handle at an explicit point. -/
theorem grooveGraph_lt_abs (hδ : 0 < δ) (small : δ ≤ 1/8) :
    grooveGraph δ (-(δ / (16 * scale))) < |(-(δ / (16 * scale)))| := by
  have sc := scale_pos
  have neg : -(δ / (16 * scale)) < 0 := neg_lt_zero.mpr (div_pos hδ (by linarith))
  have off : 2 * scale * -(δ / (16 * scale)) = -(δ/8) := by
    field_simp
    ring
  have g2 := (gapSlope_bounds (s:=-(δ/8)) (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)).2
  have arg : -(8 * scale * -(δ / (16 * scale)) * gapSlope (2 * scale * -(δ / (16 * scale)))) / δ - 1 =
      gapSlope (-(δ/8)) / 2 - 1 := by
    rw [off]
    field_simp
    ring
  have st := softStep_lt_one (t:=gapSlope (-(δ/8)) / 2 - 1) (by linarith)
  rw [abs_of_neg neg]
  unfold grooveGraph
  rw [arg]
  nlinarith [mul_pos (neg_pos.mpr neg) (sub_pos.mpr st)]

/-- The body graph of the groove in closed form on the range of the
chart. -/
theorem bodyGraph_grooveSq (hδ : 0 < δ) {σ s : ℝ} (hσ : |σ| = 1) (ha : |2 * scale * s| ≤ 1/4) :
    bodyGraph δ (ConcreteHandle.grooveSq δ) σ s = grooveGraph δ s := by
  unfold bodyGraph
  split_ifs with band
  · exact profileGraph_grooveSq δ hσ ha
  · have e := two_scale s
    rcases le_abs.mp (not_lt.mp band) with up|down
    · exact (grooveGraph_eq_abs hδ ha (Or.inl (by linarith))).symm
    · exact (grooveGraph_eq_abs hδ ha (Or.inr (by linarith))).symm

/-- The groove body in the chart: the subgraph of one explicit function,
the same on every normal disk of both rims. -/
theorem chart_mem_groove (hδ : 0 < δ) (c : Y) {z : D} (hz : ‖z‖ < 3) :
    chart n (c,z) ∈ ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ) ↔
      (z 0 + z 1) / 2 ≤ grooveGraph δ ((z 0 - z 1) / 2) := by
  rw [chart_mem_profileBody δ _ c hz,bodyGraph_grooveSq hδ (abs_rimSign c) (abs_diag_scale hz)]

/-- In the chart the groove body contains both caps and lies in the capped
handle. -/
theorem chart_groove_sandwich (hδ : 0 < δ) (c : Y) {z : D} (hz : ‖z‖ < 3) :
    (z 1 ≤ 0 → chart n (c,z) ∈ ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ)) ∧
      (chart n (c,z) ∈ ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ) →
        z 0 ≤ 0 ∨ z 1 ≤ 0) := by
  rw [chart_mem_groove hδ c hz,raw_iff]
  exact ⟨fun h => le_trans (by linarith) (le_grooveGraph hδ (abs_diag_scale hz)),
    fun h => h.trans (grooveGraph_le_abs hδ (abs_diag_scale hz))⟩

/-- The groove removes a point of the wall in every normal disk of both
rims. The groove is therefore not the sublevel of a function which is
monotone in both normal coordinates and cuts out the capped handle on an
outer annulus. -/
theorem groove_removes_wall (hδ : 0 < δ) (small : δ ≤ 1/8) (c : Y) :
    ∃ z : D, ‖z‖ ≤ 2 ∧ z 0 = 0 ∧ chart n (c,z) ∈ handleBody (n+1) ∧
      chart n (c,z) ∉ ConcreteHandle.profileBody (n+1) δ (ConcreteHandle.grooveSq δ) := by
  have sc := scale_pos
  let z : D := !₂[0,δ / (8 * scale)]
  have z0 : z 0 = 0 := by simp [z]
  have z1 : z 1 = δ / (8 * scale) := by simp [z]
  have z1pos : 0 < δ / (8 * scale) := div_pos hδ (by linarith)
  have z1le : δ / (8 * scale) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    unfold scale
    linarith
  have nz : ‖z‖ ≤ 2 := by
    refine norm_le_of_coord_sq (by norm_num) ?_
    rw [z0,z1]
    nlinarith
  have hz : ‖z‖ < 3 := by linarith
  have ds : (z 0 - z 1) / 2 = -(δ / (16 * scale)) := by
    rw [z0,z1]
    field_simp
    ring
  have dh : (z 0 + z 1) / 2 = |(-(δ / (16 * scale)))| := by
    rw [abs_neg,abs_of_pos (div_pos hδ (by linarith)),z0,z1]
    field_simp
    ring
  refine ⟨z,nz,z0,(chart_mem_handleBody c hz).mpr (Or.inl z0.le),?_⟩
  rw [chart_mem_groove hδ c hz,ds,dh]
  exact not_le.mpr (grooveGraph_lt_abs hδ small)

end SphericalCorner
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart_sublevel,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart_mem_profileBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart_mem_profileBody_even,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.bodyGraph_eq_abs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.contDiff_bodyGraph,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.abs_bodyGraph_le,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart_mem_groove,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart_groove_sandwich,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.grooveGraph_eq_abs,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.groove_removes_wall] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
