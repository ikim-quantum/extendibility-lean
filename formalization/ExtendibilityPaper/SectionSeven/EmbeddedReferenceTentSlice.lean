import ExtendibilityPaper.SectionSeven.EmbeddedReferenceTentRecipe
import ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraphCollar

/-!
# Bump gates of the standard family on a slice, at its own tame radius

Manuscript reference: the gates in the proof of Theorem `thm:geom_circuit`
at curvature radius `r₁`, and the gate certificate of `HasReferenceGrowth`.

A region with two-sided tangent balls of radius `R` has, at each boundary
point `y`, the normal offset chart of its local graph on the disc of radius
`7R/40` and depth `R/128`. Its displacement from the affine frame has
Lipschitz constant `11/24` in the product metric. Bump data over the disc of
radius `R/6` therefore give a gate of the fixed standard family at radius
`R` itself, inside a ball of radius `R` contained in `B_{2R}` of the region.
An explicit tent bump exists at every boundary point for every microscopic
thickness at most `R/2`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe
open EmbeddedReferenceGraph

variable {d : ℕ} {Y : Set (Ambient d)} {ν : Ambient d → Ambient d} {R : ℝ}

/-- The local height function of the boundary at `y`. -/
def sliceHeight (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y) :
    Ambient d → ℝ :=
  (h.exists_localGraph hy).choose

/-- The boundary point over the tangent vector `v`. -/
def slicePoint (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y)
    (v : normalHyperplane (ν y)) : Ambient d :=
  y + (v : Ambient d) + sliceHeight h hy (v : Ambient d) • ν y

theorem inner_coe_normal {n : Ambient d} (v : normalHyperplane n) :
    inner ℝ (v : Ambient d) n = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

theorem coe_norm_le {n : Ambient d} {v : normalHyperplane n} {ρ : ℝ}
    (hv : v ∈ closedBall (0 : normalHyperplane n) ρ) : ‖(v : Ambient d)‖ ≤ ρ := by
  have h : ‖v‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hv
  exact h

theorem slice_inPatch (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y)
    {v : normalHyperplane (ν y)} (hv : v ∈ closedBall (0 : normalHyperplane (ν y)) (7*R/40)) :
    TwoSidedBalls.InPatch Y ν R y (v : Ambient d) (sliceHeight h hy (v : Ambient d)) :=
  ((h.exists_localGraph hy).choose_spec.1 _ (inner_coe_normal v) (coe_norm_le hv)).1

theorem slice_slope (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y)
    {v₁ v₂ : normalHyperplane (ν y)}
    (hv₁ : v₁ ∈ closedBall (0 : normalHyperplane (ν y)) (7*R/40))
    (hv₂ : v₂ ∈ closedBall (0 : normalHyperplane (ν y)) (7*R/40)) :
    |sliceHeight h hy (v₂ : Ambient d) - sliceHeight h hy (v₁ : Ambient d)| ≤
      (2/11) * ‖(v₂ : Ambient d) - (v₁ : Ambient d)‖ :=
  (h.exists_localGraph hy).choose_spec.2 _ (inner_coe_normal v₁) (coe_norm_le hv₁)
    _ (inner_coe_normal v₂) (coe_norm_le hv₂)

theorem slicePoint_mem_frontier (h : TwoSidedBalls Y ν R) {y : Ambient d}
    (hy : y ∈ frontier Y) {v : normalHyperplane (ν y)}
    (hv : v ∈ closedBall (0 : normalHyperplane (ν y)) (7*R/40)) :
    slicePoint h hy v ∈ frontier Y :=
  (slice_inPatch h hy hv).2.2.2

/-- **Displacement of the offset chart in the product metric.** On the disc
of radius `7R/40` and depth `R/128` the chart `(v, t) ↦ p(v) + t • ν(p(v))`
differs from `(v, t) ↦ v + t • ν(y)` by a map of Lipschitz constant `11/24`. -/
theorem slice_displacement (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y) :
    LipschitzOnWith (11/24 : ℝ≥0)
      (fun z : normalHyperplane (ν y) × ℝ =>
        (slicePoint h hy z.1 + z.2 • ν (slicePoint h hy z.1)) -
          normalFrame (ν y) (h.unit y hy) z)
      (closedBall (0 : normalHyperplane (ν y)) (7*R/40) ×ˢ Icc (-(R/128)) (R/128)) := by
  have hR := h.pos
  have hν := h.unit y hy
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨v₂, t₂⟩ ⟨hv₂, ht₂⟩ ⟨v₁, t₁⟩ ⟨hv₁, ht₁⟩
  have h₁ := slice_inPatch h hy hv₁
  have h₂ := slice_inPatch h hy hv₂
  have hslope := slice_slope h hy hv₁ hv₂
  set x₁ : Ambient d := (v₁ : Ambient d) with hx₁
  set x₂ : Ambient d := (v₂ : Ambient d) with hx₂
  set s₁ := sliceHeight h hy x₁ with hs₁
  set s₂ := sliceHeight h hy x₂ with hs₂
  set p₁ : Ambient d := y + x₁ + s₁ • ν y with hp₁
  set p₂ : Ambient d := y + x₂ + s₂ • ν y with hp₂
  set U := ‖x₂ - x₁‖ with hU
  set W := |t₂ - t₁| with hW
  have hU0 : 0 ≤ U := norm_nonneg _
  have hW0 : 0 ≤ W := abs_nonneg _
  have hdist : dist ((v₂, t₂) : normalHyperplane (ν y) × ℝ) (v₁, t₁) = max U W := by
    rw [Prod.dist_eq]
    congr 1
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
  have ht₂' : |t₂| ≤ R/128 := abs_le.mpr ⟨ht₂.1, ht₂.2⟩
  have e : ((p₂ + t₂ • ν p₂) - normalFrame (ν y) hν (v₂, t₂)) -
      ((p₁ + t₁ • ν p₁) - normalFrame (ν y) hν (v₁, t₁)) =
      (s₂ - s₁) • ν y + t₂ • (ν p₂ - ν p₁) + (t₂ - t₁) • (ν p₁ - ν y) := by
    simp only [normalFrame_apply]
    rw [hp₁, hp₂]
    module
  change dist ((p₂ + t₂ • ν p₂) - normalFrame (ν y) hν (v₂, t₂))
    ((p₁ + t₁ • ν p₁) - normalFrame (ν y) hν (v₁, t₁)) ≤ _
  rw [dist_eq_norm, e, hdist]
  have hb1 : ‖(s₂ - s₁) • ν y‖ ≤ (2/11) * U := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
    exact hslope
  have hb2 : ‖t₂ • (ν p₂ - ν p₁)‖ ≤ (51/6400) * U := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |t₂| * ‖ν p₂ - ν p₁‖ ≤ (R/128) * ‖ν p₂ - ν p₁‖ :=
      mul_le_mul_of_nonneg_right ht₂' (norm_nonneg _)
    nlinarith
  have hb3 : ‖(t₂ - t₁) • (ν p₁ - ν y)‖ ≤ (22/125) * W := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hνy hW0
  have htot : ‖(s₂ - s₁) • ν y + t₂ • (ν p₂ - ν p₁) + (t₂ - t₁) • (ν p₁ - ν y)‖ ≤
      (2/11 + 51/6400) * U + (22/125) * W := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le ((s₂ - s₁) • ν y) (t₂ • (ν p₂ - ν p₁))
    linarith
  have hmU : U ≤ max U W := le_max_left _ _
  have hmW : W ≤ max U W := le_max_right _ _
  have hcoe : ((11/24 : ℝ≥0) : ℝ) = 11/24 := by norm_num
  rw [hcoe]
  nlinarith

/-- **The offset chart of a slice at a boundary point**, on the disc of
radius `7R/40` and depth `R/128`. -/
def sliceChart (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y) :
    NormalOffsetChart (ν y) (7*R/40) (R/128) where
  unit := h.unit y hy
  radius_pos := by have := h.pos; positivity
  depth_nonneg := by have := h.pos; positivity
  map := fun z => slicePoint h hy z.1 + z.2 • ν (slicePoint h hy z.1)
  base := slicePoint h hy
  normal := fun v => ν (slicePoint h hy v)
  affine := fun _ _ => rfl
  displacement := slice_displacement h hy

/-- Points of a chart image of the box lie within the depth of the boundary. -/
theorem sliceChart_homeo_near (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y)
    {z : normalHyperplane (ν y) × ℝ}
    (hz : z ∈ closedBall (0 : normalHyperplane (ν y)) (7*R/40) ×ˢ Icc (-(R/128)) (R/128)) :
    ∃ q ∈ frontier Y, dist ((sliceChart h hy).homeo z) q ≤ R/128 := by
  refine ⟨slicePoint h hy z.1, slicePoint_mem_frontier h hy hz.1, ?_⟩
  rw [(sliceChart h hy).homeo_eq hz]
  change dist (slicePoint h hy z.1 + z.2 • ν (slicePoint h hy z.1)) (slicePoint h hy z.1) ≤ _
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
    h.unit _ (slicePoint_mem_frontier h hy hz.1), mul_one, Real.norm_eq_abs]
  exact abs_le.mpr ⟨hz.2.1, hz.2.2⟩

/-- **A standard gate at the tame radius, with its reference ball.** Bump
data over the disc of radius `R/6` at a boundary point give a configuration
of the fixed standard family at radius `R` whose gate is the physical graph
gate of the two sheets. Its support lies in a ball of radius `R` that is
contained in `B_{2R}(Y)`. -/
theorem exists_reference_gate [NeZero d] (hd : 2 ≤ d) (h : TwoSidedBalls Y ν R)
    {y : Ambient d} (hy : y ∈ frontier Y) {micro : ℝ}
    (b : BumpData (sliceChart h hy) (R/6) micro) :
    ∃ cfg ∈ standardScheduledConfigurations d micro R,
      cfg.toGate = physicalGraphGate (sliceChart h hy).homeo
        (closedBall (0 : normalHyperplane (ν y)) (R/6)) b.lower b.upper micro ∧
      ∃ x, cfg.support ⊆ ball x R ∧ ball x R ⊆ thickening (2*R) Y := by
  have hR := h.pos
  obtain ⟨cfg, hcfg, hgate, x, hx, hsupp⟩ := physicalGate_has_canonical_configuration hd b
  have h6 : 6 * (R/6) = R := by ring
  rw [h6] at hcfg hsupp
  refine ⟨cfg, hcfg, hgate, x, hsupp, ?_⟩
  have hsub : closedBall (0 : normalHyperplane (ν y)) (R/6) ⊆
      closedBall (0 : normalHyperplane (ν y)) (7*R/40) :=
    closedBall_subset_closedBall (by linarith)
  have hsheet : ∀ (w : normalHyperplane (ν y) → ℝ),
      (∀ v ∈ closedBall (0 : normalHyperplane (ν y)) (7*R/40), |w v| ≤ R/128) →
      ∀ p ∈ (sliceChart h hy).homeo ''
        graphSheet (closedBall (0 : normalHyperplane (ν y)) (R/6)) w,
      ∃ q ∈ frontier Y, dist p q ≤ R/128 := by
    rintro w hw _ ⟨z, hz, rfl⟩
    apply sliceChart_homeo_near h hy
    refine ⟨hsub hz.1, ?_⟩
    rw [hz.2]
    exact abs_le.mp (hw _ (hsub hz.1))
  have hxs : x ∈ (physicalGraphGate (sliceChart h hy).homeo
      (closedBall (0 : normalHyperplane (ν y)) (R/6)) b.lower b.upper micro).support := by
    rw [← hgate]
    exact hx
  have hnear : ∃ q ∈ frontier Y, dist x q < micro + R/128 := by
    rcases hxs with (hband | hlow) | hup
    · obtain ⟨z, hz, rfl⟩ := hband
      have hzbox : z ∈ closedBall (0 : normalHyperplane (ν y)) (7*R/40) ×ˢ
          Icc (-(R/128)) (R/128) := by
        refine ⟨hsub hz.1, ?_, ?_⟩
        · have := (abs_le.mp (b.lower_height _ (hsub hz.1))).1
          linarith [hz.2.1]
        · have := (abs_le.mp (b.upper_height _ (hsub hz.1))).2
          linarith [hz.2.2]
      obtain ⟨q, hq, hd⟩ := sliceChart_homeo_near h hy hzbox
      exact ⟨q, hq, by linarith [b.micro_pos]⟩
    · obtain ⟨p, hp, hpx⟩ := mem_thickening_iff.mp hlow
      obtain ⟨q, hq, hd⟩ := hsheet b.lower b.lower_height p hp
      exact ⟨q, hq, by linarith [dist_triangle x p q]⟩
    · obtain ⟨p, hp, hpx⟩ := mem_thickening_iff.mp hup
      obtain ⟨q, hq, hd⟩ := hsheet b.upper b.upper_height p hp
      exact ⟨q, hq, by linarith [dist_triangle x p q]⟩
  obtain ⟨q, hq, hxq⟩ := hnear
  have hmicro : micro ≤ R/2 := by
    have := b.micro_le
    linarith
  intro w hw
  rw [← thickening_closure, mem_thickening_iff]
  refine ⟨q, hq.1, ?_⟩
  have h1 : dist w x < R := hw
  linarith [dist_triangle w x q]

/-- **The tent bump.** Lower sheet the boundary itself, upper sheet the tent
of slope `1/48` over the disc of radius `R/6`. -/
def tentBump (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y) {micro : ℝ}
    (hmicro : 0 < micro) (hmicroR : micro ≤ R/2) :
    BumpData (sliceChart h hy) (R/6) micro where
  s_pos := by have := h.pos; positivity
  s_le := by have := h.pos; linarith
  micro_pos := hmicro
  micro_le := by linarith
  lower := fun _ => 0
  upper := fun v => (1/48) * max 0 (R/6 - ‖v‖)
  lower_lip := (LipschitzWith.const (0:ℝ)).lipschitzOnWith.weaken (by positivity)
  upper_lip := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v _ u _
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/48)]
    have h1 : |max 0 (R/6 - ‖v‖) - max 0 (R/6 - ‖u‖)| ≤ |(R/6 - ‖v‖) - (R/6 - ‖u‖)| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    have h2 : |(R/6 - ‖v‖) - (R/6 - ‖u‖)| ≤ dist v u := by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, abs_sub_comm]
      exact abs_norm_sub_norm_le v u
    have hcoe : ((1/48 : ℝ≥0) : ℝ) = 1/48 := by norm_num
    rw [hcoe]
    nlinarith [dist_nonneg (x := v) (y := u)]
  lower_height := fun _ _ => by
    have := h.pos
    rw [abs_zero]
    positivity
  upper_height := fun v _ => by
    have hR := h.pos
    have h0 : 0 ≤ max 0 (R/6 - ‖v‖) := le_max_left _ _
    have h1 : max 0 (R/6 - ‖v‖) ≤ R/6 := max_le (by positivity) (by linarith [norm_nonneg v])
    rw [abs_of_nonneg (by positivity)]
    linarith
  boundary := fun v hv => by
    rw [dist_zero_right] at hv
    simp [hv]
  interior := fun v hv => by
    rw [dist_zero_right] at hv
    have : 0 < R/6 - ‖v‖ := by linarith
    rw [max_eq_right this.le]
    positivity

/-- **A standard gate of radius `R` at every boundary point.** In ambient
dimension at least two, for every microscopic thickness at most `R/2`, each
boundary point of a region with two-sided tangent balls of radius `R` has a
tent-bump gate in the fixed standard family at radius `R`, inside a ball of
radius `R` contained in `B_{2R}(Y)`. -/
theorem exists_tent_gate [NeZero d] (hd : 2 ≤ d) (h : TwoSidedBalls Y ν R)
    {y : Ambient d} (hy : y ∈ frontier Y) {micro : ℝ}
    (hmicro : 0 < micro) (hmicroR : micro ≤ R/2) :
    ∃ cfg ∈ standardScheduledConfigurations d micro R,
      cfg.toGate = physicalGraphGate (sliceChart h hy).homeo
        (closedBall (0 : normalHyperplane (ν y)) (R/6))
        (fun _ => 0) (fun v => (1/48) * max 0 (R/6 - ‖v‖)) micro ∧
      ∃ x, cfg.support ⊆ ball x R ∧ ball x R ⊆ thickening (2*R) Y :=
  exists_reference_gate hd h hy (tentBump h hy hmicro hmicroR)

theorem sliceHeight_zero (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y) :
    sliceHeight h hy 0 = 0 := by
  have hR := h.pos
  have h0 := ((h.exists_localGraph hy).choose_spec.1 0 (inner_zero_left _)
    (by rw [norm_zero]; positivity)).2.1
  rw [norm_zero] at h0
  have h1 : 39 * R * |sliceHeight h hy 0| ≤ 0 := by
    change 39 * R * |(h.exists_localGraph hy).choose 0| ≤ 0
    linarith
  have h2 : |sliceHeight h hy 0| ≤ 0 := by
    have := abs_nonneg (sliceHeight h hy 0)
    nlinarith
  exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))

/-- The chart is centered at the boundary point. -/
theorem sliceChart_homeo_zero (h : TwoSidedBalls Y ν R) {y : Ambient d} (hy : y ∈ frontier Y) :
    (sliceChart h hy).homeo (0, 0) = y := by
  have hR := h.pos
  have hz : ((0, 0) : normalHyperplane (ν y) × ℝ) ∈
      closedBall (0 : normalHyperplane (ν y)) (7*R/40) ×ˢ Icc (-(R/128)) (R/128) :=
    ⟨mem_closedBall_self (by positivity), by constructor <;> linarith⟩
  rw [(sliceChart h hy).homeo_eq hz]
  change slicePoint h hy 0 + (0:ℝ) • ν (slicePoint h hy 0) = y
  rw [zero_smul, add_zero]
  change y + ((0 : normalHyperplane (ν y)) : Ambient d) +
    sliceHeight h hy ((0 : normalHyperplane (ν y)) : Ambient d) • ν y = y
  rw [Submodule.coe_zero, sliceHeight_zero, zero_smul, add_zero, add_zero]

/-- **A standard gate of radius `R` through every boundary point.** The
tent-bump gate at `y` has `y` in its input region, belongs to the fixed
standard family at radius `R`, and lies in a ball of radius `R` contained in
`B_{2R}(Y)`. -/
theorem exists_tent_gate_at [NeZero d] (hd : 2 ≤ d) (h : TwoSidedBalls Y ν R)
    {y : Ambient d} (hy : y ∈ frontier Y) {micro : ℝ}
    (hmicro : 0 < micro) (hmicroR : micro ≤ R/2) :
    ∃ cfg ∈ standardScheduledConfigurations d micro R,
      y ∈ cfg.input ∧ ∃ x, cfg.support ⊆ ball x R ∧ ball x R ⊆ thickening (2*R) Y := by
  have hR := h.pos
  obtain ⟨cfg, hcfg, hgate, hx⟩ := exists_tent_gate hd h hy hmicro hmicroR
  refine ⟨cfg, hcfg, ?_, hx⟩
  have hin : cfg.input = (physicalGraphGate (sliceChart h hy).homeo
      (closedBall (0 : normalHyperplane (ν y)) (R/6))
      (fun _ => 0) (fun v => (1/48) * max 0 (R/6 - ‖v‖)) micro).input :=
    congrArg Gate.input hgate
  rw [hin]
  apply self_subset_thickening hmicro
  refine ⟨(0, 0), ⟨mem_closedBall_self (by positivity), rfl⟩, sliceChart_homeo_zero h hy⟩

section Embedded

open Geometry.TameParameterSpace
open scoped Manifold ContDiff

universe v w

variable [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N}

/-- **Standard gates at the tame radius of an embedded slice.** For an
embedded region tame at radius `R` with an embedded outer collar of width
`w > R`, in ambient dimension at least two, every boundary point lies in the
input region of a gate of the fixed standard family at radius `R`, inside a
ball of radius `R` contained in `B_{2R}` of the region. -/
theorem exists_tent_gate_of_embedded (hd : 2 ≤ d) (p : Point b R)
    (hinj : Function.Injective p.f.map) {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w)) (n : N)
    {micro : ℝ} (hmicro : 0 < micro) (hmicroR : micro ≤ R/2) :
    ∃ cfg ∈ standardScheduledConfigurations d micro R,
      p.f.boundaryMap n ∈ cfg.input ∧
      ∃ x, cfg.support ⊆ ball x R ∧ ball x R ⊆ thickening (2*R) (range p.f.map) := by
  have h := twoSidedBalls p hinj hRw hwa hemb
  have hy : p.f.boundaryMap n ∈ frontier (range p.f.map) :=
    SectionNine.BridgeSpine.embedded_boundary_frontier p hinj ▸ mem_range_self n
  exact exists_tent_gate_at hd h hy hmicro hmicroR

end Embedded

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.slice_displacement,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.sliceChart,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_reference_gate,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.tentBump,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_tent_gate,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_tent_gate_at,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_tent_gate_of_embedded] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
