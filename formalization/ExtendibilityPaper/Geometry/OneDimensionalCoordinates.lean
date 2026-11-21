import ExtendibilityPaper.Geometry.TameGrowthScheduleProvenance
import ExtendibilityPaper.Geometry.CircuitTransfer

/-! Actual oriented line coordinates for one-dimensional point recipes. -/
noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional

/-- Unit-speed physical coordinates on the whole one-dimensional ambient space. -/
def line (c n : Ambient 1) (hn : ‖n‖ = 1) : ℝ ≃ₜ Ambient 1 := by
  letI : Subsingleton (normalHyperplane n) := normalHyperplane_subsingleton n hn
  letI : Unique (normalHyperplane n) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  exact ((Homeomorph.uniqueProd (normalHyperplane n) ℝ).symm.trans
    (normalFrame n hn).toHomeomorph).trans (Homeomorph.addLeft c)

@[simp] theorem line_apply (c n : Ambient 1) (hn : ‖n‖ = 1) (t : ℝ) :
    line c n hn t = c + t • n := by
  change c + ((0 : Ambient 1) + t • n) = c + t • n
  simp only [zero_add]

theorem line_dist (c n : Ambient 1) (hn : ‖n‖ = 1) (s t : ℝ) :
    dist (line c n hn s) (line c n hn t) = dist s t := by
  simp only [line_apply, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul, hn, mul_one, Real.norm_eq_abs]

theorem line_isometry (c n : Ambient 1) (hn : ‖n‖ = 1) :
    Isometry (line c n hn) := Isometry.of_dist_eq (line_dist c n hn)

theorem line_image_ball (c n : Ambient 1) (hn : ‖n‖ = 1) (t a : ℝ) :
    line c n hn '' ball t a = ball (line c n hn t) a := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa only [mem_ball, line_dist] using hs
  · intro hx
    refine ⟨(line c n hn).symm x, ?_, (line c n hn).apply_symm_apply x⟩
    simpa only [mem_ball, ← line_dist c n hn, Homeomorph.apply_symm_apply] using hx

def constantLens (l u : ℝ) (h : l < u) : GraphLens (Ambient 0) where
  lower _ := l
  upper _ := u
  lower_lipschitz := (LipschitzWith.const l).weaken (by positivity)
  upper_lipschitz := (LipschitzWith.const u).weaken (by positivity)
  boundary_eq x hx := by
    have : x = 0 := Subsingleton.elim _ _
    simp [this] at hx
  interior_lt _ _ := h

/-- Every oriented interval gives a genuine member of the original standard
point family when its full endpoint gap plus thickness fits the radius. -/
def recipe (c n : Ambient 1) (hn : ‖n‖ = 1) (l u a R : ℝ)
    (hlu : l < u) (ha : 0 < a) (hgap : u-l+a ≤ R) :
    StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a R where
  lens := constantLens l u hlu
  chart := (Homeomorph.uniqueProd (Ambient 0) ℝ).trans (line c n hn)
  localBase _ := c
  localNormal _ := n
  agrees z _ := line_apply c n hn z.2
  thickness_pos := ha
  gap_enclosed := by
    change dist (line c n hn u) (line c n hn l) + a ≤ R
    rw [line_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr hlu)]
    exact hgap

theorem recipe_mem (c n : Ambient 1) (hn : ‖n‖ = 1) (l u a R : ℝ)
    (hlu : l < u) (ha : 0 < a) (hgap : u-l+a ≤ R) :
    (recipe c n hn l u a R hlu ha hgap).configuration ∈
      standardScheduledConfigurations 1 a R := by
  simp only [standardScheduledConfigurations, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem recipe_interior (c n : Ambient 1) (hn : ‖n‖ = 1) (l u a R : ℝ)
    (hlu : l < u) (ha : 0 < a) (hgap : u-l+a ≤ R) :
    (recipe c n hn l u a R hlu ha hgap).interior = line c n hn '' Ioo l u := by
  ext x
  constructor
  · rintro ⟨⟨z,t⟩, ht, rfl⟩
    exact ⟨t, ⟨ht.2.1,ht.2.2⟩, rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(0,t), ⟨by simp,ht⟩, rfl⟩

end ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional

namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe
open OneDimensional
variable {a R : ℝ} (p : StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a R)

theorem localNormal_norm_pos : 0 < ‖p.localNormal 0‖ := by
  have h := p.endpointGap_pos
  rw [p.endpointGap_eq] at h
  exact (mul_pos_iff.mp h).resolve_right (fun h => (norm_nonneg _).not_gt h.2) |>.2

def direction : Ambient 1 := ‖p.localNormal 0‖⁻¹ • p.localNormal 0

theorem direction_norm : ‖p.direction‖ = 1 := by
  simp only [direction, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr p.localNormal_norm_pos)]
  exact inv_mul_cancel₀ p.localNormal_norm_pos.ne'

def lineCoordinates : ℝ ≃ₜ Ambient 1 := line p.lowerEndpoint p.direction p.direction_norm

@[simp] theorem lineCoordinates_zero : p.lineCoordinates 0 = p.lowerEndpoint := by
  simp [lineCoordinates]

theorem chart_eq_lineCoordinates {t : ℝ}
    (ht : p.lens.lower 0 ≤ t ∧ t ≤ p.lens.upper 0) :
    p.chart (0,t) = p.lineCoordinates ((t-p.lens.lower 0)*‖p.localNormal 0‖) := by
  have hclosed : (0,t) ∈ p.lens.closedLens := ⟨by simp,ht⟩
  have hlower : (0,p.lens.lower 0) ∈ p.lens.closedLens :=
    ⟨by simp,le_rfl,(p.lens.interior_lt 0 (by simp)).le⟩
  rw [p.agrees hclosed]
  rw [lineCoordinates, line_apply]
  change p.localBase 0 + t • p.localNormal 0 =
    p.lowerEndpoint + ((t-p.lens.lower 0)*‖p.localNormal 0‖) • p.direction
  rw [show p.lowerEndpoint = p.localBase 0 + p.lens.lower 0 • p.localNormal 0
    from p.agrees hlower]
  simp only [direction, smul_smul]
  rw [mul_assoc, mul_inv_cancel₀ p.localNormal_norm_pos.ne', mul_one, sub_smul]
  abel

theorem lineCoordinates_gap : p.lineCoordinates p.endpointGap = p.upperEndpoint := by
  rw [p.endpointGap_eq]
  exact (p.chart_eq_lineCoordinates ⟨(p.lens.interior_lt 0 (by simp)).le,le_rfl⟩).symm

theorem interior_eq_lineCoordinates :
    p.interior = p.lineCoordinates '' Ioo 0 p.endpointGap := by
  ext x
  constructor
  · rintro ⟨⟨z,t⟩,ht,rfl⟩
    have hz : z = 0 := Subsingleton.elim _ _
    subst z
    refine ⟨(t-p.lens.lower 0)*‖p.localNormal 0‖, ?_,
      (p.chart_eq_lineCoordinates ⟨ht.2.1.le,ht.2.2.le⟩).symm⟩
    constructor
    · exact mul_pos (sub_pos.mpr ht.2.1) p.localNormal_norm_pos
    · rw [p.endpointGap_eq]
      exact mul_lt_mul_of_pos_right (sub_lt_sub_right ht.2.2 _) p.localNormal_norm_pos
  · rintro ⟨s,hs,rfl⟩
    let t := p.lens.lower 0 + s / ‖p.localNormal 0‖
    have hl : p.lens.lower 0 < t := by
      dsimp [t]
      exact lt_add_of_pos_right _ (div_pos hs.1 p.localNormal_norm_pos)
    have hu : t < p.lens.upper 0 := by
      have hs' := hs.2
      rw [p.endpointGap_eq] at hs'
      have := (div_lt_iff₀ p.localNormal_norm_pos).mpr hs'
      dsimp [t]
      linarith
    refine ⟨(0,t), ⟨by simp,hl,hu⟩, ?_⟩
    rw [p.chart_eq_lineCoordinates ⟨hl.le,hu.le⟩]
    congr 1
    dsimp [t]
    rw [add_sub_cancel_left, div_mul_cancel₀ _ p.localNormal_norm_pos.ne']

end ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe
