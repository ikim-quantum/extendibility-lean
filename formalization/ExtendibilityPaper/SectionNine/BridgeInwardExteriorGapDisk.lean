import ExtendibilityPaper.SectionNine.BridgeInwardExteriorGapModel
import Mathlib.Geometry.Manifold.Instances.Icc

/-! One-sided tameness does not bound the exterior gap.

The lobes `exp (b z)`, `|z| ≤ 1`, with rates `b = (π - δ) / cos δ` and
`0 ≤ δ ≤ 1/4`, form a compact smooth family of immersed disks. Hence one
radius `R` bounds the curvature and gives an inward collar for all of
them. For `δ > 0` the lobe is embedded, and two of its boundary points
face each other across an exterior gap of width at most `2 δ`.

So a planar filled disk can be tame at a fixed radius in the one-sided
sense while its two-sided normal radius is arbitrarily small. In the
source completed by an exterior collar wider than the gap, the sites
behind one facing point occur a second time over the other. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.ExteriorGap
open Geometry WorkingCollar

theorem angle_mem (t : unitInterval) : 0 ≤ (t : ℝ) / 4 ∧ (t : ℝ) / 4 ≤ 1 / 4 :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The closed family of immersed lobes. At `t = 0` the two ends touch. -/
def family (t : unitInterval) : ImmersedRegion 2 (RoundBall.Source 2) (RoundBall.Boundary 2) :=
  region (rate ((t : ℝ) / 4)) (rate_pos (angle_mem t).1 (angle_mem t).2).ne'

theorem contMDiff_rate :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t : unitInterval => rate ((t : ℝ) / 4)) := by
  have smooth : ContDiffOn ℝ ∞ (fun τ : ℝ => rate (τ / 4)) (Ioo (-1) 2) := by
    unfold rate
    refine ContDiffOn.div ?_ ?_ ?_
    · exact (contDiff_const.sub (contDiff_id.div_const 4)).contDiffOn
    · exact (Real.contDiff_cos.comp (contDiff_id.div_const 4)).contDiffOn
    · intro τ hτ
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hτ.1, Real.two_le_pi], by linarith [hτ.2, Real.two_le_pi]⟩).ne'
  exact smooth.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc
    (fun t => ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)

theorem contMDiff_expMap_rate :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun z : unitInterval × RoundBall.Source 2 => expMap (rate ((z.1 : ℝ) / 4)) z.2.val) := by
  have time : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
      (fun z : unitInterval × RoundBall.Source 2 => rate ((z.1 : ℝ) / 4)) :=
    contMDiff_rate.comp contMDiff_fst
  have point : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun z : unitInterval × RoundBall.Source 2 => z.2.val) :=
    (RoundBall.contMDiff_coe 2).comp contMDiff_snd
  have pair : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × Ambient 2) ∞
      (fun z : unitInterval × RoundBall.Source 2 => (rate ((z.1 : ℝ) / 4), z.2.val)) :=
    time.prodMk_space point
  have smooth : ContMDiff 𝓘(ℝ, ℝ × Ambient 2) (𝓡 2) ∞ (fun p : ℝ × Ambient 2 => expMap p.1 p.2) :=
    contDiff_expMap.contMDiff
  have total := smooth.comp pair
  exact total

theorem contMDiff_family :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 2) ∞
      (fun z : unitInterval × RoundBall.Source 2 => (family z.1).map z.2) :=
  contMDiff_expMap_rate

/-- In the limiting immersion the two ends have a common boundary point. -/
theorem family_zero_touch :
    (family 0).boundaryMap (tip 0 (Or.inl rfl)) = (family 0).boundaryMap (tip 0 (Or.inr rfl)) := by
  have zero : ((0 : unitInterval) : ℝ) / 4 = 0 := by simp
  change expMap (rate (((0 : unitInterval) : ℝ) / 4)) (tip 0 (Or.inl rfl) : Ambient 2) =
    expMap (rate (((0 : unitInterval) : ℝ) / 4)) (tip 0 (Or.inr rfl) : Ambient 2)
  rw [zero, expMap_tip le_rfl (by norm_num), expMap_tip le_rfl (by norm_num)]
  simp [tipImage]

/-- One radius is a curvature bound and an inward collar radius for the
whole family, including the limiting immersion. -/
theorem exists_uniform_radius :
    ∃ R : ℝ, 0 < R ∧ ∀ t : unitInterval, ∃ ν : (family t).UnitNormal,
      (family t).CurvatureBound ν R ∧ Nonempty ((family t).InnerNormalCollar ν R) := by
  obtain ⟨R, hR, h⟩ := ImmersedRegion.InnerNormalCollar.exists_uniform_inducedNormal_collars
    (IP := 𝓡∂ 1) (RoundBall.collar 2 0 1 zero_lt_one) zero_lt_one family (fun _ => rfl)
    contMDiff_family
  exact ⟨R, hR, fun t => ⟨_, h t⟩⟩

/-- A planar filled disk with an inward collar and curvature bound at a
fixed radius `R` can have an arbitrarily narrow exterior gap between two
facing boundary points. Its two-sided normal radius is at most the gap. -/
theorem exists_inward_tame_disk_small_exterior_gap :
    ∃ R : ℝ, 0 < R ∧ ∀ η : ℝ, 0 < η →
      ∃ (F : SmoothDiskEmbedding 2) (ν : F.toImmersedRegion.UnitNormal) (g : ℝ),
        F.toImmersedRegion.CurvatureBound ν R ∧
        Nonempty (F.toImmersedRegion.InnerNormalCollar ν R) ∧
        g < η ∧ Nonempty (FacingPair F ν g) ∧ ∀ r, F.IsTameBoundary r → r ≤ g := by
  obtain ⟨R, hR, h⟩ := exists_uniform_radius
  refine ⟨R, hR, fun η hη => ?_⟩
  let τ : ℝ := min 1 η
  have τ0 : 0 < τ := lt_min one_pos hη
  let t : unitInterval := ⟨τ, τ0.le, min_le_left _ _⟩
  have h₀ : 0 < τ / 4 := by positivity
  have h₁ : τ / 4 ≤ 1 / 4 := by linarith [min_le_left 1 η]
  obtain ⟨ν, curv, ⟨v⟩⟩ : ∃ ν : (lobe h₀ h₁).toImmersedRegion.UnitNormal,
      (lobe h₀ h₁).toImmersedRegion.CurvatureBound ν R ∧
        Nonempty ((lobe h₀ h₁).toImmersedRegion.InnerNormalCollar ν R) := h t
  refine ⟨lobe h₀ h₁, ν, gap (τ / 4), curv, ⟨v⟩, ?_, ⟨facingPair h₀ h₁ v hR⟩,
    fun r => lobe_tame_radius_le h₀ h₁⟩
  have bound := gap_le h₀ h₁
  linarith [min_le_right 1 η]

/-- One-sided tameness at radius `R` gives no two-sided normal radius
proportional to `R`. -/
theorem not_exists_uniform_two_sided_radius :
    ¬∃ c : ℝ, 0 < c ∧ ∀ (F : SmoothDiskEmbedding 2) (R : ℝ),
      F.toImmersedRegion.IsTame R → F.IsTameBoundary (c * R) := by
  rintro ⟨c, hc, all⟩
  obtain ⟨R, hR, h⟩ := exists_inward_tame_disk_small_exterior_gap
  obtain ⟨F, ν, g, curv, collar, small, _, bound⟩ := h (c * R) (mul_pos hc hR)
  exact (bound _ (all F R ⟨hR, ν, curv, collar⟩)).not_gt small

/-- The cross-sheet configuration. For every width `c` of the exterior
collar there are a filled disk that is tame at the fixed radius `R` in the
one-sided sense, a facing pair with gap `g`, and a depth `0 < t < R` with
`g + t ≤ c`. The sites `a` and `b` at depth `t` behind the two facing
points are at distance `g + 2 t`. Each occurs a second time in the
completed source, in the exterior strip over the other point, and that
occurrence is not a point of the original disk. A round ball of radius
`1/2` lies in the disk at distance above `1/2` from both sites. -/
theorem exists_inward_tame_disk_cross_sheet_sites :
    ∃ R : ℝ, 0 < R ∧ ∀ c : ℝ, 0 < c →
      ∃ (F : SmoothDiskEmbedding 2) (ν : F.toImmersedRegion.UnitNormal) (g t : ℝ)
        (p : FacingPair F ν g) (ht : 0 ≤ t) (hc : g + t ≤ c) (a b : RoundBall.Source 2),
        F.toImmersedRegion.CurvatureBound ν R ∧
        Nonempty (F.toImmersedRegion.InnerNormalCollar ν R) ∧
        0 < t ∧ t < R ∧
        F.map a = F.boundaryMap p.first - t • ν.map p.first ∧
        F.map b = F.boundaryMap p.second - t • ν.map p.second ∧
        infDist (F.map a) (frontier F.image) = t ∧
        infDist (F.map b) (frontier F.image) = t ∧
        dist (F.map a) (F.map b) = g + 2 * t ∧
        p.exteriorCopy t c ht hc ∉ range (original F.toImmersedRegion.boundary c) ∧
        extendedMap F.toImmersedRegion ν c (p.exteriorCopy t c ht hc) = F.map b ∧
        p.symm.exteriorCopy t c ht hc ∉ range (original F.toImmersedRegion.boundary c) ∧
        extendedMap F.toImmersedRegion ν c (p.symm.exteriorCopy t c ht hc) = F.map a ∧
        ∃ center : Ambient 2, closedBall center (1/2) ⊆ F.image ∧
          ∀ y ∈ closedBall center (1/2), 1/2 < dist y (F.map a) ∧ 1/2 < dist y (F.map b) := by
  obtain ⟨R, hR, h⟩ := exists_uniform_radius
  refine ⟨R, hR, fun c hc => ?_⟩
  let τ : ℝ := min 1 c
  have τ0 : 0 < τ := lt_min one_pos hc
  let s : unitInterval := ⟨τ, τ0.le, min_le_left _ _⟩
  have h₀ : 0 < τ / 4 := by positivity
  have h₁ : τ / 4 ≤ 1 / 4 := by linarith [min_le_left 1 c]
  obtain ⟨ν, curv, ⟨v⟩⟩ : ∃ ν : (lobe h₀ h₁).toImmersedRegion.UnitNormal,
      (lobe h₀ h₁).toImmersedRegion.CurvatureBound ν R ∧
        Nonempty ((lobe h₀ h₁).toImmersedRegion.InnerNormalCollar ν R) := h s
  let p := facingPair h₀ h₁ v hR
  let t : ℝ := min (R / 2) (c / 2)
  have tpos : 0 < t := lt_min (half_pos hR) (half_pos hc)
  have fit : t < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have room : gap (τ / 4) + t ≤ c := by
    have bound := gap_le h₀ h₁
    linarith [min_le_right 1 c, min_le_right (R / 2) (c / 2)]
  obtain ⟨⟨⟨a, ha⟩, da⟩, ⟨⟨b, hb⟩, db⟩, apart⟩ := p.inward_sites v hR tpos.le fit
  refine ⟨lobe h₀ h₁, ν, gap (τ / 4), t, p, tpos.le, room, a, b, curv, ⟨v⟩, tpos, fit, ha, hb,
    ha ▸ da, hb ▸ db, ?_, p.exteriorCopy_notMem_range_original t c tpos.le room,
    (p.extendedMap_exteriorCopy t c tpos.le room).trans hb.symm,
    p.symm.exteriorCopy_notMem_range_original t c tpos.le room,
    (p.symm.extendedMap_exteriorCopy t c tpos.le room).trans ha.symm,
    plane 1, hole_subset h₀ h₁, fun y hy => ⟨?_, ?_⟩⟩
  · rw [ha, hb]
    exact apart
  · rw [ha]
    exact hole_dist_tip_site h₀ h₁ (Or.inl rfl) v hR t hy
  · rw [hb]
    exact hole_dist_tip_site h₀ h₁ (Or.inr rfl) v hR t hy

end ExtendibilityPaper.SectionNine.ExteriorGap

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ExteriorGap.facingPair,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.lobe_tame_radius_le,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.family_zero_touch,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.exists_uniform_radius,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.exists_inward_tame_disk_small_exterior_gap,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.not_exists_uniform_two_sided_radius,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.hole_subset,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.hole_dist_tip_site,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.exists_inward_tame_disk_cross_sheet_sites] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.ExteriorGap.exists_inward_tame_disk_small_exterior_gap
#print axioms ExtendibilityPaper.SectionNine.ExteriorGap.not_exists_uniform_two_sided_radius
#print axioms ExtendibilityPaper.SectionNine.ExteriorGap.exists_inward_tame_disk_cross_sheet_sites
