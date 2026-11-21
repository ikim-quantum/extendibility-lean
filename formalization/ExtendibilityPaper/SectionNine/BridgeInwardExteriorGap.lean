import ExtendibilityPaper.SectionNine.BridgeInwardBallDistance
import ExtendibilityPaper.Geometry.WorkingCollar

/-! Two inward collars that face each other across an exterior gap.

A filled disk with an inward collar at radius `R` may have two boundary
points on a common normal line, with opposite normals and with the open
segment between them outside the disk. The width `g` of that gap is not
controlled by `R`.

Each inward normal segment then lies on the outward normal ray of the
other point. In the source completed by an exterior collar of width
above `g`, the sites behind one point therefore occur a second time, in
the exterior strip over the other point. The two occurrences are distinct
points of the completion with the same physical position. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ExteriorGap
open Geometry WorkingCollar

variable {d : ℕ} [NeZero d]

/-- Two boundary points of a filled disk facing each other along a common
normal line, across an exterior gap of width `g`. -/
structure FacingPair (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal) (g : ℝ) where
  first : RoundBall.Boundary d
  second : RoundBall.Boundary d
  positive : 0 < g
  opposite : ν.map second = -ν.map first
  across : F.boundaryMap second = F.boundaryMap first + g • ν.map first
  exterior : ∀ s ∈ Ioo 0 g, F.boundaryMap first + s • ν.map first ∉ F.image

namespace FacingPair
variable {F : SmoothDiskEmbedding d} {ν : F.toImmersedRegion.UnitNormal} {g : ℝ}
  (p : FacingPair F ν g)

/-- The same pair in the other order. -/
def symm : FacingPair F ν g where
  first := p.second
  second := p.first
  positive := p.positive
  opposite := by rw [p.opposite, neg_neg]
  across := by rw [p.across, p.opposite, smul_neg]; abel
  exterior s hs := by
    have h := p.exterior (g - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have same : F.boundaryMap p.second + s • ν.map p.second =
        F.boundaryMap p.first + (g - s) • ν.map p.first := by
      rw [p.across, p.opposite, sub_smul, smul_neg]; abel
    rwa [same]

@[simp] theorem symm_first : p.symm.first = p.second := rfl
@[simp] theorem symm_second : p.symm.second = p.first := rfl

/-- The site at depth `t` behind the second point lies on the outward
normal ray of the first point, at height `g + t`. -/
theorem second_inward_eq_normalTube (t : ℝ) :
    F.boundaryMap p.second - t • ν.map p.second =
      normalTube F.toImmersedRegion ν (p.first, g + t) := by
  change _ = F.boundaryMap p.first + (g + t) • ν.map p.first
  rw [p.across, p.opposite, add_smul, smul_neg]; abel

theorem first_inward_eq_normalTube (t : ℝ) :
    F.boundaryMap p.first - t • ν.map p.first =
      normalTube F.toImmersedRegion ν (p.second, g + t) :=
  p.symm.second_inward_eq_normalTube t

include p in
/-- The normal tube of the disk is not injective at any radius above the
gap. -/
theorem not_injOn_normalTube {r : ℝ} (hr : g < r) :
    ¬InjOn (normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-r) r) := by
  intro inj
  have eq : normalTube F.toImmersedRegion ν (p.first, g) =
      normalTube F.toImmersedRegion ν (p.second, 0) := by
    change F.boundaryMap p.first + g • ν.map p.first = F.boundaryMap p.second + (0 : ℝ) • ν.map p.second
    rw [p.across, zero_smul, add_zero]
  have same := inj ⟨mem_univ _, by linarith [p.positive], hr⟩
    ⟨mem_univ _, by linarith [p.positive], by linarith [p.positive]⟩ eq
  exact p.positive.ne' (congrArg Prod.snd same)

variable {R : ℝ} (v : F.toImmersedRegion.InnerNormalCollar ν R) (hR : 0 < R)

include v hR in
/-- Both inward normal segments consist of sites of the disk at their
nominal depth. The sites at depth `t` behind the two points are at
distance `g + 2 t`. -/
theorem inward_sites {t : ℝ} (ht : 0 ≤ t) (fit : t < R) :
    let a := F.boundaryMap p.first - t • ν.map p.first
    let b := F.boundaryMap p.second - t • ν.map p.second
    (a ∈ F.image ∧ infDist a (frontier F.image) = t) ∧
      (b ∈ F.image ∧ infDist b (frontier F.image) = t) ∧ dist a b = g + 2 * t := by
  intro a b
  refine ⟨BridgeFrame.inward_normal_depth F v hR p.first ht fit,
    BridgeFrame.inward_normal_depth F v hR p.second ht fit, ?_⟩
  have diff : a - b = -(g + 2 * t) • ν.map p.first := by
    change F.boundaryMap p.first - t • ν.map p.first -
      (F.boundaryMap p.second - t • ν.map p.second) = _
    rw [p.across, p.opposite, neg_smul, add_smul, smul_neg, two_mul, add_smul]; abel
  rw [dist_eq_norm, diff, norm_smul, ν.norm_one, mul_one, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by linarith [p.positive])]

include v hR in
/-- The outward normal ray of the first point leaves the disk for the
width of the gap and then runs through the inward collar of the second
point. -/
theorem outward_ray_mem {s : ℝ} (hs : g ≤ s) (fit : s < g + R) :
    normalTube F.toImmersedRegion ν (p.first, s) ∈ F.image := by
  have h := (p.inward_sites v hR (t := s - g) (by linarith) (by linarith)).2.1.1
  rwa [p.second_inward_eq_normalTube, add_sub_cancel] at h

/-- The point of the exterior strip over the first point at height
`g + t`, in the source completed by an exterior collar of width `c`. -/
def exteriorCopy (t c : ℝ) (ht : 0 ≤ t) (hc : g + t ≤ c) :
    Completion F.toImmersedRegion.boundary c :=
  outer F.toImmersedRegion.boundary c
    (p.first, ⟨-(g + t), neg_le_neg hc, by linarith [p.positive]⟩)

/-- It is not a point of the original source. -/
theorem exteriorCopy_notMem_range_original (t c : ℝ) (ht : 0 ≤ t) (hc : g + t ≤ c) :
    p.exteriorCopy t c ht hc ∉ range (original F.toImmersedRegion.boundary c) := by
  rintro ⟨x, hx⟩
  have height := ((original_eq_outer_iff _ c x _).mp hx).2
  change -(g + t) = 0 at height
  linarith [p.positive]

/-- Its physical position is the site at depth `t` behind the second
point. -/
theorem extendedMap_exteriorCopy (t c : ℝ) (ht : 0 ≤ t) (hc : g + t ≤ c) :
    extendedMap F.toImmersedRegion ν c (p.exteriorCopy t c ht hc) =
      F.boundaryMap p.second - t • ν.map p.second := by
  rw [exteriorCopy, extendedMap_outer]
  change F.boundaryMap p.first - (-(g + t)) • ν.map p.first = _
  rw [p.second_inward_eq_normalTube, neg_smul, sub_neg_eq_add]
  rfl

include v hR in
/-- The second occurrence. The site at depth `t` behind the second point
has an original source point `x`. The exterior copy is a different point
of the completed source with the same physical position. -/
theorem exists_second_occurrence {t c : ℝ} (ht : 0 ≤ t) (fit : t < R) (hc : g + t ≤ c) :
    ∃ x : RoundBall.Source d,
      F.map x = F.boundaryMap p.second - t • ν.map p.second ∧
      infDist (F.map x) (frontier F.image) = t ∧
      p.exteriorCopy t c ht hc ≠ original F.toImmersedRegion.boundary c x ∧
      extendedMap F.toImmersedRegion ν c (p.exteriorCopy t c ht hc) =
        extendedMap F.toImmersedRegion ν c (original F.toImmersedRegion.boundary c x) := by
  have site := (p.inward_sites v hR ht fit).2.1
  obtain ⟨x, hx⟩ := site.1
  refine ⟨x, hx, hx ▸ site.2, fun eq => ?_, ?_⟩
  · exact p.exteriorCopy_notMem_range_original t c ht hc ⟨x, eq.symm⟩
  · rw [p.extendedMap_exteriorCopy, extendedMap_original]
    exact hx.symm

include p v hR in
/-- The completed physical map is not injective once the exterior collar
is at least as wide as the gap. -/
theorem not_injective_extendedMap {c : ℝ} (hc : g ≤ c) :
    ¬Injective (extendedMap F.toImmersedRegion ν c) := by
  intro inj
  obtain ⟨x, _, _, ne, eq⟩ :=
    p.exists_second_occurrence v hR le_rfl hR (c := c) (by linarith)
  exact ne (inj eq)

end FacingPair
end ExtendibilityPaper.SectionNine.ExteriorGap

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.symm,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.not_injOn_normalTube,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.inward_sites,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.outward_ray_mem,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.exteriorCopy_notMem_range_original,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.extendedMap_exteriorCopy,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.exists_second_occurrence,
      ``ExtendibilityPaper.SectionNine.ExteriorGap.FacingPair.not_injective_extendedMap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
