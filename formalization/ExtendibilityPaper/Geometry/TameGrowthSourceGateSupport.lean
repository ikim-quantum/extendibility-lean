import ExtendibilityPaper.Geometry.TameGrowthGraphGate
import ExtendibilityPaper.Geometry.TameGrowthGraphDistance

/-!
# Physical gate support remains in the intended source neighborhood

A chart with inverse Lipschitz constant two pulls physical microscopic
neighborhoods back to coordinate neighborhoods of radius twice the micro
scale. Bounded graph sheets therefore give explicit horizontal and vertical
support bounds. The actual source graph converts the horizontal bound to
intrinsic boundary distance, retaining the distinction between source sheets.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry

namespace TameGrowth

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A physical graph gate: the band is mapped through the chart, and the
sheet neighborhoods are measured in the physical ambient metric. -/
def physicalGraphGate (e : (X × ℝ) ≃ₜ Y) (U : Set X)
    (lower upper : X → ℝ) (micro : ℝ) : Gate Y :=
  Gate.replacement (e '' graphBand U lower upper)
    (Metric.thickening micro (e '' graphSheet U lower))
    (Metric.thickening micro (e '' graphSheet U upper))

/-- Physical sheet neighborhoods pull back to the coordinate rectangle
expanded by twice the microscopic radius in each direction. -/
theorem physicalGraphGate_support_preimage_subset
    (e : (X × ℝ) ≃ₜ Y) (hinverse : LipschitzWith 2 e.symm)
    {c : X} {s micro depth : ℝ} (hmicro : 0 ≤ micro)
    {lower upper : X → ℝ}
    (hlower : ∀ x ∈ Metric.closedBall c s, |lower x| ≤ depth)
    (hupper : ∀ x ∈ Metric.closedBall c s, |upper x| ≤ depth) :
    e ⁻¹' (physicalGraphGate e (Metric.closedBall c s) lower upper micro).support ⊆
      Metric.closedBall c (s + 2*micro) ×ˢ Icc (-depth - 2*micro) (depth + 2*micro) := by
  have hsheet (h : X → ℝ) (hh : ∀ x ∈ Metric.closedBall c s, |h x| ≤ depth)
      {p : X × ℝ} (hp : e p ∈ Metric.thickening micro (e '' graphSheet (Metric.closedBall c s) h)) :
      p ∈ Metric.closedBall c (s + 2*micro) ×ˢ Icc (-depth - 2*micro) (depth + 2*micro) := by
    obtain ⟨z, ⟨q, hq, rfl⟩, hpq⟩ := Metric.mem_thickening_iff.mp hp
    have hinv := hinverse.dist_le_mul (e p) (e q)
    simp only [e.symm_apply_apply, NNReal.coe_ofNat] at hinv
    have hdist : dist p q < 2*micro := hinv.trans_lt (by linarith)
    have hfst : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have hsnd : |p.2 - q.2| ≤ dist p q := le_max_right _ _
    have hheight : |q.2| ≤ depth := hq.2 ▸ hh q.1 hq.1
    have hbounds := abs_le.mp hheight
    have hdiff := abs_le.mp hsnd
    refine ⟨?_, ?_, ?_⟩
    · change dist p.1 c ≤ s + 2*micro
      have htri := dist_triangle p.1 q.1 c
      have hbase : dist q.1 c ≤ s := hq.1
      linarith
    · linarith
    · linarith
  intro p hp
  rcases hp with (hband | hlo) | hhi
  · obtain ⟨q, hq, heq⟩ := hband
    have hqp : q = p := e.injective heq
    subst q
    have hl := (abs_le.mp (hlower p.1 hq.1)).1
    have hu := (abs_le.mp (hupper p.1 hq.1)).2
    refine ⟨?_, ?_, ?_⟩
    · change dist p.1 c ≤ s + 2*micro
      have hbase : dist p.1 c ≤ s := hq.1
      linarith
    · linarith [hq.2.1]
    · linarith [hq.2.2]
  · exact hsheet lower hlower hlo
  · exact hsheet upper hupper hhi

end TameGrowth

namespace ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N}

/-- The physical gate's pullback lies within the explicit intrinsic source
radius and the explicitly enlarged vertical interval. -/
theorem LocalBoundaryGraph.physicalGate_source_support_bound
    {r s micro depth : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (e : (normalHyperplane (normal.map y) × ℝ) ≃ₜ Ambient d)
    (hinverse : LipschitzWith 2 e.symm)
    (hs : 0 < s) (hmicro : 0 ≤ micro) (hsmall : s + 2*micro < r)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) s, |lower x| ≤ depth)
    (hupper : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) s, |upper x| ≤ depth)
    {z : normalHyperplane (normal.map y) × ℝ}
    (hz : e z ∈ (TameGrowth.physicalGraphGate e
      (Metric.closedBall (f.projectedBoundary normal y y) s) lower upper micro).support) :
    f.boundaryEDist y (g.map z.1) ≤ ENNReal.ofReal (2*(s + 2*micro)) ∧
      z.2 ∈ Icc (-depth - 2*micro) (depth + 2*micro) := by
  have hrect := TameGrowth.physicalGraphGate_support_preimage_subset e hinverse hmicro hlower hupper hz
  refine ⟨?_, hrect.2⟩
  have hr : 0 < r := by linarith
  have h := g.boundaryEDist_le_two_mul (Metric.mem_ball_self hr) (hrect.1.trans_lt hsmall)
  rw [g.basepoint] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hrect.1 (by norm_num)

/-- For disk radius `2a` and microscopic radius less than `a`, every point
of the physical gate support belongs to the intrinsic source ball `8a`. -/
theorem LocalBoundaryGraph.physicalGate_source_support_lt_eight
    {r a micro depth : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (e : (normalHyperplane (normal.map y) × ℝ) ≃ₜ Ambient d)
    (hinverse : LipschitzWith 2 e.symm)
    (ha : 0 < a) (hmicro : 0 ≤ micro) (hmicroa : micro < a)
    (hsmall : 2*a + 2*micro < r)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) (2*a), |lower x| ≤ depth)
    (hupper : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) (2*a), |upper x| ≤ depth)
    {z : normalHyperplane (normal.map y) × ℝ}
    (hz : e z ∈ (TameGrowth.physicalGraphGate e
      (Metric.closedBall (f.projectedBoundary normal y y) (2*a)) lower upper micro).support) :
    f.boundaryEDist y (g.map z.1) < ENNReal.ofReal (8*a) := by
  apply (g.physicalGate_source_support_bound e hinverse (by positivity) hmicro hsmall hlower hupper hz).1.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 8*a)).mpr
  linarith

/-- The chart-coordinate support, mapped into the actual source collar,
has the corresponding intrinsic horizontal and vertical bounds. -/
theorem LocalBoundaryGraph.physicalGate_source_support_image_subset
    {r s micro depth : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (e : (normalHyperplane (normal.map y) × ℝ) ≃ₜ Ambient d)
    (hinverse : LipschitzWith 2 e.symm)
    (hs : 0 < s) (hmicro : 0 ≤ micro) (hsmall : s + 2*micro < r)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) s, |lower x| ≤ depth)
    (hupper : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) s, |upper x| ≤ depth) :
    (fun z : normalHyperplane (normal.map y) × ℝ ↦ (g.map z.1, z.2)) ''
      (e ⁻¹' (TameGrowth.physicalGraphGate e
        (Metric.closedBall (f.projectedBoundary normal y y) s) lower upper micro).support) ⊆
    {x | f.boundaryEDist y x ≤ ENNReal.ofReal (2*(s + 2*micro))} ×ˢ
      Icc (-depth - 2*micro) (depth + 2*micro) := by
  rintro p ⟨z, hz, rfl⟩
  exact g.physicalGate_source_support_bound e hinverse hs hmicro hsmall hlower hupper hz

/-- The source image of a radius-`2a` physical gate is contained in the
open intrinsic radius-`8a` cylinder used by the color separation theorem. -/
theorem LocalBoundaryGraph.physicalGate_source_support_image_subset_eight
    {r a micro depth : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (e : (normalHyperplane (normal.map y) × ℝ) ≃ₜ Ambient d)
    (hinverse : LipschitzWith 2 e.symm)
    (ha : 0 < a) (hmicro : 0 ≤ micro) (hmicroa : micro < a)
    (hsmall : 2*a + 2*micro < r)
    {lower upper : normalHyperplane (normal.map y) → ℝ}
    (hlower : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) (2*a), |lower x| ≤ depth)
    (hupper : ∀ x ∈ Metric.closedBall (f.projectedBoundary normal y y) (2*a), |upper x| ≤ depth) :
    (fun z : normalHyperplane (normal.map y) × ℝ ↦ (g.map z.1, z.2)) ''
      (e ⁻¹' (TameGrowth.physicalGraphGate e
        (Metric.closedBall (f.projectedBoundary normal y y) (2*a)) lower upper micro).support) ⊆
    {x | f.boundaryEDist y x < ENNReal.ofReal (8*a)} ×ˢ Set.univ := by
  rintro p ⟨z, hz, rfl⟩
  exact ⟨g.physicalGate_source_support_lt_eight e hinverse ha hmicro hmicroa hsmall hlower hupper hz,
    Set.mem_univ _⟩

end ImmersedRegion

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameGrowth.physicalGraphGate_support_preimage_subset,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.physicalGate_source_support_bound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.physicalGate_source_support_image_subset_eight] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
