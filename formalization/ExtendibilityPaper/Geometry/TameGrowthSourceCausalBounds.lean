import ExtendibilityPaper.Geometry.TameGrowthMacroCircuit
import ExtendibilityPaper.Geometry.TameGrowthGraphContainment

/-!
# Intrinsic source bounds for growth-circuit causal cones

Gate diameters are measured in the capped intrinsic boundary metric and the
product maximum metric on the source collar. A cone shorter than the cap is
therefore controlled in actual intrinsic distance. Short cones stay in the
same source graph, without identifying different sheets of an immersion.
-/

noncomputable section

open Set Finset
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- An intrinsic horizontal radius and a signed vertical radius give an
actual product-metric diameter bound on the source collar. -/
theorem source_support_pairwise_dist_le (hR : 0 < R)
    {S : Set (N × ℝ)} {center : N} {a depth start : ℝ}
    (ha : 0 ≤ a) (hdepth : depth ≤ 8*a)
    (hsupport : S ⊆ {x | f.boundaryEDist center x < ENNReal.ofReal (8*a)} ×ˢ Set.univ)
    (hheight : ∀ p ∈ S, |p.2-start| ≤ depth) :
    letI : MetricSpace N := f.boundaryMetric R hR
    ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 16*a := by
  let : MetricSpace N := f.boundaryMetric R hR
  intro p hp q hq
  have hcp : dist center p.1 ≤ 8*a :=
    f.boundaryMetric_dist_le_of_boundaryEDist_le R hR (by positivity) (hsupport hp).1.le
  have hcq : dist center q.1 ≤ 8*a :=
    f.boundaryMetric_dist_le_of_boundaryEDist_le R hR (by positivity) (hsupport hq).1.le
  have hhorizontal : dist p.1 q.1 ≤ 16*a := by
    have htri := dist_triangle p.1 center q.1
    rw [dist_comm p.1 center] at htri
    linarith
  have hpheight := abs_le.mp (hheight p hp)
  have hqheight := abs_le.mp (hheight q hq)
  have hvertical : dist p.2 q.2 ≤ 16*a := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact max_le hhorizontal hvertical

variable {I : Type*} [Fintype I] {m : ℕ}

/-- Every actual gate occurring in the repeated fixed-radius schedule has
source support diameter at most `16a`. -/
theorem macro_source_circuit_supportBound
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro : ℝ}
    (hr : 0 < r₁) (hscale : 128*r₁ ≤ R) (hmicro : 0 ≤ micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁))
    (htotal : ∀ x, macroNetScale r₁ ≤ weightTotal
      (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (C : Circuit (N × ℝ))
    (hgate : ∀ L ∈ C, ∀ j : Fin L.count, ∃ k : Fin (macroPasses m), ∃ i,
      L.gate j = shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
        (scheduleGrowth m (macroNetScale r₁)) micro (macroStart m r₁ k.val) i ∧
      (L.gate j).support ⊆
        {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*macroNetScale r₁)} ×ˢ Set.univ) :
    letI : MetricSpace N := f.boundaryMetric R hR
    ∀ L ∈ C, L.SupportBound (16*macroNetScale r₁) := by
  let : MetricSpace N := f.boundaryMetric R hR
  obtain ⟨ha, hnetScale, _, _⟩ := macroNetScale_budgets hr hscale
  obtain ⟨hgrowth, _, _, _, _, hdepth, _, _⟩ :=
    macro_schedule_budgets hm hr hscale hmicro hmicroMax
  have hsmall : 2*macroNetScale r₁ < R/8 := by linarith
  intro L hL j
  obtain ⟨k, i, hi, hsupport⟩ := hgate L hL j
  apply source_support_pairwise_dist_le hR ha.le (by linarith :
    scheduleGrowth m (macroNetScale r₁)+4*m*micro+4*micro ≤ 8*macroNetScale r₁) hsupport
  intro p hp
  exact shiftedCoordinateSourceGate_support_height hc hR center graph color ha hgrowth.le hmicro
    hsmall htotal i (hi ▸ hp)

/-- The actual gate diameter gives a source-collar causal radius equal to
the circuit depth times `16a`. -/
theorem source_circuit_cone_near (hR : 0 < R) (C : Circuit (N × ℝ))
    {a : ℝ} (ha : 0 ≤ a)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*a)) :
    letI : MetricSpace N := f.boundaryMetric R hR
    ∀ (S : Set (N × ℝ)) (p : N × ℝ), p ∈ C.cone S →
      ∃ q ∈ S, dist p q ≤ (C.length : ℝ)*(16*a) := by
  let : MetricSpace N := f.boundaryMetric R hR
  intro S p hp
  exact C.cone_near (by positivity) hC hp

/-- Pairwise source-collar distances in the cone grow by at most twice the
depth times the proved support diameter. -/
theorem source_circuit_cone_pairwise_dist_le (hR : 0 < R) (C : Circuit (N × ℝ))
    {a : ℝ} (ha : 0 ≤ a)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*a)) :
    letI : MetricSpace N := f.boundaryMetric R hR
    ∀ (S : Set (N × ℝ)) (D : ℝ),
      (∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D) →
      ∀ p ∈ C.cone S, ∀ q ∈ C.cone S,
        dist p q ≤ D + 2*(C.length : ℝ)*(16*a) := by
  let : MetricSpace N := f.boundaryMetric R hR
  intro S D hS p hp q hq
  exact C.cone_pairwise_dist_le (by positivity) hC hS hp hq

/-- Below the cap radius, finite-metric cone bounds are actual intrinsic
source bounds. The output neighborhood is also measured on the source. -/
theorem source_cone_boundaryEDist_lt (hR : 0 < R) (C : Circuit (N × ℝ))
    {Δ b s : ℝ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hsR : s ≤ R)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound Δ)
    {S : Set (N × ℝ)} {center : N} (hb : 0 ≤ b)
    (hS : ∀ p ∈ S, f.boundaryEDist center p.1 ≤ ENNReal.ofReal b)
    (hmargin : b + (C.length : ℝ)*Δ < s) :
    ∀ p ∈ C.cone S, f.boundaryEDist center p.1 < ENNReal.ofReal s := by
  let : MetricSpace N := f.boundaryMetric R hR
  intro p hp
  obtain ⟨q, hq, hpq⟩ := C.cone_near hΔ hC hp
  have hcq : dist center q.1 ≤ b :=
    f.boundaryMetric_dist_le_of_boundaryEDist_le R hR hb (hS q hq)
  have hpq' : dist p.1 q.1 ≤ (C.length : ℝ)*Δ :=
    (le_max_left _ _).trans hpq
  apply (f.boundaryMetric_dist_lt_iff R hR hs hsR center p.1).mp
  have htri := dist_triangle center q.1 p.1
  rw [dist_comm q.1 p.1] at htri
  linarith

/-- A sufficiently short cone lies entirely on the graph belonging to the
same source center. Ambient self-intersections do not enter this argument. -/
theorem LocalBoundaryGraph.source_cone_subset_graph
    {center : N} (g : f.LocalBoundaryGraph normal center (R/8))
    (hR : 0 < R) (C : Circuit (N × ℝ)) {Δ b : ℝ} (hΔ : 0 ≤ Δ) (hb : 0 ≤ b)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound Δ)
    {S : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist center p.1 ≤ ENNReal.ofReal b)
    (hmargin : b + (C.length : ℝ)*Δ < R/8) :
    C.cone S ⊆ (g.map '' Metric.ball (f.projectedBoundary normal center center) (R/8)) ×ˢ Set.univ := by
  let s := (b + (C.length : ℝ)*Δ + R/8)/2
  have hlength : 0 ≤ (C.length : ℝ)*Δ := by positivity
  have hs : 0 < s := by dsimp [s]; linarith
  have hsr : s < R/8 := by dsimp [s]; linarith
  have hmargin' : b + (C.length : ℝ)*Δ < s := by dsimp [s]; linarith
  have hcone := source_cone_boundaryEDist_lt hR C hΔ hs.le (by linarith) hC hb hS hmargin'
  intro p hp
  exact ⟨g.mem_range_of_boundaryEDist_lt hs hsr (hcone p hp), Set.mem_univ _⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.source_support_pairwise_dist_le,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_source_circuit_supportBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.source_circuit_cone_near,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.source_circuit_cone_pairwise_dist_le,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.source_cone_boundaryEDist_lt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.source_cone_subset_graph] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
