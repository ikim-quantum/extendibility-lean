import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosure

/-!
# Quantitative causal injectivity for the actual macro circuit

The macro circuit has `61440 m²` layers and actual source support diameter
at most `16(r₁/12)`. Its causal radius is therefore `81920 m² r₁`.
A concrete dimension-dependent curvature scale leaves the whole causal
cone inside a single injective normal chart. The vertical bounds stay fixed
through the circuit instead of accumulating with its depth.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.Geometry

namespace TameGrowth

/-- Source distance propagated by the complete macro circuit. -/
def macroCausalRadius (m : ℕ) (r₁ : ℝ) : ℝ := 81920 * (m : ℝ)^2 * r₁

/-- A coarse explicit curvature scale giving a strict margin for all output
neighborhoods of intrinsic radius at most `r₁`. -/
def macroCausalCurvatureFactor (m : ℕ) : ℝ := 2621440 * (m : ℝ)^2 + 256

theorem macroCausalRadius_eq_length_mul (m : ℕ) (r₁ : ℝ) :
    ((61440*m^2 : ℕ) : ℝ) * (16*macroNetScale r₁) = macroCausalRadius m r₁ := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, macroNetScale, macroCausalRadius]
  ring

theorem macroCausalCurvatureFactor_ge (m : ℕ) : 256 ≤ macroCausalCurvatureFactor m := by
  unfold macroCausalCurvatureFactor
  nlinarith [sq_nonneg (m : ℝ)]

/-- The chosen constant leaves at least seven output radii of slack after
adding the output radius and the whole circuit's causal radius. -/
theorem macroCausal_margin {m : ℕ} {r₁ R b : ℝ} (hr : 0 < r₁)
    (hscale : macroCausalCurvatureFactor m * r₁ ≤ R) (hb : b ≤ r₁) :
    b + macroCausalRadius m r₁ < R/32 := by
  unfold macroCausalCurvatureFactor macroCausalRadius at *
  nlinarith

theorem macroCausal_scale {m : ℕ} {r₁ R : ℝ} (hr : 0 < r₁)
    (hscale : macroCausalCurvatureFactor m * r₁ ≤ R) : 256*r₁ ≤ R :=
  (mul_le_mul_of_nonneg_right (macroCausalCurvatureFactor_ge m) hr.le).trans hscale

end TameGrowth

namespace ImmersedRegion

open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {I : Type*} [Fintype I] {m : ℕ}

/-- The exact depth converts the already proved support diameter into the
explicit macro causal radius. -/
theorem macro_source_circuit_cone_near (hR : 0 < R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    {r₁ : ℝ} (hr : 0 < r₁)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r₁)) :
    letI : MetricSpace N := f.boundaryMetric R hR
    ∀ (S : Set (N × ℝ)) (p : N × ℝ), p ∈ C.cone S →
      ∃ q ∈ S, dist p q ≤ macroCausalRadius m r₁ := by
  let : MetricSpace N := f.boundaryMetric R hR
  intro S p hp
  have h := source_circuit_cone_near hR C (macroNetScale_pos hr).le hC S p hp
  rwa [hlen, macroCausalRadius_eq_length_mul] at h

/-- The existing signed gate strip lies in the valid vertical coordinate
interval under the curvature scale used for causal injectivity. -/
theorem macro_source_gate_strip_subset {r₁ : ℝ} (hr : 0 < r₁)
    (hscale : macroCausalCurvatureFactor m * r₁ ≤ R) :
    (Set.univ : Set N) ×ˢ Icc (-2*r₁-r₁/2) (3*r₁+r₁/2) ⊆
      Set.univ ×ˢ Icc (-R/32) (R/32) := by
  have hR := macroCausal_scale hr hscale
  intro p hp
  exact ⟨Set.mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- The final circuit's exact depth, support diameter, and fixed vertical
strip suffice for physical injectivity of each short output cone. -/
theorem LocalBoundaryGraph.macro_cone_injective_of_controls
    {outputCenter : N} (g : f.LocalBoundaryGraph normal outputCenter (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {r₁ : ℝ} (hr : 0 < r₁) (hscale : macroCausalCurvatureFactor m * r₁ ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r₁))
    (hgateStrip : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆
      Set.univ ×ˢ Icc (-2*r₁-r₁/2) (3*r₁+r₁/2))
    {S : Set (N × ℝ)} {b : ℝ} (hb : 0 ≤ b) (hbr : b ≤ r₁)
    (hS : ∀ p ∈ S, f.boundaryEDist outputCenter p.1 ≤ ENNReal.ofReal b)
    (hSheight : S ⊆ Set.univ ×ˢ Icc (-R/32) (R/32)) :
    Set.InjOn (f.sourceOffsetMap normal) (C.cone S) := by
  apply g.source_circuit_cone_injective hc hR C
    (mul_nonneg (by norm_num) (macroNetScale_pos hr).le) hb hC hS _ hSheight
    (fun L hL j => (hgateStrip L hL j).trans (macro_source_gate_strip_subset hr hscale))
  rw [hlen, macroCausalRadius_eq_length_mul]
  exact macroCausal_margin hr hscale hbr

/-- Curvature and compactness provide the needed graph at the output
center; no chart is supplied to this circuit-facing injectivity theorem. -/
theorem CurvatureBound.macro_cone_injective_of_controls [CompactSpace N]
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {r₁ : ℝ} (hr : 0 < r₁) (hscale : macroCausalCurvatureFactor m * r₁ ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r₁))
    (hgateStrip : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆
      Set.univ ×ˢ Icc (-2*r₁-r₁/2) (3*r₁+r₁/2))
    {outputCenter : N} {S : Set (N × ℝ)} {b : ℝ} (hb : 0 ≤ b) (hbr : b ≤ r₁)
    (hS : ∀ p ∈ S, f.boundaryEDist outputCenter p.1 ≤ ENNReal.ofReal b)
    (hSheight : S ⊆ Set.univ ×ˢ Icc (-R/32) (R/32)) :
    Set.InjOn (f.sourceOffsetMap normal) (C.cone S) := by
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR outputCenter
  exact g.macro_cone_injective_of_controls hc hR hr hscale C hlen hC hgateStrip hb hbr hS hSheight

/-- Actual macro gate occurrences give a causal cone on which the original
physical normal-offset map is injective. All support and diameter premises
are derived from the gates of the schedule. Only the output neighborhood
and its vertical location are supplied here. -/
theorem LocalBoundaryGraph.macro_source_circuit_cone_injective
    {outputCenter : N} (g : f.LocalBoundaryGraph normal outputCenter (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro : ℝ}
    (hr : 0 < r₁) (hscale : macroCausalCurvatureFactor m * r₁ ≤ R)
    (hmicro : 0 ≤ micro) (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁))
    (htotal : ∀ x, macroNetScale r₁ ≤ weightTotal
      (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hgate : ∀ L ∈ C, ∀ j : Fin L.count, ∃ k : Fin (macroPasses m), ∃ i,
      L.gate j = shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
        (scheduleGrowth m (macroNetScale r₁)) micro (macroStart m r₁ k.val) i ∧
      (L.gate j).support ⊆
        {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*macroNetScale r₁)} ×ˢ
          Icc (-2*r₁-r₁/2) (3*r₁+r₁/2))
    {S : Set (N × ℝ)} {b : ℝ} (hb : 0 ≤ b) (hbr : b ≤ r₁)
    (hS : ∀ p ∈ S, f.boundaryEDist outputCenter p.1 ≤ ENNReal.ofReal b)
    (hSheight : S ⊆ Set.univ ×ˢ Icc (-R/32) (R/32)) :
    Set.InjOn (f.sourceOffsetMap normal) (C.cone S) := by
  have hscale' : 128*r₁ ≤ R := by linarith [macroCausal_scale hr hscale]
  have hC := macro_source_circuit_supportBound hc hR center graph color hm hr hscale'
    hmicro hmicroMax htotal C (by
      intro L hL j
      obtain ⟨k,i,heq,hsupport⟩ := hgate L hL j
      exact ⟨k,i,heq,fun p hp => ⟨(hsupport hp).1,Set.mem_univ _⟩⟩)
  have hgateHeight : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ Set.univ ×ˢ Icc (-R/32) (R/32) := by
    intro L hL j
    obtain ⟨k,i,heq,hsupport⟩ := hgate L hL j
    intro p hp
    exact macro_source_gate_strip_subset hr hscale ⟨Set.mem_univ _,(hsupport hp).2⟩
  apply g.source_circuit_cone_injective hc hR C
    (mul_nonneg (by norm_num) (macroNetScale_pos hr).le) hb hC hS _ hSheight hgateHeight
  rw [hlen, macroCausalRadius_eq_length_mul]
  exact macroCausal_margin hr hscale hbr

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameGrowth.macroCausalRadius_eq_length_mul,
      ``ExtendibilityPaper.Geometry.TameGrowth.macroCausal_margin,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_source_circuit_cone_near,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_cone_injective_of_controls,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.macro_cone_injective_of_controls,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_source_circuit_cone_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
