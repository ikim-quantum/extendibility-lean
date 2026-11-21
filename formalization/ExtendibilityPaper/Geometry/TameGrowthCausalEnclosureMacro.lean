import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureBase
import ExtendibilityPaper.Geometry.TameGrowthMacroCausal
import ExtendibilityPaper.Geometry.TameGrowthRoundEnclosureContains
import ExtendibilityPaper.Geometry.TameGrowthCausalBaseControls

/-! The actual macro circuit's causal source base has a round enclosure.
The horizontal constant comes from its proved depth and gate diameter. -/
noncomputable section
open Set Metric
open scoped Manifold ContDiff ENNReal
namespace ExtendibilityPaper.Geometry
namespace TameGrowth

/-- Eight output radii, the actual macro propagation radius, and one radius
of strict margin. -/
def macroRoundHorizontalFactor (m : ℕ) : ℝ  := 9+81920*(m:ℝ)^2

theorem macroRoundHorizontalFactor_pos (m : ℕ) : 0 < macroRoundHorizontalFactor m := by
  unfold macroRoundHorizontalFactor
  positivity

theorem macroRound_scale {m : ℕ} {r R : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R) :
    128*r ≤ R := by
  have hL := causalRoundFactor_pos (macroRoundHorizontalFactor m) (13/2)
  have hC : 128 ≤ causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2) := by
    unfold causalRoundCurvatureFactor
    nlinarith [sq_nonneg (causalRoundFactor (macroRoundHorizontalFactor m) (13/2))]
  exact (mul_le_mul_of_nonneg_right hC hr.le).trans hscale

end TameGrowth
namespace ImmersedRegion
open TameGrowth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Every actual cone point is intrinsically close to the output center.
The resulting bound is precisely the horizontal input of the round ball. -/
theorem macro_cone_boundaryEDist_lt_round (hR : 0 < R)
    {m : ℕ} {r H : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) H*r ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r))
    {y : N} {S : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r)) :
    ∀ p ∈ C.cone S,
      f.boundaryEDist y p.1 < ENNReal.ofReal (macroRoundHorizontalFactor m*r) := by
  have hD := macroRoundHorizontalFactor_pos m
  apply source_cone_boundaryEDist_lt hR C
    (mul_nonneg (by norm_num) (macroNetScale_pos hr).le) (mul_pos hD hr).le
    ((causalRound_scale_horizontal_box hr hscale).trans (by linarith)) hC (by positivity : 0 ≤ 8*r) hS
  rw [hlen,macroCausalRadius_eq_length_mul]
  unfold macroCausalRadius macroRoundHorizontalFactor
  linarith

/-- The macro input slice has the required slab bounds because it meets
an actual gate. Together with the intrinsic cone bound, this places the
whole causal base on the selected round-ball source branch. -/
theorem LocalBoundaryGraph.macro_causalBase_subset_roundBranch
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r))
    (hbottom : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ p.2)
    {S initial : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, |p.2-q.2| ≤ 4*r)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty)
    (hinitial : initial ⊆ {p | p.2 ≤ -2*r}) :
    C.causalBase initial S ⊆ Set.range (g.inwardBallSection hc hR
      ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
      (causalRoundFactor (macroRoundHorizontalFactor m) (13/2)*r)) := by
  have hhorizontal := macro_cone_boundaryEDist_lt_round hR hr hscale C hlen hC hS
  intro p hp
  have hlo := C.cone_height_lower_of_support_hit S (by positivity : 0 ≤ 4*r)
    hbottom hdiam hactive p hp.2
  have ht : p.2 ∈ Icc (-(13/2:ℝ)*r) (-2*r) :=
    ⟨by linarith,hinitial hp.1⟩
  apply g.mem_range_inwardBallSection_of_boundaryEDist_lt hc hR
  · exact (hhorizontal p hp.2).trans_le
      (ENNReal.ofReal_le_ofReal (causalRound_scale_horizontal_box hr hscale))
  · have hbottom := causalRound_scale_vertical_box hr hscale
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · exact g.sourceOffsetMap_mem_causalRoundBall hc (macroRoundHorizontalFactor_pos m)
      hr hscale (hhorizontal p hp.2) ht.1 ht.2

/-- Every query is either unchanged by the whole circuit, or its actual
causal input base is contained in the constructed round source branch. -/
theorem LocalBoundaryGraph.macro_causalBase_unchanged_or_roundBranch
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r))
    (hbottom : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ p.2)
    {S initial : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, |p.2-q.2| ≤ 4*r)
    (hinitial : initial ⊆ {p | p.2 ≤ -2*r}) :
    C.cone S = S ∨
      C.causalBase initial S ⊆ Set.range (g.inwardBallSection hc hR
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
        (causalRoundFactor (macroRoundHorizontalFactor m) (13/2)*r)) := by
  rcases C.inactive_or_support_hit S with h | hactive
  · exact Or.inl h
  · exact Or.inr (g.macro_causalBase_subset_roundBranch hc hR hr hscale C hlen hC
      hbottom hS hdiam hactive hinitial)

/-- Circuit-facing form: the actual scheduled gates supply both the
diameter and fixed lower support bound. No causal-base slab is assumed. -/
theorem LocalBoundaryGraph.macro_source_circuit_causalBase_unchanged_or_roundBranch
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {I : Type*} [Fintype I] {m : ℕ}
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r micro : ℝ}
    (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (hmicro : 0 ≤ micro) (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r))
    (htotal : ∀ x, macroNetScale r ≤ weightTotal
      (coordinateTentFamily center graph (2*macroNetScale r)) x)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hgate : ∀ L ∈ C, ∀ j : Fin L.count, ∃ k : Fin (macroPasses m), ∃ i,
      L.gate j = shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r)
        (scheduleGrowth m (macroNetScale r)) micro (macroStart m r k.val) i ∧
      (L.gate j).support ⊆
        {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*macroNetScale r)} ×ˢ
          Icc (-2*r-r/2) (3*r+r/2))
    {S initial : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, |p.2-q.2| ≤ 4*r)
    (hinitial : initial ⊆ {p | p.2 ≤ -2*r}) :
    C.cone S = S ∨
      C.causalBase initial S ⊆ Set.range (g.inwardBallSection hc hR
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
        (causalRoundFactor (macroRoundHorizontalFactor m) (13/2)*r)) := by
  have hC := macro_source_circuit_supportBound hc hR center graph color hm hr
    (macroRound_scale hr hscale) hmicro hmicroMax htotal C (by
      intro L hL j
      obtain ⟨k,i,heq,hsupport⟩ := hgate L hL j
      exact ⟨k,i,heq,fun p hp => ⟨(hsupport hp).1,mem_univ _⟩⟩)
  have hbottom : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ p.2 := by
    intro L hL j p hp
    obtain ⟨k,i,heq,hsupport⟩ := hgate L hL j
    linarith [(hsupport hp).2.1]
  exact g.macro_causalBase_unchanged_or_roundBranch hc hR hr hscale C hlen hC
    hbottom hS hdiam hinitial

/-- Actual activity bounds the lower cone height; the output cut and gate
strip bound its upper height. Horizontal propagation then gives the full
physical cone ball and the source box needed by its inverse branch. -/
theorem LocalBoundaryGraph.macro_cone_round_bounds
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r))
    (hbottom : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ p.2)
    (htop : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, p.2 ≤ (7/2:ℝ)*r)
    {S : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, |p.2-q.2| ≤ 4*r)
    (hSupper : ∀ p ∈ S, p.2 ≤ 3*r)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty) :
    ∀ p ∈ C.cone S,
      f.boundaryEDist y p.1 < ENNReal.ofReal (R/32) ∧
      p.2 ∈ Icc (-R/32) (R/32) ∧
      f.sourceOffsetMap normal p ∈ ball
        (causalRoundCenter (f.boundaryMap y) (normal.map y) (macroRoundHorizontalFactor m) (13/2) r)
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+6)*r) := by
  have hhorizontal := macro_cone_boundaryEDist_lt_round hR hr hscale C hlen hC hS
  have hlower := C.cone_height_lower_of_support_hit S (by positivity : 0 ≤ 4*r)
    hbottom hdiam hactive
  have hupper : C.cone S ⊆ {p | p.2 ≤ (7/2:ℝ)*r} := by
    apply C.cone_subset_of_support_subset
    · intro p hp
      change p.2 ≤ (7/2:ℝ)*r
      linarith [hSupper p hp]
    · exact htop
  intro p hp
  have htlo : -(13/2:ℝ)*r ≤ p.2 := by linarith [hlower p hp]
  have hthi : p.2 ≤ (7/2:ℝ)*r := hupper hp
  have hvbox := causalRound_scale_vertical_box hr hscale
  refine ⟨(hhorizontal p hp).trans_le
    (ENNReal.ofReal_le_ofReal (causalRound_scale_horizontal_box hr hscale)),
    ⟨by linarith,by linarith⟩,?_⟩
  exact g.sourceOffsetMap_mem_causalConeBall hc (macroRoundHorizontalFactor_pos m)
    (by norm_num) hr hscale (hhorizontal p hp) htlo hthi

theorem LocalBoundaryGraph.macro_cone_subset_causalRoundBranch
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {m : ℕ} {r : ℝ} (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := f.boundaryMetric R hR
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r))
    (hbottom : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ p.2)
    (htop : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, p.2 ≤ (7/2:ℝ)*r)
    {S : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, |p.2-q.2| ≤ 4*r)
    (hSupper : ∀ p ∈ S, p.2 ≤ 3*r)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty) :
    C.cone S ⊆ Set.range (g.inwardBallSection hc hR
      ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
      ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+6)*r)) := by
  intro p hp
  obtain ⟨hh,ht,hball⟩ := g.macro_cone_round_bounds hc hR hr hscale C hlen hC
    hbottom htop hS hdiam hSupper hactive p hp
  exact g.mem_range_inwardBallSection_of_boundaryEDist_lt hc hR hh ht hball

/-- Actual scheduled gates give simultaneous small-base and whole-cone round
enclosures, with the inactive query kept as an explicit alternative. -/
theorem LocalBoundaryGraph.macro_source_circuit_round_enclosures
    {y : N} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {I : Type*} [Fintype I] {m : ℕ}
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r micro : ℝ}
    (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (hmicro : 0 ≤ micro) (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r))
    (htotal : ∀ x, macroNetScale r ≤ weightTotal
      (coordinateTentFamily center graph (2*macroNetScale r)) x)
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hgate : ∀ L ∈ C, ∀ j : Fin L.count, ∃ k : Fin (macroPasses m), ∃ i,
      L.gate j = shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r)
        (scheduleGrowth m (macroNetScale r)) micro (macroStart m r k.val) i ∧
      (L.gate j).support ⊆
        {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*macroNetScale r)} ×ˢ
          Icc (-2*r-r/2) (3*r+r/2))
    {S initial : Set (N × ℝ)}
    (hS : ∀ p ∈ S, f.boundaryEDist y p.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, |p.2-q.2| ≤ 4*r)
    (hSupper : ∀ p ∈ S, p.2 ≤ 3*r)
    (hinitial : initial ⊆ {p | p.2 ≤ -2*r}) :
    C.cone S = S ∨
      (C.causalBase initial S ⊆ Set.range (g.inwardBallSection hc hR
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
        (causalRoundFactor (macroRoundHorizontalFactor m) (13/2)*r))) ∧
      C.cone S ⊆ Set.range (g.inwardBallSection hc hR
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+1)*r)
        ((causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+6)*r)) := by
  have hC := macro_source_circuit_supportBound hc hR center graph color hm hr
    (macroRound_scale hr hscale) hmicro hmicroMax htotal C (by
      intro L hL j
      obtain ⟨k,i,heq,hsupport⟩ := hgate L hL j
      exact ⟨k,i,heq,fun p hp => ⟨(hsupport hp).1,mem_univ _⟩⟩)
  have hbottom : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ p.2 := by
    intro L hL j p hp
    obtain ⟨k,i,heq,hsupport⟩ := hgate L hL j
    linarith [(hsupport hp).2.1]
  have htop : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, p.2 ≤ (7/2:ℝ)*r := by
    intro L hL j p hp
    obtain ⟨k,i,heq,hsupport⟩ := hgate L hL j
    linarith [(hsupport hp).2.2]
  rcases C.inactive_or_support_hit S with h | hactive
  · exact Or.inl h
  · exact Or.inr ⟨g.macro_causalBase_subset_roundBranch hc hR hr hscale C hlen hC
      hbottom hS hdiam hactive hinitial,
      g.macro_cone_subset_causalRoundBranch hc hR hr hscale C hlen hC
        hbottom htop hS hdiam hSupper hactive⟩

end ImmersedRegion
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.macro_cone_boundaryEDist_lt_round,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_causalBase_subset_roundBranch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_causalBase_unchanged_or_roundBranch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_source_circuit_causalBase_unchanged_or_roundBranch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_cone_round_bounds,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_cone_subset_causalRoundBranch,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.macro_source_circuit_round_enclosures] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
