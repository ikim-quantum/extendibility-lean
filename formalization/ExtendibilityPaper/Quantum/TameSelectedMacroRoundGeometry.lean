import ExtendibilityPaper.Quantum.TameSelectedRoundBranch
import ExtendibilityPaper.Geometry.TameGrowthCausalEnclosureMacro

/-!
# The actual macro cone in an admitted selected round comparison

The source circuit's depth, support strip, and intrinsic propagation bound
place its whole cone in a constructed ball branch. Its input slice lies in
the smaller round ball. The latter ball's strict outer witness remains in
the selected width-two witness region, with no exterior factors over fixed components.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.TameSelectedMacroRoundGeometry

open Geometry Geometry.TameGrowth Geometry.TameParameterSpace Geometry.WorkingCollar
open TameStateFamily TameRoundBranch ImmersedConstraints

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable [T3Space N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- Actual source bounds construct the round branch and its input-base
enclosure; no causal containment or quantum equation is assumed. -/
theorem exists_round_geometry (p : Point b R) {m : ℕ} {r : ℝ}
    (hr : 0 < r)
    (hscale : causalRoundCurvatureFactor (macroRoundHorizontalFactor m) (13/2)*r ≤ R)
    (hbuffer : p.HasDataBuffer U (8*r))
    (C : Circuit (N × ℝ)) (hlen : C.length = 61440*m^2)
    (hC : letI : MetricSpace N := p.f.boundaryMetric R p.positive
      ∀ L ∈ C, L.SupportBound (16*macroNetScale r))
    (hstrip : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆
      Set.univ ×ˢ Icc (-2*r-r/2) (3*r+r/2))
    (y : N) {fixed : Set N} (hfixed : IsClopen fixed) (hy : y ∉ fixed)
    (A : Set (N × ℝ))
    (hA : ∀ z ∈ A, p.f.boundaryEDist y z.1 ≤ ENNReal.ofReal (8*r))
    (hdiam : ∀ z ∈ A, ∀ z' ∈ A, |z.2-z'.2| ≤ 4*r)
    (htop : ∀ z ∈ A, z.2 ≤ 3*r)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ A).Nonempty) :
    let s := workingSource H p (8*r) (by positivity) (working_width_lt hr hscale)
    let center := causalRoundCenter (p.f.boundaryMap y) (p.normal.map y)
      (macroRoundHorizontalFactor m) (13/2) r
    let S := causalRoundFactor (macroRoundHorizontalFactor m) (13/2)*r
    let q := (causalRoundFactor (macroRoundHorizontalFactor m) (13/2)+6)*r
    ∃ branch : BallSection s center q,
      ball center R ⊆ U ∧ q ≤ R ∧ r ≤ S ∧
      closedBall center (S+3*r) ⊆ ball center q ∧
      branch.patch ∩ s.map ⁻¹' ball center (S+2*r) ⊆
        selectedWitnessRegion b (8*r) fixed (2*r) ∧
      (∀ x ∈ ball center (S+2*r), ball x R ⊆ U) ∧
      placedSourceSet p (8*r) (8*r) (C.cone A) ⊆ branch.patch ∧
      (∀ z ∈ C.cone A, z.2 ≤ -2*r →
        ‖p.f.sourceOffsetMap p.normal z-center‖ ≤ S) := by
  dsimp only
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨g⟩ := p.curvature.exists_uniform_boundaryGraph p.positive y
  obtain ⟨branch,hadmit,_,hsmall,hclosed,hq,hrS,hbufferRound,hcontains⟩ :=
    TameSelectedRoundBranch.exists_admitted_causalRound_branch (H := H) p y hfixed hy hr hscale hbuffer
  have hbottom : ∀ L ∈ C, ∀ j, ∀ z ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ z.2 := by
    intro L hL j z hz
    linarith [(hstrip L hL j hz).2.1]
  have hupper : ∀ L ∈ C, ∀ j, ∀ z ∈ (L.gate j).support, z.2 ≤ (7/2:ℝ)*r := by
    intro L hL j z hz
    linarith [(hstrip L hL j hz).2.2]
  have hcone := g.macro_cone_round_bounds p.curvature p.positive hr hscale C hlen hC
    hbottom hupper hA hdiam htop hactive
  refine ⟨branch,hadmit,hq,hrS,hclosed,hsmall,hbufferRound,?_,?_⟩
  · apply hcontains (8*r) (C.cone A)
    · exact fun z hz => (hcone z hz).1
    · exact fun z hz => ⟨mem_univ _,(hcone z hz).2.1⟩
    · rintro x ⟨z,hz,rfl⟩
      exact (hcone z hz).2.2
  · intro z hz hzupper
    have hhorizontal := Geometry.ImmersedRegion.macro_cone_boundaryEDist_lt_round
      p.positive hr hscale C hlen hC hA z hz
    have hlower := C.cone_height_lower_of_support_hit A (by positivity : 0 ≤ 4*r)
      hbottom hdiam hactive z hz
    have hball := g.sourceOffsetMap_mem_causalRoundBall p.curvature
      (macroRoundHorizontalFactor_pos m) hr hscale hhorizontal (by linarith) hzupper
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hball).le

end ExtendibilityPaper.TameSelectedMacroRoundGeometry

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.TameSelectedMacroRoundGeometry.exists_round_geometry do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "selected macro round geometry depends on forbidden axiom {ax}"
