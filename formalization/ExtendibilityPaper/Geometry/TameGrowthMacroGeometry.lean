import ExtendibilityPaper.Geometry.TameGrowthMacroAdmissibility
import ExtendibilityPaper.Geometry.TameGrowthSourceCausalBounds

/-!
# Constructed buffered growth with standard admitted gates

Curvature, compactness, and explicit scale separation construct the entire
source circuit. No chart, partition, schedule, gate provenance, or admissible
ball is assumed. Every gate has a literal standard physical configuration
and an actual open embedded right-inverse branch over its reference ball.

This is the buffered growth statement used for the paper's later transport
arguments: signed heights `-2*r₁` to `3*r₁`, with the core below `-3*r₁`
untouched. Transfer to a working completion is a separate exact placement.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Literal standard configuration and its complete reference ball branch
for one gate on the original outward-oriented source collar. -/
def StandardBallRealization (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (micro r₁ : ℝ) (gate : Gate (N × ℝ)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r₁,
    gate.image (f.sourceOffsetMap normal) = cfg.toGate ∧
    Set.InjOn (f.sourceOffsetMap normal) gate.support ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r₁ ∧
    ∃ branch : ball c r₁ → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      gate.support ⊆ Set.range branch ∧
      ∀ z, |(branch z).2| < 6*r₁

/-- The complete source-level buffered geometric growth theorem, including
the standard gates, their actual admissible reference balls, protected core,
and dimension-controlled depth and support diameters. -/
theorem CurvatureBound.exists_standard_macro_circuit [CompactSpace N]
    (hc : f.CurvatureBound normal R) {r₁ micro : ℝ}
    (hr : 0 < r₁) (hscale : 256*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁ / (294912 * (packingBound d 32 : ℝ)^2)) :
    let hR : 0 < R := by linarith
    ∃ C : Circuit (N × ℝ),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms {p | p.2 ≤ -2*r₁} {p | p.2 ≤ 3*r₁} ∧
      (∀ L ∈ C, ∀ j, f.StandardBallRealization normal micro r₁ (L.gate j)) ∧
      (∀ L ∈ C, ∀ j, (L.gate j).support ⊆
        Set.univ ×ˢ Icc (-2*r₁-r₁/2) (3*r₁+r₁/2)) ∧
      (∀ L ∈ C, ∀ j, Disjoint {p : N × ℝ | p.2 ≤ -3*r₁} (L.gate j).support) ∧
      (letI : MetricSpace N := f.boundaryMetric R hR
        ∀ L ∈ C, L.SupportBound (16*macroNetScale r₁)) := by
  dsimp only
  have hR : 0 < R := by linarith
  have hscale' : 128*r₁ ≤ R := by linarith
  have hm := one_le_packingBound_thirtyTwo d
  have hmicroMax' : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r₁) := by
    rwa [scheduleMicro_macroNetScale_eq]
  obtain ⟨centers,graph,color,htotal,hoverlap,hsep,C,hlen,hrun,hgate⟩ :=
    hc.exists_macro_source_circuit hr hscale' hmicro hmicroMax
  refine ⟨C,hlen,hrun,?_,?_,?_,?_⟩
  · intro L hL j
    obtain ⟨k,i,hi,_,_,_⟩ := hgate L hL j
    rw [hi]
    exact macro_shiftedGate_canonical_admissibility hc hR (fun i : centers => (i : N))
      graph color hm hr hscale hmicro hmicroMax' (abs_macroStart_le hm hr k.isLt.le)
      htotal hoverlap hsep i
  · intro L hL j p hp
    obtain ⟨_,_,_,_,hsupport,_⟩ := hgate L hL j
    exact ⟨Set.mem_univ _,(hsupport hp).2⟩
  · intro L hL j
    obtain ⟨_,_,_,_,_,hcore⟩ := hgate L hL j
    exact hcore
  · apply macro_source_circuit_supportBound hc hR (fun i : centers => (i : N))
      graph color hm hr hscale' hmicro.le hmicroMax' htotal C
    intro L hL j
    obtain ⟨k,i,hi,_,hsupport,_⟩ := hgate L hL j
    exact ⟨k,i,hi,fun p hp => ⟨(hsupport hp).1,Set.mem_univ _⟩⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_standard_macro_circuit do
    unless allowed.contains ax do
      throwError "Buffered standard growth depends on forbidden axiom {ax}"
