import ExtendibilityPaper.Geometry.TameGrowthReconstructionCircuit
import ExtendibilityPaper.Geometry.TameGrowthTightAdmission

/-!
# Compact reconstruction with strictly admitted physical balls

The compact boundary supplies the finite net, charts, partition, and coloring.
The downward shifted schedule then reconstructs the visible boundary from the
inward cut at five gate radii. Every complete standard reference ball has an
actual branch whose outward height is strictly between minus eight and two
gate radii.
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

/-- A literal canonical gate with its complete ball admitted strictly below
outward height two and strictly above inward depth eight. -/
def ReconstructionBallRealization (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (micro r₁ : ℝ) (gate : Gate (N × ℝ)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r₁,
    gate.image (f.sourceOffsetMap normal) = cfg.toGate ∧
    Set.InjOn (f.sourceOffsetMap normal) gate.support ∧
    ∃ c ∈ cfg.support, cfg.support ⊆ ball c r₁ ∧
    ∃ branch : ball c r₁ → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      gate.support ⊆ Set.range branch ∧
      ∀ z, (branch z).2 ∈ Ioo (-8*r₁) (2*r₁)

/-- Curvature and compactness construct all data of the inward-to-visible
reconstruction circuit, including whole physical-ball admission. -/
theorem CurvatureBound.exists_standard_reconstruction_circuit [CompactSpace N]
    (hc : f.CurvatureBound normal R) {r₁ micro : ℝ}
    (hr : 0 < r₁) (hscale : 512*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁ / (294912 * (packingBound d 32 : ℝ)^2)) :
    ∃ C : Circuit (N × ℝ),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms {p | p.2 ≤ -5*r₁} {p | p.2 ≤ 0} ∧
      (∀ L ∈ C, ∀ j, f.ReconstructionBallRealization normal micro r₁ (L.gate j)) ∧
      (∀ L ∈ C, ∀ j, (L.gate j).support ⊆
        Set.univ ×ˢ Icc (-5*r₁-r₁/2) (r₁/2)) ∧
      ∀ L ∈ C, ∀ j, Disjoint {p : N × ℝ | p.2 ≤ -6*r₁} (L.gate j).support := by
  classical
  have hR : 0 < R := by linarith
  have hm := one_le_packingBound_thirtyTwo d
  have hmicroMax' : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r₁) := by
    rwa [scheduleMicro_macroNetScale_eq]
  obtain ⟨ha,hnetScale,_,_⟩ := macroNetScale_budgets hr (show 128*r₁ ≤ R by linarith)
  let : MetricSpace N := f.boundaryMetric R hR
  obtain ⟨centers,graph,color,_,_,hsep,_,_,htotal,hoverlap,_,_,_,_,_,_⟩ :=
    hc.exists_source_coordinate_partition hR ha hnetScale
  obtain ⟨C,hlen,hrun,hgate⟩ := exists_reconstruction_source_coordinate_circuit hc hR
    (fun i : centers => (i : N)) graph color hm hr hscale hmicro hmicroMax' htotal hoverlap hsep
  refine ⟨C,hlen,hrun,?_,?_,?_⟩
  · intro L hL j
    obtain ⟨k,i,hi,_,_,_⟩ := hgate L hL j
    have hstart := macroStart_bounds hm hr k.isLt.le
    have habs : |macroStart (packingBound d 32) r₁ k.val - 3*r₁| ≤ 6*r₁ :=
      abs_le.mpr ⟨by linarith [hstart.1],by linarith [hstart.2]⟩
    rw [hi]
    exact macro_shiftedGate_tight_canonical_admissibility hc hR (fun i : centers => (i : N))
      graph color hm hr hscale hmicro hmicroMax' habs (by linarith [hstart.2])
      htotal hoverlap hsep i
  · intro L hL j p hp
    obtain ⟨_,_,_,_,hsupport,_⟩ := hgate L hL j
    exact ⟨Set.mem_univ _,(hsupport hp).2⟩
  · intro L hL j
    obtain ⟨_,_,_,_,_,hcore⟩ := hgate L hL j
    exact hcore

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_standard_reconstruction_circuit do
    unless allowed.contains ax do
      throwError "Standard reconstruction depends on forbidden axiom {ax}"
