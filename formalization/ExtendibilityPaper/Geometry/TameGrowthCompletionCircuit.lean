import ExtendibilityPaper.Geometry.TameGrowthMacroCircuit
import ExtendibilityPaper.Geometry.WorkingCollarCircuit
import ExtendibilityPaper.Geometry.TameParameterCollar

/-!
# Buffered growth on the actual completed source

The macro source circuit is placed in the attached working collar without
clipping any gate. Its input is the inward cut at `-2*r₁`; it is not the whole
visible source. Its output is the closed outward cut at `3*r₁`. The original
parallel depth, graph-disk provenance, and physical support injectivity are
retained.
-/

noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace ExtendibilityPaper.Geometry

open TameGrowth WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

namespace ImmersedRegion

variable [T3Space N]

/-- Source-level provenance retains the actual pass and graph disk for every
gate, together with the proved strip and core bounds. -/
def MacroSourceProvenance (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (r₁ micro : ℝ) (C : Circuit (N × ℝ)) : Prop :=
  ∃ centers : Finset N,
  ∃ graph : (i : centers) → f.LocalBoundaryGraph normal (i : N) (R/8),
  ∃ color : centers → Fin (packingBound d 32),
    ∀ L ∈ C, ∀ j : Fin L.count,
      ∃ k : Fin (macroPasses (packingBound d 32)), ∃ i : centers,
        L.gate j = shiftedCoordinateSourceGate hc hR (fun i : centers ↦ (i : N))
          graph color (macroNetScale r₁) (scheduleGrowth (packingBound d 32) (macroNetScale r₁))
          micro (macroStart (packingBound d 32) r₁ k.val) i ∧
        InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
        (L.gate j).support ⊆
          {x | f.boundaryEDist (i : N) x < ENNReal.ofReal (8*macroNetScale r₁)} ×ˢ
            Icc (-2*r₁-r₁/2) (3*r₁+r₁/2) ∧
        Disjoint {p : N × ℝ | p.2 ≤ -3*r₁} (L.gate j).support

theorem MacroSourceProvenance.physical_injOn
    {hc : f.CurvatureBound normal R} {hR : 0 < R} {r₁ micro : ℝ}
    {C : Circuit (N × ℝ)} (h : MacroSourceProvenance hc hR r₁ micro C) :
    ∀ L ∈ C, ∀ j, InjOn (f.sourceOffsetMap normal) (L.gate j).support := by
  obtain ⟨centers, graph, color, hg⟩ := h
  intro L hL j
  obtain ⟨k, i, he, hi, hs, hk⟩ := hg L hL j
  exact hi

theorem MacroSourceProvenance.support_subset_band
    {hc : f.CurvatureBound normal R} {hR : 0 < R} {r₁ micro a b : ℝ}
    {C : Circuit (N × ℝ)} (h : MacroSourceProvenance hc hR r₁ micro C)
    (ha : 3*r₁+r₁/2 ≤ a) (hb : 2*r₁+r₁/2 ≤ b) :
    ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ sourceBand a b := by
  obtain ⟨centers, graph, color, hg⟩ := h
  intro L hL j p hp
  obtain ⟨k, i, he, hi, hs, hk⟩ := hg L hL j
  have ht := (hs hp).2
  change -b ≤ p.2 ∧ p.2 ≤ a
  constructor <;> linarith [ht.1, ht.2]

theorem MacroSourceProvenance.disjoint_core
    {hc : f.CurvatureBound normal R} {hR : 0 < R} {r₁ micro : ℝ}
    {C : Circuit (N × ℝ)} (h : MacroSourceProvenance hc hR r₁ micro C) :
    ∀ L ∈ C, ∀ j, Disjoint {p : N × ℝ | p.2 ≤ -3*r₁} (L.gate j).support := by
  obtain ⟨centers, graph, color, hg⟩ := h
  intro L hL j
  obtain ⟨k, i, he, hi, hs, hk⟩ := hg L hL j
  exact hk

/-- The complete buffered macro circuit on an actual attached source.
The working band contains the proved source support strip, so every gate
survives restriction in full. -/
theorem CurvatureBound.exists_macro_completion_circuit [CompactSpace N]
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    {r₁ micro a b : ℝ} (hr : 0 < r₁) (hscale : 128*r₁ ≤ R)
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁ / (294912 * (packingBound d 32 : ℝ)^2))
    (ha : 3*r₁+r₁/2 ≤ a) (hb : 2*r₁+r₁/2 ≤ b) (hbR : b < R) :
    let hR : 0 < R := by linarith
    let hb0 : 0 ≤ b := by linarith
    ∃ C₀ : Circuit (N × ℝ), ∃ C : Circuit (Completion f.boundary a),
      MacroSourceProvenance hc hR r₁ micro C₀ ∧
      C₀.length = 61440*(packingBound d 32)^2 ∧
      C₀.Transforms {p | p.2 ≤ -2*r₁} {p | p.2 ≤ 3*r₁} ∧
      C = transferCircuit u a b hb0 hbR C₀ ∧
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cutRegion u a b (-2*r₁)) (cutRegion u a b (3*r₁)) ∧
      (∀ L ∈ C, ∀ j, InjOn (extendedMap f normal a) (L.gate j).support) ∧
      (∀ L ∈ C₀, ∀ j, (L.gate j).support ⊆ sourceBand a b) ∧
      (∀ L ∈ C₀, ∀ j,
        ((L.gate j).pullback (bandProjection a b)).image (bandProjection a b) = L.gate j) := by
  dsimp only
  have hR : 0 < R := by linarith
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨centers, graph, color, htotal, hoverlap, hsep, C₀, hlen, hrun, hgate⟩ :=
    hc.exists_macro_source_circuit hr hscale hmicro hmicroMax
  have hp : MacroSourceProvenance hc hR r₁ micro C₀ := ⟨centers, graph, color, hgate⟩
  have hband := hp.support_subset_band ha hb
  refine ⟨C₀, transferCircuit u a b hb0 hbR C₀, hp, hlen, hrun, rfl, ?_,
    transferCircuit_transforms u a b hb0 hbR hrun,
    transferCircuit_physical_injOn u a b hb0 hbR C₀ hp.physical_injOn, hband, ?_⟩
  · rw [transferCircuit_length, hlen]
  · intro L hL j
    exact gate_restriction_unclipped a b (L.gate j) (hband L hL j)

end ImmersedRegion

namespace TameParameterSpace.Point

variable {boundary : SmoothBoundary d M N}

/-- A fixed-boundary point's cut is a literal subset of the common completion. -/
def macroCutRegion (p : Point boundary R) (r₁ s : ℝ) :
    Set (Completion boundary (4*r₁)) :=
  p.boundary_eq ▸ cutRegion p.collar (4*r₁) (4*r₁) s

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
@[simp] theorem macroCutRegion_zero (p : Point boundary R) {r₁ : ℝ} (hr : 0 ≤ r₁) :
    p.macroCutRegion r₁ 0 = visibleRegion boundary (4*r₁) := by
  rcases p with ⟨f, h, n, hR, hc, hu⟩
  cases h
  exact cutRegion_zero hu.some _ _ (by linarith)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem macroCutRegion_mono (p : Point boundary R) (r₁ : ℝ) :
    Monotone (p.macroCutRegion r₁) := by
  rcases p with ⟨f, h, n, hR, hc, hu⟩
  cases h
  exact cutRegion_mono hu.some _ _

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem macroCutRegion_subset_witnessRegion (p : Point boundary R) {r₁ s w : ℝ}
    (hr : 0 ≤ r₁) (hs : 0 ≤ s) (hsw : s < w) :
    p.macroCutRegion r₁ s ⊆ witnessRegion boundary (4*r₁) w := by
  rcases p with ⟨f, h, n, hR, hc, hu⟩
  cases h
  exact cutRegion_subset_witnessRegion hu.some _ _ (by linarith) hs hsw

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem macroCutRegion_buffered_inclusions (p : Point boundary R) {r₁ : ℝ} (hr : 0 < r₁) :
    p.macroCutRegion r₁ (-2*r₁) ⊆ visibleRegion boundary (4*r₁) ∧
    visibleRegion boundary (4*r₁) ⊆ p.macroCutRegion r₁ (3*r₁) ∧
    p.macroCutRegion r₁ (3*r₁) ⊆ witnessRegion boundary (4*r₁) (4*r₁) := by
  refine ⟨?_, ?_, p.macroCutRegion_subset_witnessRegion hr.le (by linarith) (by linarith)⟩
  · rw [← p.macroCutRegion_zero hr.le]
    exact p.macroCutRegion_mono r₁ (by linarith)
  · rw [← p.macroCutRegion_zero hr.le]
    exact p.macroCutRegion_mono r₁ (by linarith)

/-- The actual source-coordinate transfer in the common fixed-boundary type. -/
def macroCircuitTransfer (p : Point boundary R) (r₁ : ℝ)
    (hw : 0 ≤ 4*r₁) (hwR : 4*r₁ < R) (C₀ : Circuit (N × ℝ)) :
    Circuit (Completion boundary (4*r₁)) :=
  p.boundary_eq ▸ transferCircuit p.collar (4*r₁) (4*r₁) hw hwR C₀

/-- The canonical working widths `4*r₁` fit strictly inside the guaranteed
inward collar radius. The actual macro input remains the inward buffered cut. -/
theorem exists_macro_completion_circuit [T3Space N] [CompactSpace N]
    (p : Point boundary R) {r₁ micro : ℝ} (hr : 0 < r₁)
    (hscale : 128*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁ / (294912 * (packingBound d 32 : ℝ)^2)) :
    0 < 4*r₁ ∧ 4*r₁ < R ∧
    ∃ C₀ : Circuit (N × ℝ), ∃ C : Circuit (Completion boundary (4*r₁)),
      p.f.MacroSourceProvenance p.curvature p.positive r₁ micro C₀ ∧
      C₀.length = 61440*(packingBound d 32)^2 ∧
      C₀.Transforms {q | q.2 ≤ -2*r₁} {q | q.2 ≤ 3*r₁} ∧
      C = p.macroCircuitTransfer r₁ (by linarith) (by linarith) C₀ ∧
      C.length = C₀.length ∧
      C.Transforms (p.macroCutRegion r₁ (-2*r₁)) (p.macroCutRegion r₁ (3*r₁)) ∧
      (∀ L ∈ C, ∀ j, InjOn (p.completedMap (4*r₁)) (L.gate j).support) ∧
      (∀ L ∈ C₀, ∀ j,
        ((L.gate j).pullback (bandProjection (4*r₁) (4*r₁))).image
          (bandProjection (4*r₁) (4*r₁)) = L.gate j) := by
  have hw : 0 < 4*r₁ := by linarith
  have hwR : 4*r₁ < R := by linarith
  refine ⟨hw, hwR, ?_⟩
  rcases p with ⟨f, h, n, hR, hc, hu⟩
  cases h
  obtain ⟨C₀, C, hp, hlen₀, hrun₀, hC, hlen, hrun, hinj, hband, hfull⟩ :=
    hc.exists_macro_completion_circuit hu.some hr hscale hmicro hmicroMax
      (a := 4*r₁) (b := 4*r₁) (by linarith) (by linarith) hwR
  exact ⟨C₀, C, hp, hlen₀, hrun₀, hC, hlen.trans hlen₀.symm, hrun, hinj, hfull⟩

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.MacroSourceProvenance.support_subset_band,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_macro_completion_circuit,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.macroCutRegion_zero,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.macroCutRegion_subset_witnessRegion,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.macroCutRegion_buffered_inclusions,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_macro_completion_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
