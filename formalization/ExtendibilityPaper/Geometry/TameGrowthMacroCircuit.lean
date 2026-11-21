import ExtendibilityPaper.Geometry.TameGrowthSourceCircuit
import ExtendibilityPaper.Geometry.TameGrowthMacroBudgets
import ExtendibilityPaper.Geometry.TameGrowthPasses
import ExtendibilityPaper.Geometry.TameGrowthSourceGateStrip

/-!
# A complete buffered growth circuit on the original source collar

One finite family of source graph disks is chosen and reused in every pass.
Their signed physical graph gates advance the source subgraph from height
`-2*r₁` to `3*r₁`, with an explicit dimension-only depth. Each circuit gate
retains its original pass and disk, physical injectivity, and support bounds.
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
variable {I : Type*} [Fintype I] {m : ℕ}

omit [T3Space N] in
/-- The vertical support of each actual shifted gate remains close to its
signed starting height. -/
theorem shiftedCoordinateSourceGate_support_height
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) {a growth micro start : ℝ}
    (ha : 0 < a) (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (hsmall : 2*a < R/8)
    (htotal : ∀ x, a ≤ weightTotal (coordinateTentFamily center graph (2*a)) x)
    (i : I) {p : N × ℝ}
    (hp : p ∈ (shiftedCoordinateSourceGate hc hR center graph color a growth micro start i).support) :
    |p.2 - start| ≤ growth + 4*m*micro + 4*micro := by
  let q := coordinateTentFamily center graph (2*a)
  have hq : ∀ i x, 0 ≤ q i x := coordinateFamily_nonneg center graph hsmall
  have hheights (v : normalHyperplane (normal.map (center i))) :=
    normalized_surfaces_abs_le q hq color (color i).isLt.le hgrowth hmicro
      ((graph i).map v) (ha.trans_le (htotal _))
  have h := (graph i).sourceGraphGate_support_height hc hR hmicro
    (depth := growth + 4*m*micro + 2*micro) (start := start)
    (fun v _ ↦ by simpa only [Function.comp_apply, add_sub_cancel_left] using (hheights v).1)
    (fun v _ ↦ by simpa only [Function.comp_apply, add_sub_cancel_left] using (hheights v).2) hp
  linarith

/-- Assemble all passes over one fixed graph family. Besides exact depth and
the buffered transformation, every gate records its pass, disk, faithful
physical realization, bounded support, and avoidance of the inner core. -/
theorem exists_macro_source_coordinate_circuit
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro : ℝ}
    (hr : 0 < r₁) (hscale : 128*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁))
    (htotal : ∀ x, macroNetScale r₁ ≤ weightTotal
      (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (hoverlap : ∀ x, (activeWeights
      (coordinateTentFamily center graph (2*macroNetScale r₁)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*macroNetScale r₁ ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j)) :
    ∃ C : Circuit (N × ℝ), C.length = 61440*m^2 ∧
      C.Transforms {p | p.2 ≤ -2*r₁} {p | p.2 ≤ 3*r₁} ∧
      ∀ L ∈ C, ∀ j : Fin L.count, ∃ k : Fin (macroPasses m), ∃ i,
        L.gate j = shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
          (scheduleGrowth m (macroNetScale r₁)) micro (macroStart m r₁ k.val) i ∧
        Set.InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
        (L.gate j).support ⊆
          {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*macroNetScale r₁)} ×ˢ
            Set.Icc (-2*r₁-r₁/2) (3*r₁+r₁/2) ∧
        Disjoint {p : N × ℝ | p.2 ≤ -3*r₁} (L.gate j).support := by
  let a := macroNetScale r₁
  let growth := scheduleGrowth m a
  obtain ⟨ha, hnetScale, haR, _⟩ := macroNetScale_budgets hr hscale
  obtain ⟨hgrowth, hmicroa, _, _, hslope, _, hsize, hdepth⟩ :=
    macro_schedule_budgets hm hr hscale hmicro.le hmicroMax
  have hsmall : 2*a < R/8 := by dsimp [a]; linarith
  let Y := fun k ↦ {p : N × ℝ | p.2 ≤ macroStart m r₁ k}
  let P := fun G : Gate (N × ℝ) ↦ ∃ k : Fin (macroPasses m), ∃ i,
    G = shiftedCoordinateSourceGate hc hR center graph color a growth micro (macroStart m r₁ k.val) i ∧
    Set.InjOn (f.sourceOffsetMap normal) G.support ∧
    G.support ⊆ {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ
      Set.Icc (-2*r₁-r₁/2) (3*r₁+r₁/2) ∧
    Disjoint {p : N × ℝ | p.2 ≤ -3*r₁} G.support
  have hpass (k : Fin (macroPasses m)) : ∃ C : Circuit (N × ℝ),
      C.length = m ∧ C.Transforms (Y k.val) (Y (k.val+1)) ∧
      ∀ L ∈ C, ∀ j : Fin L.count, P (L.gate j) := by
    obtain ⟨C, hlen, hrun, hgate⟩ := exists_shifted_source_coordinate_circuit hc hR center graph color
      ha hgrowth.le hmicro hsmall hmicroa hsize hslope (hdepth k.val k.isLt.le).2 haR
      htotal hoverlap hsep
    refine ⟨C, hlen, ?_, ?_⟩
    · simpa only [Y, macroStart_succ] using hrun
    · intro L hL j
      obtain ⟨i, hi, hinj, hsupport⟩ := hgate L hL j
      have hstrip : (L.gate j).support ⊆ Set.univ ×ˢ Set.Icc (-2*r₁-r₁/2) (3*r₁+r₁/2) := by
        intro p hp
        have hheight := shiftedCoordinateSourceGate_support_height hc hR center graph color
          ha hgrowth.le hmicro.le hsmall htotal i (hi ▸ hp)
        have h := macro_shifted_height_mem_strip hm hr hscale hmicro.le hmicroMax k.isLt.le hheight
        exact ⟨Set.mem_univ _, by simpa only [add_sub_cancel] using h⟩
      refine ⟨k, i, hi, hinj, ?_, ?_⟩
      · intro p hp
        exact ⟨(hsupport hp).1, (hstrip hp).2⟩
      · apply Set.disjoint_left.mpr
        intro p hp hq
        have hlo := ((hstrip hq).2).1
        change p.2 ≤ -3*r₁ at hp
        linarith
  obtain ⟨C, hlen, hrun, hproperty⟩ :=
    Circuit.exists_passes_with_property Y (macroPasses m) m P hpass
  refine ⟨C, ?_, ?_, hproperty⟩
  · simpa only [macro_total_depth] using hlen
  · simpa only [Y, macroStart_zero, macroStart_last hm] using hrun

/-- Curvature and compactness give the full buffered source circuit, with
one actual partition reused in all passes. The explicit threshold for the
microscopic radius and the depth depend only on dimension and `r₁`. -/
theorem CurvatureBound.exists_macro_source_circuit
    [CompactSpace N]
    (hc : f.CurvatureBound normal R) {r₁ micro : ℝ}
    (hr : 0 < r₁) (hscale : 128*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r₁ / (294912 * (packingBound d 32 : ℝ)^2)) :
    let m := packingBound d 32
    let a := macroNetScale r₁
    let hR : 0 < R := by linarith
    ∃ centers : Finset N,
    ∃ graph : (i : centers) → f.LocalBoundaryGraph normal (i : N) (R/8),
    ∃ color : centers → Fin m,
      (∀ x, a ≤ weightTotal (coordinateTentFamily (fun i : centers ↦ (i : N)) graph (2*a)) x) ∧
      (∀ x, (activeWeights (coordinateTentFamily (fun i : centers ↦ (i : N)) graph (2*a)) x).card ≤ m) ∧
      (∀ i j : centers, i ≠ j → color i = color j →
        16*a ≤ @dist N (f.boundaryMetric R hR).toDist (i : N) (j : N)) ∧
      ∃ C : Circuit (N × ℝ), C.length = 61440*m^2 ∧
        C.Transforms {p | p.2 ≤ -2*r₁} {p | p.2 ≤ 3*r₁} ∧
        ∀ L ∈ C, ∀ j : Fin L.count, ∃ k : Fin (macroPasses m), ∃ i : centers,
          L.gate j = shiftedCoordinateSourceGate hc hR (fun i : centers ↦ (i : N)) graph color a
            (scheduleGrowth m a) micro (macroStart m r₁ k.val) i ∧
          Set.InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
          (L.gate j).support ⊆
            {x | f.boundaryEDist (i : N) x < ENNReal.ofReal (8*a)} ×ˢ
              Set.Icc (-2*r₁-r₁/2) (3*r₁+r₁/2) ∧
          Disjoint {p : N × ℝ | p.2 ≤ -3*r₁} (L.gate j).support := by
  dsimp only
  have hR : 0 < R := by linarith
  have hm := one_le_packingBound_thirtyTwo d
  obtain ⟨ha, hnetScale, _, _⟩ := macroNetScale_budgets hr hscale
  have hmicroMax' : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale r₁) := by
    rwa [scheduleMicro_macroNetScale_eq]
  let : MetricSpace N := f.boundaryMetric R hR
  obtain ⟨centers, graph, color, _, _, hsep, _, _, htotal, hoverlap, _, _, _, _, _, _⟩ :=
    hc.exists_source_coordinate_partition hR ha hnetScale
  refine ⟨centers, graph, color, htotal, hoverlap, hsep, ?_⟩
  exact exists_macro_source_coordinate_circuit hc hR (fun i : centers ↦ (i : N)) graph color hm
    hr hscale hmicro hmicroMax' htotal hoverlap hsep

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.shiftedCoordinateSourceGate_support_height,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_macro_source_coordinate_circuit,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_macro_source_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
