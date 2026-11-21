import ExtendibilityPaper.Geometry.TameGrowthMacroGeometry

/-!
# Reconstruction from an inward cut to the visible boundary

The actual macro schedule is shifted down by three gate radii. Its gates
are rebuilt at their shifted physical heights, rather than translating a
previous circuit in ambient space. The resulting circuit runs from the
inward cut `-5*r₁` to the original boundary `0` and avoids the deeper core.
-/

noncomputable section
open Set Finset
open scoped Manifold ContDiff ENNReal NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion
open TameGrowth

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
variable {I : Type*} [Fintype I] {m : ℕ}

theorem exists_reconstruction_source_coordinate_circuit
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph normal (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {r₁ micro : ℝ}
    (hr : 0 < r₁) (hscale : 512*r₁ ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro m (macroNetScale r₁))
    (htotal : ∀ x, macroNetScale r₁ ≤ weightTotal
      (coordinateTentFamily center graph (2*macroNetScale r₁)) x)
    (hoverlap : ∀ x, (activeWeights
      (coordinateTentFamily center graph (2*macroNetScale r₁)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*macroNetScale r₁ ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j)) :
    ∃ C : Circuit (N × ℝ), C.length = 61440*m^2 ∧
      C.Transforms {p | p.2 ≤ -5*r₁} {p | p.2 ≤ 0} ∧
      ∀ L ∈ C, ∀ j : Fin L.count, ∃ k : Fin (macroPasses m), ∃ i,
        L.gate j = shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r₁)
          (scheduleGrowth m (macroNetScale r₁)) micro (macroStart m r₁ k.val - 3*r₁) i ∧
        Set.InjOn (f.sourceOffsetMap normal) (L.gate j).support ∧
        (L.gate j).support ⊆
          {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*macroNetScale r₁)} ×ˢ
            Set.Icc (-5*r₁-r₁/2) (r₁/2) ∧
        Disjoint {p : N × ℝ | p.2 ≤ -6*r₁} (L.gate j).support := by
  let a := macroNetScale r₁
  let growth := scheduleGrowth m a
  have hscale' : 128*r₁ ≤ R := by linarith
  obtain ⟨ha,hnetScale,haR,_⟩ := macroNetScale_budgets hr hscale'
  obtain ⟨hgrowth,hmicroa,_,_,hslope,hsmallBudget,hsize,_⟩ :=
    macro_schedule_budgets hm hr hscale' hmicro.le hmicroMax
  have hsmall : 2*a < R/8 := by dsimp [a]; linarith
  have hsmallBudget' : growth+4*m*micro+4*micro ≤ r₁/12/512 := hsmallBudget
  let Y := fun k ↦ {p : N × ℝ | p.2 ≤ macroStart m r₁ k - 3*r₁}
  let P := fun G : Gate (N × ℝ) ↦ ∃ k : Fin (macroPasses m), ∃ i,
    G = shiftedCoordinateSourceGate hc hR center graph color a growth micro
      (macroStart m r₁ k.val - 3*r₁) i ∧
    Set.InjOn (f.sourceOffsetMap normal) G.support ∧
    G.support ⊆ {x | f.boundaryEDist (center i) x < ENNReal.ofReal (8*a)} ×ˢ
      Set.Icc (-5*r₁-r₁/2) (r₁/2) ∧
    Disjoint {p : N × ℝ | p.2 ≤ -6*r₁} G.support
  have hpass (k : Fin (macroPasses m)) : ∃ C : Circuit (N × ℝ),
      C.length = m ∧ C.Transforms (Y k.val) (Y (k.val+1)) ∧
      ∀ L ∈ C, ∀ j : Fin L.count, P (L.gate j) := by
    have hstart := macroStart_bounds hm hr k.isLt.le
    have habs : |macroStart m r₁ k.val - 3*r₁| ≤ 5*r₁ :=
      abs_le.mpr ⟨by linarith [hstart.1],by linarith [hstart.2]⟩
    have hdepth : |macroStart m r₁ k.val-3*r₁|+growth+4*m*micro+4*micro ≤ R/32 := by
      linarith
    obtain ⟨C,hlen,hrun,hgate⟩ := exists_shifted_source_coordinate_circuit hc hR center graph color
      ha hgrowth.le hmicro hsmall hmicroa hsize hslope hdepth haR htotal hoverlap hsep
    refine ⟨C,hlen,?_,?_⟩
    · convert hrun using 1
      ext p
      simp only [Y, mem_setOf_eq, macroStart_succ]
      congr 1 <;> ring
    · intro L hL j
      obtain ⟨i,hi,hinj,hsupport⟩ := hgate L hL j
      have hstrip : (L.gate j).support ⊆ Set.univ ×ˢ Set.Icc (-5*r₁-r₁/2) (r₁/2) := by
        intro p hp
        have hheight := shiftedCoordinateSourceGate_support_height hc hR center graph color
          ha hgrowth.le hmicro.le hsmall htotal i (hi ▸ hp)
        have hheight' := abs_le.mp hheight
        exact ⟨Set.mem_univ _,by linarith [hstart.1,hheight'.1],
          by linarith [hstart.2,hheight'.2]⟩
      refine ⟨k,i,hi,hinj,?_,?_⟩
      · exact fun p hp => ⟨(hsupport hp).1,(hstrip hp).2⟩
      · apply Set.disjoint_left.mpr
        intro p hp hpg
        have hlow := (hstrip hpg).2.1
        change p.2 ≤ -6*r₁ at hp
        linarith
  obtain ⟨C,hlen,hrun,hproperty⟩ := Circuit.exists_passes_with_property Y (macroPasses m) m P hpass
  refine ⟨C,?_,?_,hproperty⟩
  · simpa only [macro_total_depth] using hlen
  · convert hrun using 1 <;> ext p
    · simp only [Y, mem_setOf_eq, macroStart_zero]
      congr 1 <;> ring
    · simp only [Y, mem_setOf_eq, macroStart_last hm, sub_self]

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.Geometry.ImmersedRegion.exists_reconstruction_source_coordinate_circuit do
    unless allowed.contains ax do
      throwError "Reconstruction schedule depends on forbidden axiom {ax}"
