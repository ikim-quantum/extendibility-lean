import ExtendibilityPaper.SectionEight.ShellGate

/-! Standard gates of a positive-height growth pass, each equipped with
its actual reference ball in the required three-shell witness. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.TameGrowth Geometry.MicroRecipe Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {f : ImmersedRegion d M N} {n : f.UnitNormal} {R r : ℝ}

def ShellRealization (f : ImmersedRegion d M N) (n : f.UnitNormal)
    (micro r : ℝ) (gate : Gate (N × ℝ)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r,
    gate.image (f.sourceOffsetMap n) = cfg.toGate ∧ gate.support.Nonempty ∧ InjOn (f.sourceOffsetMap n) gate.support ∧
    ∃ (center : Ambient d) (B : ball center r → N × ℝ), IsOpenEmbedding B ∧
      (∀ z, f.sourceOffsetMap n (B z) = z.val) ∧ gate.support ⊆ range B ∧
      (∀ z, (B z).2 ∈ Ioo (-r) (2*r)) ∧
      ∀ z ∈ gate.support, z.2 ∈ Ioo (-(r/2)) (3*r/2)

variable [CompactSpace N] [T2Space N] {I : Type*} [Fintype I] {m : ℕ}

theorem shifted_gate_three_shells (hc : f.CurvatureBound n R) (hR : 0 < R)
    (center : I → N) (graph : ∀ i, f.LocalBoundaryGraph n (center i) (R/8))
    (color : I → Fin m) (hm : 1 ≤ m) {micro start : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (hμ : 0 < micro)
    (hmax : micro ≤ scheduleMicro m (macroNetScale r)) (ht : start ∈ Icc 0 r)
    (htotal : ∀ x, macroNetScale r ≤ weightTotal (coordinateTentFamily center graph (2*macroNetScale r)) x)
    (hoverlap : ∀ x, (activeWeights (coordinateTentFamily center graph (2*macroNetScale r)) x).card ≤ m)
    (hsep : ∀ i j, i ≠ j → color i = color j →
      16*macroNetScale r ≤ @dist N (f.boundaryMetric R hR).toDist (center i) (center j)) (i : I) :
    ShellRealization f n micro r (shiftedCoordinateSourceGate hc hR center graph color (macroNetScale r)
      (scheduleGrowth m (macroNetScale r)) micro start i) := by
  let a := macroNetScale r
  let growth := scheduleGrowth m a
  let q := coordinateTentFamily center graph (2*a)
  let G := shiftedCoordinateSourceGate hc hR center graph color a growth micro start i
  have hstart : |start| ≤ 3*r := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  obtain ⟨cfg,hcfg,hphy,hinj,cfgCenter,cfgMem,_⟩ := macro_shiftedGate_canonical_admissibility hc hR center graph color
    hm hr hscale hμ hmax hstart htotal hoverlap hsep i
  obtain ⟨hg,_,_,_,_,hsmall,_,_⟩ := macro_schedule_budgets hm hr (by linarith : 128*r ≤ R) hμ.le hmax
  have hsmall' : growth+4*m*micro+4*micro ≤ (r/12)/512 := hsmall
  have ha := macroNetScale_pos hr
  have hg' : 0 < growth := hg
  have hprod : 0 ≤ 4*(m:ℝ)*micro := by positivity
  have hμ' : micro ≤ r/100 := by linarith
  have hradius : 2*a = r/6 := by dsimp [a,macroNetScale]; ring
  have hdisk : 2*a < R/8 := by rw [hradius]; linarith
  have hq : ∀ j x, 0 ≤ q j x := coordinateFamily_nonneg center graph hdisk
  have hheights (x) := normalized_surfaces_abs_le q hq color (color i).isLt.le hg'.le hμ.le x (ha.trans_le (htotal x))
  let c := f.sourceOffsetMap n (center i,start)
  let B := (graph i).queryBallSection hc hR start (r/2)
  have heq : ball c r = ball c (2*(r/2)) := by rw [show 2*(r/2)=r by ring]
  let e := Homeomorph.setCongr heq
  have hb : 0 < r/2 := by linarith
  have hscale' : 256*(r/2) ≤ R := by linarith
  have ht' : start ∈ Icc (-5*(r/2)/2) (7*(r/2)/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hn : G.support.Nonempty := by
    have hh := congrArg Gate.support hphy
    change f.sourceOffsetMap n '' G.support = cfg.support at hh
    obtain ⟨z,hz,_⟩ := hh.symm ▸ cfgMem
    exact ⟨z,hz⟩
  refine ⟨cfg,hcfg,hphy,hn,hinj,c,B ∘ e,
    ((graph i).queryBallSection_isOpenEmbedding hc hR hb hscale' ht').comp e.isOpenEmbedding,
    fun z => (graph i).queryBallSection_rightInverse hc hR hb hscale' ht' (e z),?_,
    fun z => query_in_three_shells (graph i) hc hr hscale ht (e z),?_⟩
  · rw [range_comp,e.surjective.range_eq,image_univ]
    change ((graph i).sourceGraphGate hc hR (2*a) _ _ micro).support ⊆ _
    rw [hradius]
    apply gate_in_anchored_ball (graph i) hc hR hr hscale hμ.le hμ' ht
    · intro z _
      simp only [Function.comp_apply,add_sub_cancel_left]
      simpa only [q,hradius] using (hheights ((graph i).map z)).1.trans (show growth+4*m*micro+2*micro ≤ r/16 by linarith)
    · intro z _
      simp only [Function.comp_apply,add_sub_cancel_left]
      simpa only [q,hradius] using (hheights ((graph i).map z)).2.trans (show growth+4*m*micro+2*micro ≤ r/16 by linarith)
  · intro z hz
    have hh := shiftedCoordinateSourceGate_support_height hc hR center graph color ha hg'.le hμ.le hdisk htotal i hz
    change |z.2-start| ≤ growth+4*m*micro+4*micro at hh
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,ht.1,ht.2]

end ExtendibilityPaper.SectionEight
