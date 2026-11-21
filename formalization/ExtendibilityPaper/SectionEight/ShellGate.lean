import ExtendibilityPaper.SectionEight.ShellAnchor
import ExtendibilityPaper.Geometry.TameGrowthMacroGeometry

/-! Each local growth gate fits a full physical ball centered at the
prescribed front height. This choice keeps the ball in the three shells. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar Geometry.TameGrowth Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N]
  {f : ImmersedRegion d M N} {n : f.UnitNormal} {R r : ℝ} {y : N}

theorem gate_in_anchored_ball (g : f.LocalBoundaryGraph n y (R/8))
    (hc : f.CurvatureBound n R) (hR : 0 < R) {micro start : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (hμ : 0 ≤ micro) (hμ' : micro ≤ r/100)
    (ht : start ∈ Icc 0 r) {lower upper : normalHyperplane (n.map y) → ℝ}
    (lo : ∀ v ∈ closedBall (f.projectedBoundary n y y) (r/6), |lower v-start| ≤ r/16)
    (hi : ∀ v ∈ closedBall (f.projectedBoundary n y y) (r/6), |upper v-start| ≤ r/16) :
    (g.sourceGraphGate hc hR (r/6) lower upper micro).support ⊆
      range (g.queryBallSection hc hR start (r/2)) := by
  let o := f.projectedBoundary n y y
  let e := g.offsetCoordinateHomeomorph hc hR
  have ha₁ (v) (hv : v ∈ closedBall o (r/6)) : |lower v| ≤ r+r/16 := by
    apply abs_le.mpr; constructor <;> linarith [(abs_le.mp (lo v hv)).1,(abs_le.mp (lo v hv)).2,ht.1,ht.2]
  have ha₂ (v) (hv : v ∈ closedBall o (r/6)) : |upper v| ≤ r+r/16 := by
    apply abs_le.mpr; constructor <;> linarith [(abs_le.mp (hi v hv)).1,(abs_le.mp (hi v hv)).2,ht.1,ht.2]
  have lip := hc.normalOffsetGraph_lipschitzOnWith hR y (convex_ball _ _) isOpen_ball.uniqueDiffOn
    g.smooth g.projection (fun v hv => (g.normal_variation v hv).trans (by norm_num))
  rintro _ ⟨q,hq,rfl⟩
  have h := physicalGraphGate_support_preimage_subset e (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR)
    hμ ha₁ ha₂ hq
  have hheight := physicalGraphGate_support_height e (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR)
    hμ lo hi hq
  have hdist : dist q.1 o ≤ r/6+2*micro := h.1
  have hdep : |q.2-start| ≤ r/16+2*micro := hheight
  have hbox : q ∈ closedBall o (R/32) ×ˢ Icc (-R/32) (R/32) :=
    ⟨by change dist q.1 o ≤ R/32; linarith,by constructor <;> linarith [(abs_le.mp hdep).1,(abs_le.mp hdep).2,ht.1,ht.2]⟩
  have hq₁ : q.1 ∈ ball o (R/8) := by change dist q.1 o < R/8; linarith
  have hq₂ : q.2 ∈ Icc (-R/16) (R/16) := ⟨by linarith [hbox.2.1],by linarith [hbox.2.2]⟩
  have hs₂ : start ∈ Icc (-R/16) (R/16) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hphy := lip.dist_le_mul q ⟨hq₁,hq₂⟩ (o,start) ⟨mem_ball_self (by positivity),hs₂⟩
  have hdist' : dist q (o,start) < r/4 := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by linarith,by change |q.2-start| < r/4; linarith⟩
  apply g.sourcePlacement_mem_range_queryBallSection hc hR hbox
  change dist (g.offsetMap q) (f.sourceOffsetMap n (y,start)) < 2*(r/2)
  have haxis : g.offsetMap (o,start) = f.sourceOffsetMap n (y,start) := by
    simp [LocalBoundaryGraph.offsetMap,sourceOffsetMap,o,g.basepoint]
  rw [← haxis]
  change dist (g.offsetMap q) (g.offsetMap (o,start)) ≤ (4:ℝ)*dist q (o,start) at hphy
  linarith

end ExtendibilityPaper.SectionEight
