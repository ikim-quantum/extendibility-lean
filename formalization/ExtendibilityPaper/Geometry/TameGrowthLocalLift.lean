import ExtendibilityPaper.Geometry.TameGrowthLocalGraph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.FunProp

/-!
# Smooth inverse neighborhoods and initial straight-line lifts

With a smooth atlas on the boundary source, the local graph inverse is smooth
on its whole target after restricting to the open normal cap. A short straight
line in the fixed hyperplane therefore has an actual smooth source lift.
The interval is obtained from openness, with no uniform length asserted.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]

/-- Any local inverse of the projected boundary is smooth at a point where
the normals are sufficiently close. Local inverse uniqueness transfers the
coordinate inverse function theorem to the given source local homeomorphism. -/
theorem projectedBoundary_inverse_contMDiffAt (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    (e : OpenPartialHomeomorph N (normalHyperplane (normal.map y)))
    (he : Set.EqOn e (f.projectedBoundary normal y) e.source)
    (v : normalHyperplane (normal.map y)) (hv : v ∈ e.target)
    (hclose : ‖normal.map (e.symm v) - normal.map y‖ < 1) :
    ContMDiffAt (modelWithCornersSelf ℝ (normalHyperplane (normal.map y)))
      (𝓡 (d - 1)) ∞ e.symm v := by
  let z := e.symm v
  let c := chartAt (Ambient (d - 1)) z
  have hz : z ∈ e.source := e.map_target hv
  have hpz : f.projectedBoundary normal y z = v := by
    rw [← he hz]
    exact e.right_inv hv
  obtain ⟨L, hL, hzL, hLsmooth⟩ := f.exists_projectedBoundaryInChart_localInverse normal y z hclose
  have hc : z ∈ c.source := mem_chart_source _ _
  have hLc : L (c z) = v := by
    rw [hL, f.projectedBoundaryInChart_chartAt normal y z z hc, hpz]
  have hcv : L.symm v = c z := by
    rw [← hLc]
    exact L.left_inv hzL
  have hvL : v ∈ L.target := hLc ▸ L.map_source hzL
  have hLs : ContDiffAt ℝ ∞ L.symm v := by
    have hpoint : f.projectedBoundaryInChart normal y z (extChartAt (𝓡 (d - 1)) z z) = v := by
      change f.projectedBoundaryInChart normal y z (c z) = v
      rw [← hL, hLc]
    rwa [hpoint] at hLsmooth
  let q := c.symm ∘ L.symm
  have hqv : q v = z := by
    change c.symm (L.symm v) = z
    rw [hcv, c.left_inv hc]
  have hcs : ContMDiffAt (𝓡 (d - 1)) (𝓡 (d - 1)) ∞ c.symm (L.symm v) := by
    rw [hcv]
    exact (contMDiffOn_chart_symm (I := 𝓡 (d - 1))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hc))
  have hqs : ContMDiffAt (modelWithCornersSelf ℝ (normalHyperplane (normal.map y)))
      (𝓡 (d - 1)) ∞ q v := hcs.comp v hLs.contMDiffAt
  have hqmem : ∀ᶠ u in 𝓝 v, q u ∈ e.source :=
    hqs.continuousAt.eventually_mem (by rw [hqv]; exact e.open_source.mem_nhds hz)
  have hqe : q =ᶠ[𝓝 v] e.symm := by
    filter_upwards [hqmem, e.open_target.mem_nhds hv, L.open_target.mem_nhds hvL] with u hu huE huL
    apply e.injOn hu (e.map_target huE)
    rw [he hu, e.right_inv huE]
    change f.projectedBoundaryInChart normal y z (L.symm u) = u
    rw [← hL, L.right_inv huL]
  exact hqs.congr_of_eventuallyEq hqe.symm

/-- Actual open inverse neighborhoods with smooth forward and inverse maps.
The source is restricted to the open normal cap where projected derivatives
are invertible. -/
theorem exists_projectedBoundary_smoothLocalHomeomorph (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1) :
    ∃ e : OpenPartialHomeomorph N (normalHyperplane (normal.map y)),
      x ∈ e.source ∧ Set.EqOn e (f.projectedBoundary normal y) e.source ∧
      (∀ z ∈ e.source, ‖normal.map z - normal.map y‖ < 1) ∧
      ContMDiffOn (𝓡 (d - 1)) (modelWithCornersSelf ℝ (normalHyperplane (normal.map y)))
        ∞ e e.source ∧
      ContMDiffOn (modelWithCornersSelf ℝ (normalHyperplane (normal.map y))) (𝓡 (d - 1))
        ∞ e.symm e.target := by
  obtain ⟨e, hx, he, _, _⟩ := f.exists_projectedBoundary_localHomeomorph normal y x hclose
  let cap : Set N := {z | ‖normal.map z - normal.map y‖ < 1}
  have hcap : IsOpen cap := isOpen_lt
    ((normal.map.contMDiff.continuous.sub continuous_const).norm) continuous_const
  let e' := e.restr cap
  have hsource : e'.source = e.source ∩ cap := e.restr_source' cap hcap
  have he' : Set.EqOn e' (f.projectedBoundary normal y) e'.source := by
    intro z hz
    exact he ((hsource ▸ hz).1)
  have hcap' : ∀ z ∈ e'.source, ‖normal.map z - normal.map y‖ < 1 := by
    intro z hz
    exact (hsource ▸ hz).2
  refine ⟨e', ?_, he', hcap', ?_, ?_⟩
  · rw [hsource]
    exact ⟨hx, hclose⟩
  · exact (f.projectedBoundary_contMDiff normal y).contMDiffOn.congr he'
  · intro v hv
    exact (f.projectedBoundary_inverse_contMDiffAt normal y e' he' v hv
      (hcap' _ (e'.map_target hv))).contMDiffWithinAt

/-- A short straight line in the fixed hyperplane has a smooth source lift
through any point in the normal cap. The projection equation holds exactly
throughout an open interval around zero. -/
theorem exists_smooth_local_straight_lift (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y x : N) (hclose : ‖normal.map x - normal.map y‖ < 1)
    (w : normalHyperplane (normal.map y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → N,
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) (𝓡 (d - 1)) ∞ γ (Set.Ioo (-ε) ε) ∧
      γ 0 = x ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        f.projectedBoundary normal y (γ t) = f.projectedBoundary normal y x + t • w ∧
        ‖normal.map (γ t) - normal.map y‖ < 1 := by
  obtain ⟨e, hx, he, hcap, _, hinv⟩ :=
    f.exists_projectedBoundary_smoothLocalHomeomorph normal y x hclose
  let line : ℝ → normalHyperplane (normal.map y) :=
    fun t => f.projectedBoundary normal y x + t • w
  have hline : ContDiff ℝ ∞ line := by dsimp [line]; fun_prop
  have hzero : line 0 ∈ e.target := by
    simpa only [line, zero_smul, add_zero, ← he hx] using e.map_source hx
  have hnhds : line ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    hline.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hzero)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hline_mem : ∀ t ∈ Set.Ioo (-ε) ε, line t ∈ e.target := by
    intro t ht
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr ht
  refine ⟨ε, hε, e.symm ∘ line, ?_, ?_, ?_⟩
  · exact hinv.comp hline.contMDiff.contMDiffOn hline_mem
  · change e.symm (f.projectedBoundary normal y x + (0 : ℝ) • w) = x
    rw [zero_smul, add_zero, ← he hx]
    exact e.left_inv hx
  · intro t ht
    have hmem := e.map_target (hline_mem t ht)
    refine ⟨?_, hcap _ hmem⟩
    change f.projectedBoundary normal y (e.symm (line t)) = line t
    rw [← he hmem]
    exact e.right_inv (hline_mem t ht)

end ExtendibilityPaper.Geometry.ImmersedRegion
