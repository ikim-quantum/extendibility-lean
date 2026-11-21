import ExtendibilityPaper.Geometry.TameGrowthGraphDistance
import ExtendibilityPaper.Geometry.TameGrowthContinuation
import ExtendibilityPaper.Geometry.TameGrowthDistanceLower

/-!
# Short source paths remain inside the uniform graph

The image of a smaller closed parameter ball is compact. Its frontier can
only project to the parameter sphere. Connected paths whose projection
stays strictly inside this sphere cannot leave the graph image.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Topology ENNReal Bundle

namespace ExtendibilityPaper.Geometry

section Trapping

variable {E X : Type*} [MetricSpace E] [ProperSpace E]
variable [TopologicalSpace X] [T2Space X]

/-- An open embedded graph over a ball traps every connected set that starts
inside a smaller subgraph and projects strictly inside its parameter ball. -/
theorem preconnected_subset_graph_of_projection_mem_ball
    {p : X → E} {g : E → X} {c : E} {r s : ℝ}
    (hsr : s < r)
    (hg : ContinuousOn g (Metric.ball c r))
    (hopen : IsOpenEmbedding ((Metric.ball c r).domRestrict g))
    (hprojection : ∀ v ∈ Metric.ball c r, p (g v) = v)
    {S : Set X} (hS : IsPreconnected S)
    (hmeet : (S ∩ g '' Metric.ball c s).Nonempty)
    (hinside : ∀ x ∈ S, p x ∈ Metric.ball c s) :
    S ⊆ g '' Metric.ball c s := by
  have hsub : Metric.closedBall c s ⊆ Metric.ball c r := by
    intro v hv
    exact lt_of_le_of_lt hv hsr
  have hsub' : Metric.ball c s ⊆ Metric.ball c r :=
    Metric.ball_subset_ball hsr.le
  have hUopen : IsOpen (g '' Metric.ball c s) := by
    have heq : ((Metric.ball c r).domRestrict g) ''
        ((Subtype.val : Metric.ball c r → E) ⁻¹' Metric.ball c s) =
        g '' Metric.ball c s := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hsub' hv⟩, hv, rfl⟩
    rw [← heq]
    exact hopen.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hclosed : IsClosed (g '' Metric.closedBall c s) :=
    ((isCompact_closedBall c s).image_of_continuousOn (hg.mono hsub)).isClosed
  have hclosure : closure (g '' Metric.ball c s) ⊆ g '' Metric.closedBall c s :=
    closure_minimal (image_mono Metric.ball_subset_closedBall) hclosed
  apply preconnected_subset_of_avoids_frontier hS hUopen hmeet
  apply Set.disjoint_left.mpr
  intro x hx hfrontier
  obtain ⟨v, hv, hvx⟩ := hclosure (frontier_subset_closure hfrontier)
  have hp : p x = v := hvx ▸ hprojection v (hsub hv)
  have hvin : v ∈ Metric.ball c s := hp ▸ hinside x hx
  rw [hUopen.frontier_eq] at hfrontier
  exact hfrontier.2 ⟨v, hvin, hvx⟩

end Trapping

namespace ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N]

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The path-trapping statement with an arbitrary starting point on the
smaller graph. -/
theorem LocalBoundaryGraph.mem_image_of_projected_path_of_start_mem
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r s : ℝ}
    (g : f.LocalBoundaryGraph normal y r) (hsr : s < r)
    {curve : ℝ → N} (hcurve : ContinuousOn curve (Icc 0 1))
    (hzero : curve 0 ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s)
    (hinside : ∀ t ∈ Icc 0 1, f.projectedBoundary normal y (curve t) ∈
      Metric.ball (f.projectedBoundary normal y y) s) :
    curve 1 ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s := by
  have hS := isPreconnected_Icc.image curve hcurve
  have hmeet : (curve '' Icc 0 1 ∩
      g.map '' Metric.ball (f.projectedBoundary normal y y) s).Nonempty :=
    ⟨curve 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hzero⟩
  have htrap := preconnected_subset_graph_of_projection_mem_ball hsr
    g.smooth.continuousOn g.open_embedding g.projection hS hmeet
    (by rintro x ⟨t, ht, rfl⟩; exact hinside t ht)
  exact htrap ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- A source path starting at the center cannot leave the smaller graph
while its projected coordinates stay in the smaller parameter ball. -/
theorem LocalBoundaryGraph.mem_image_of_projected_path
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {r s : ℝ}
    (g : f.LocalBoundaryGraph normal y r) (hs : 0 < s) (hsr : s < r)
    {curve : ℝ → N} (hcurve : ContinuousOn curve (Icc 0 1))
    (hzero : curve 0 = y)
    (hinside : ∀ t ∈ Icc 0 1, f.projectedBoundary normal y (curve t) ∈
      Metric.ball (f.projectedBoundary normal y y) s) :
    curve 1 ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s := by
  apply g.mem_image_of_projected_path_of_start_mem hsr hcurve _ hinside
  rw [hzero]
  exact ⟨f.projectedBoundary normal y y, Metric.mem_ball_self hs, g.basepoint⟩

/-- A point on the smaller graph cannot travel farther than its remaining
parameter margin without leaving that graph. This supplies the boundary
estimate needed to extend coordinate tent functions by zero. -/
theorem LocalBoundaryGraph.mem_image_of_boundaryEDist_lt_margin
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y x : N} {r s : ℝ}
    (g : f.LocalBoundaryGraph normal y r) (hsr : s < r)
    {v : normalHyperplane (normal.map y)}
    (hv : v ∈ Metric.ball (f.projectedBoundary normal y y) s)
    (hxy : f.boundaryEDist (g.map v) x <
      ENNReal.ofReal (s - dist v (f.projectedBoundary normal y y))) :
    x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (d - 1)) : N → Type) :=
    f.boundaryRiemannianBundle
  have hmargin : 0 < s - dist v (f.projectedBoundary normal y y) := sub_pos.mpr hv
  change Manifold.riemannianEDist (𝓡 (d - 1)) (g.map v) x < _ at hxy
  obtain ⟨curve, hzero, hone, hsmooth, hlength⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hxy
  rw [← hone]
  apply g.mem_image_of_projected_path_of_start_mem hsr hsmooth.continuousOn
    (by rw [hzero]; exact ⟨v, hv, rfl⟩)
  intro t ht
  have hprefix : f.boundaryEDist (g.map v) (curve t) ≤
      Manifold.pathELength (𝓡 (d - 1)) curve 0 t := by
    change Manifold.riemannianEDist (𝓡 (d - 1)) (g.map v) (curve t) ≤ _
    exact Manifold.riemannianEDist_le_pathELength
      (hsmooth.mono (Icc_subset_Icc le_rfl ht.2)) hzero rfl ht.1
  have hshort := hprefix.trans_lt
    ((Manifold.pathELength_mono (I := 𝓡 (d - 1)) le_rfl ht.2).trans_lt hlength)
  have hp := (f.projectedBoundary_edist_le_boundaryEDist normal y (g.map v) (curve t)).trans_lt hshort
  rw [g.projection v ((Metric.ball_subset_ball hsr.le) hv), edist_comm, edist_dist] at hp
  have hdist := (ENNReal.ofReal_lt_ofReal_iff hmargin).mp hp
  change dist (f.projectedBoundary normal y (curve t)) (f.projectedBoundary normal y y) < s
  calc
    _ ≤ dist (f.projectedBoundary normal y (curve t)) v +
        dist v (f.projectedBoundary normal y y) := dist_triangle _ _ _
    _ < s := by linarith

/-- Every sufficiently short intrinsic displacement stays on the chosen
source graph, even when other source sheets have the same ambient image. -/
theorem LocalBoundaryGraph.mem_image_of_boundaryEDist_lt
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y x : N} {r s : ℝ}
    (g : f.LocalBoundaryGraph normal y r) (hs : 0 < s) (hsr : s < r)
    (hxy : f.boundaryEDist y x < ENNReal.ofReal s) :
    x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) s := by
  apply g.mem_image_of_boundaryEDist_lt_margin hsr (Metric.mem_ball_self hs)
  simpa only [g.basepoint, dist_self, sub_zero] using hxy

/-- Leaving a graph disk costs at least the remaining parameter margin
in intrinsic source distance. -/
theorem LocalBoundaryGraph.margin_le_boundaryEDist_of_notMem
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y x : N} {r s : ℝ}
    (g : f.LocalBoundaryGraph normal y r) (hsr : s < r)
    {v : normalHyperplane (normal.map y)}
    (hv : v ∈ Metric.ball (f.projectedBoundary normal y y) s)
    (hx : x ∉ g.map '' Metric.ball (f.projectedBoundary normal y y) s) :
    ENNReal.ofReal (s - dist v (f.projectedBoundary normal y y)) ≤
      f.boundaryEDist (g.map v) x := by
  exact le_of_not_gt (fun h ↦ hx (g.mem_image_of_boundaryEDist_lt_margin hsr hv h))

/-- The useful larger-range formulation for source packing and chart covers. -/
theorem LocalBoundaryGraph.mem_range_of_boundaryEDist_lt
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y x : N} {r s : ℝ}
    (g : f.LocalBoundaryGraph normal y r) (hs : 0 < s) (hsr : s < r)
    (hxy : f.boundaryEDist y x < ENNReal.ofReal s) :
    x ∈ g.map '' Metric.ball (f.projectedBoundary normal y y) r :=
  image_mono (Metric.ball_subset_ball hsr.le)
    (g.mem_image_of_boundaryEDist_lt hs hsr hxy)

end ImmersedRegion

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.preconnected_subset_graph_of_projection_mem_ball,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.mem_image_of_boundaryEDist_lt_margin,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.mem_range_of_boundaryEDist_lt,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.margin_le_boundaryEDist_of_notMem] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
