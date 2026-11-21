import ExtendibilityPaper.Geometry.TameGrowthUniformGraph
import ExtendibilityPaper.Geometry.TameGrowthOffsetBounds
import ExtendibilityPaper.Geometry.TameGrowthImageBall
import ExtendibilityPaper.Geometry.TameGrowthInverseDerivative

/-!
# Uniform normal-offset charts with a physical image ball

The actual normal-offset map of a proved local boundary graph is smooth.
Curvature gives its inverse distance bound, which forces invertibility of its
derivative and hence the local homeomorphism property. Compactness of a
smaller parameter ball then proves that its image contains the ambient ball
of radius `R / 512`. No image-ball or tubular-chart existence is assumed.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N}

namespace LocalBoundaryGraph

/-- The physical normal-offset formula for an actual source boundary graph. -/
def offsetMap {r : ℝ} (g : f.LocalBoundaryGraph normal y r)
    (z : normalHyperplane (normal.map y) × ℝ) : Ambient d :=
  f.boundaryMap (g.map z.1) + z.2 • normal.map (g.map z.1)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
@[simp]
theorem offsetMap_center {r : ℝ} (g : f.LocalBoundaryGraph normal y r) :
    g.offsetMap (f.projectedBoundary normal y y, 0) = f.boundaryMap y := by
  simp only [offsetMap, zero_smul, add_zero, g.basepoint]

/-- Smoothness of the graph and its actual normal gives smoothness of the
offset formula, for arbitrary signed height parameters. -/
theorem offsetMap_contDiffOn {r : ℝ} (g : f.LocalBoundaryGraph normal y r) (s : Set ℝ) :
    ContDiffOn ℝ ∞ g.offsetMap ((Metric.ball (f.projectedBoundary normal y y) r) ×ˢ s) := by
  have ha := f.ambientGraph_contDiffOn normal y g.smooth
  have hn : ContDiffOn ℝ ∞ (normal.map ∘ g.map)
      (Metric.ball (f.projectedBoundary normal y y) r) :=
    (normal.map.contMDiff.comp_contMDiffOn g.smooth).contDiffOn
  have hfst : MapsTo (Prod.fst : normalHyperplane (normal.map y) × ℝ → _)
      (Metric.ball (f.projectedBoundary normal y y) r ×ˢ s)
      (Metric.ball (f.projectedBoundary normal y y) r) := fun _ hz => hz.1
  have ha' := ha.comp contDiff_fst.contDiffOn hfst
  have hn' := hn.comp contDiff_fst.contDiffOn hfst
  change ContDiffOn ℝ ∞ (fun z : normalHyperplane (normal.map y) × ℝ =>
    f.boundaryMap (g.map z.1) + z.2 • normal.map (g.map z.1)) _
  simpa only [Function.comp_def, Pi.smul_apply'] using
    ha'.add (contDiff_snd.contDiffOn.smul hn')

/-- Curvature supplies the inverse distance bound on the actual normal-offset
map throughout its graph ball and closed signed-depth interval. -/
theorem offsetMap_inverse_dist_bound {R : ℝ} (g : f.LocalBoundaryGraph normal y (R / 8))
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    {p q : normalHyperplane (normal.map y) × ℝ}
    (hp : p ∈ Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Icc (-R / 16) (R / 16))
    (hq : q ∈ Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Icc (-R / 16) (R / 16)) :
    dist p q ≤ 16 * dist (g.offsetMap p) (g.offsetMap q) := by
  exact hcurvature.normalOffsetGraph_inverse_dist_bound hR y (convex_ball _ _)
    Metric.isOpen_ball.uniqueDiffOn g.smooth g.projection g.normal_variation hp hq

/-- The offset formula is a local homeomorphism on the open parameter box,
proved from the distance bound and the inverse function theorem. -/
theorem offsetMap_isLocalHomeomorphOn {R : ℝ} (g : f.LocalBoundaryGraph normal y (R / 8))
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) :
    IsLocalHomeomorphOn g.offsetMap
      (Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Ioo (-R / 16) (R / 16)) := by
  apply isLocalHomeomorphOn_of_contDiffOn_of_inverse_bound
    (Metric.isOpen_ball.prod isOpen_Ioo) (g.offsetMap_contDiffOn _)
  · intro p hp q hq
    exact g.offsetMap_inverse_dist_bound hcurvature hR
      ⟨hp.1,hp.2.1.le,hp.2.2.le⟩ ⟨hq.1,hq.2.1.le,hq.2.2.le⟩
  · exact (normalFrame (normal.map y) (normal.norm_one y)).toLinearEquiv.finrank_eq

/-- The quantitative inverse estimate also gives injectivity on the whole
box, including its closed signed-depth endpoints. -/
theorem offsetMap_injOn {R : ℝ} (g : f.LocalBoundaryGraph normal y (R / 8))
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) :
    Set.InjOn g.offsetMap
      (Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Icc (-R / 16) (R / 16)) := by
  intro p hp q hq heq
  have h := g.offsetMap_inverse_dist_bound hcurvature hR hp hq
  rw [heq, dist_self, mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The smaller closed parameter ball is strictly inside the smooth offset
box, for the product maximum metric. -/
theorem offset_closedBall_subset_openBox {R : ℝ} (hR : 0 < R) :
    Metric.closedBall (f.projectedBoundary normal y y, (0 : ℝ)) (R / 32) ⊆
      Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Ioo (-R / 16) (R / 16) := by
  intro z hz
  change dist z (f.projectedBoundary normal y y, (0 : ℝ)) ≤ R / 32 at hz
  rw [Prod.dist_eq, max_le_iff] at hz
  have ht : |z.2| ≤ R / 32 := by
    simpa only [Real.dist_eq, sub_zero] using hz.2
  have ht' := abs_le.mp ht
  refine ⟨?_,?_,?_⟩
  · change dist z.1 (f.projectedBoundary normal y y) < R / 8
    linarith [hz.1]
  · linarith [ht'.1]
  · linarith [ht'.2]

/-- The actual offset chart covers a uniform ambient ball. Its parameter
preimage is inside the radius-`R/32` ball around the graph basepoint at zero
height; the physical radius is `R/512`. -/
theorem physical_ball_subset_offsetMap_image {R : ℝ}
    (g : f.LocalBoundaryGraph normal y (R / 8))
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) :
    Metric.ball (f.boundaryMap y) (R / 512) ⊆
      g.offsetMap '' Metric.ball (f.projectedBoundary normal y y, (0 : ℝ)) (R / 32) := by
  have hbox := offset_closedBall_subset_openBox (f := f) (normal := normal) (y := y) hR
  have hball := Metric.ball_subset_closedBall.trans hbox
  have hcont := (g.offsetMap_contDiffOn (Ioo (-R / 16) (R / 16))).continuousOn.mono hbox
  have hlocal := (g.offsetMap_isLocalHomeomorphOn hcurvature hR).mono hball
  have hinverse : ∀ z ∈ Metric.closedBall (f.projectedBoundary normal y y, (0 : ℝ)) (R / 32),
      dist z (f.projectedBoundary normal y y, (0 : ℝ)) ≤
        16 * dist (g.offsetMap z) (g.offsetMap (f.projectedBoundary normal y y, 0)) := by
    intro z hz
    have hzbox := hbox hz
    apply g.offsetMap_inverse_dist_bound hcurvature hR ⟨hzbox.1,hzbox.2.1.le,hzbox.2.2.le⟩
    refine ⟨Metric.mem_ball_self (by positivity),?_,?_⟩ <;> dsimp <;> linarith
  have h := ball_subset_image_ball_of_inverse_bound g.offsetMap
    (f.projectedBoundary normal y y, (0 : ℝ)) (show 0 < R / 32 by positivity)
    (show (0 : ℝ) < 16 by norm_num) hcont hlocal hinverse
  simpa only [g.offsetMap_center, show (R / 32) / 16 = R / 512 by ring] using h

end LocalBoundaryGraph

/-- Curvature and compactness construct a smooth injective normal-offset
chart with a uniform physical image ball. The graph and its chart properties
are outputs, rather than additional geometric hypotheses. -/
theorem CurvatureBound.exists_uniform_offset_chart [CompactSpace N] [T2Space N]
    {R : ℝ} (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N) :
    ∃ g : f.LocalBoundaryGraph normal y (R / 8),
      ContDiffOn ℝ ∞ g.offsetMap
        (Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Ioo (-R / 16) (R / 16)) ∧
      IsLocalHomeomorphOn g.offsetMap
        (Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Ioo (-R / 16) (R / 16)) ∧
      Set.InjOn g.offsetMap
        (Metric.ball (f.projectedBoundary normal y y) (R / 8) ×ˢ Icc (-R / 16) (R / 16)) ∧
      Metric.ball (f.boundaryMap y) (R / 512) ⊆
        g.offsetMap '' Metric.ball (f.projectedBoundary normal y y, (0 : ℝ)) (R / 32) := by
  obtain ⟨g⟩ := hcurvature.exists_uniform_boundaryGraph hR y
  exact ⟨g, g.offsetMap_contDiffOn _, g.offsetMap_isLocalHomeomorphOn hcurvature hR,
    g.offsetMap_injOn hcurvature hR, g.physical_ball_subset_offsetMap_image hcurvature hR⟩

end ExtendibilityPaper.Geometry.ImmersedRegion
