import ExtendibilityPaper.Geometry.TameGrowthSourceGate

/-!
# Actual source-collar sections over physical balls

The quantitative global coordinate inverse places a small physical ball
inside the box where the chart is the original normal-offset map. Composing
that inverse with the selected source graph gives an open embedded section.
This construction retains the selected boundary sheet even when different
immersed sheets overlap in the ambient space.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- The actual branch over a physical ball, with values in its selected
source boundary sheet and normal coordinate. -/
def sourceBallSection (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (q : normalHyperplane (normal.map y) × ℝ) (rho : ℝ) :
    ball (g.offsetCoordinateHomeomorph hc hR q) rho → N × ℝ :=
  fun z => g.sourcePlacement ((g.offsetCoordinateHomeomorph hc hR).symm z)

/-- Every point in the physical ball has inverse coordinates within twice
its radius of the center parameters. -/
theorem inverse_ball_coordinate_bounds (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s height : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s) (ht : |q.2| ≤ height)
    {z : Ambient d} (hz : z ∈ ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    dist ((g.offsetCoordinateHomeomorph hc hR).symm z).1
        (f.projectedBoundary normal y y) < s+2*rho ∧
      |((g.offsetCoordinateHomeomorph hc hR).symm z).2| < height+2*rho := by
  let e := g.offsetCoordinateHomeomorph hc hR
  have hd : dist (e.symm z) q < 2*rho := by
    have h := (g.offsetCoordinateHomeomorph_symm_lipschitz hc hR).dist_le_mul z (e q)
    change dist (e.symm z) (e.symm (e q)) ≤ (2 : ℝ)*dist z (e q) at h
    rw [e.symm_apply_apply] at h
    exact h.trans_lt (mul_lt_mul_of_pos_left hz (by norm_num))
  rw [Prod.dist_eq, max_lt_iff] at hd
  constructor
  · have htri := dist_triangle (e.symm z).1 q.1 (f.projectedBoundary normal y y)
    change dist (e.symm z).1 (f.projectedBoundary normal y y) < _
    linarith [hd.1]
  · have htri := dist_triangle (e.symm z).2 q.2 0
    simp only [dist_zero_right, Real.norm_eq_abs] at htri
    change |(e.symm z).2| < _
    linarith [hd.2]

/-- The entire inverse image lies in the box where the global chart
agrees with the original normal-offset map. -/
theorem inverse_ball_mem_box (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s height : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s) (ht : |q.2| ≤ height)
    (hsize : s+2*rho ≤ R/32) (hdepth : height+2*rho ≤ R/32)
    {z : Ambient d} (hz : z ∈ ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    (g.offsetCoordinateHomeomorph hc hR).symm z ∈
      closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32) := by
  obtain ⟨hx,ht'⟩ := g.inverse_ball_coordinate_bounds hc hR hq ht hz
  exact ⟨hx.le.trans hsize, by
    simpa only [Set.mem_Icc, neg_div] using abs_le.mp (ht'.le.trans hdepth)⟩

/-- Physical evaluation of the branch is exactly the original point in
the physical ball. -/
theorem sourceBallSection_rightInverse (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s height : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s) (ht : |q.2| ≤ height)
    (hsize : s+2*rho ≤ R/32) (hdepth : height+2*rho ≤ R/32)
    (z : ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    f.sourceOffsetMap normal (g.sourceBallSection hc hR q rho z) = z := by
  change g.offsetMap ((g.offsetCoordinateHomeomorph hc hR).symm z) = z
  rw [← g.offsetCoordinateHomeomorph_eq hc hR
    (g.inverse_ball_mem_box hc hR hq ht hsize hdepth z.property)]
  exact Homeomorph.apply_symm_apply _ _

/-- The selected branch contains exactly the selected source placement
of the inverse physical ball. -/
theorem sourceBallSection_range (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (q : normalHyperplane (normal.map y) × ℝ) (rho : ℝ) :
    Set.range (g.sourceBallSection hc hR q rho) =
      g.sourcePlacement '' ((g.offsetCoordinateHomeomorph hc hR) ⁻¹'
        ball (g.offsetCoordinateHomeomorph hc hR q) rho) := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨(g.offsetCoordinateHomeomorph hc hR).symm z,
      by simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using z.property,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨g.offsetCoordinateHomeomorph hc hR v,hv⟩,?_⟩
    simp only [sourceBallSection, Homeomorph.symm_apply_apply]

theorem sourceBallSection_center (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (q : normalHyperplane (normal.map y) × ℝ) {rho : ℝ} (hrho : 0 < rho) :
    g.sourceBallSection hc hR q rho ⟨g.offsetCoordinateHomeomorph hc hR q,
      mem_ball_self hrho⟩ = g.sourcePlacement q := by
  simp only [sourceBallSection, Homeomorph.symm_apply_apply]

/-- The branch is an open embedding, proved by factoring through the
open embedded graph disk times the normal coordinate. -/
theorem sourceBallSection_isOpenEmbedding (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s)
    (hsize : s+2*rho ≤ R/32) :
    IsOpenEmbedding (g.sourceBallSection hc hR q rho) := by
  let e := g.offsetCoordinateHomeomorph hc hR
  let D := ball (f.projectedBoundary normal y y) (R/8)
  have hparam (z : ball (e q) rho) : (e.symm z).1 ∈ D := by
    have hx := (g.inverse_ball_coordinate_bounds hc hR hq (le_refl |q.2|) z.property).1
    change dist (e.symm z).1 (f.projectedBoundary normal y y) < R/8
    linarith
  let lift : ball (e q) rho → D × ℝ := fun z => (⟨(e.symm z).1,hparam z⟩,(e.symm z).2)
  have hval : IsOpenEmbedding (Prod.map (Subtype.val : D → normalHyperplane (normal.map y))
      (id : ℝ → ℝ)) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hcomp : IsOpenEmbedding ((Prod.map Subtype.val (id : ℝ → ℝ)) ∘ lift) := by
    change IsOpenEmbedding (e.symm ∘ (Subtype.val : ball (e q) rho → Ambient d))
    exact e.symm.isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal
  have hlift : IsOpenEmbedding lift := hval.of_comp lift hcomp
  have hgraph : IsOpenEmbedding (Prod.map (D.domRestrict g.map) (id : ℝ → ℝ)) :=
    g.open_embedding.prodMap IsOpenEmbedding.id
  exact hgraph.comp hlift

/-- A physical ball satisfying the explicit box margins has an actual
open embedded right-inverse branch in the original source collar. -/
theorem exists_admissible_ball_section (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {q : normalHyperplane (normal.map y) × ℝ} {rho s height : ℝ}
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s) (ht : |q.2| ≤ height)
    (hsize : s+2*rho ≤ R/32) (hdepth : height+2*rho ≤ R/32) :
    ∃ branch : ball (g.offsetCoordinateHomeomorph hc hR q) rho → N × ℝ,
      IsOpenEmbedding branch ∧
      (∀ z, f.sourceOffsetMap normal (branch z) = z) ∧
      Set.range branch = g.sourcePlacement '' ((g.offsetCoordinateHomeomorph hc hR) ⁻¹'
        ball (g.offsetCoordinateHomeomorph hc hR q) rho) := by
  exact ⟨g.sourceBallSection hc hR q rho,
    g.sourceBallSection_isOpenEmbedding hc hR hq hsize,
    g.sourceBallSection_rightInverse hc hR hq ht hsize hdepth,
    g.sourceBallSection_range hc hR q rho⟩

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.inverse_ball_mem_box,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceBallSection_rightInverse,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceBallSection_isOpenEmbedding,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.exists_admissible_ball_section] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
