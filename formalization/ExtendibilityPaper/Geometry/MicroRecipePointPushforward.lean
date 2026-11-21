import ExtendibilityPaper.Geometry.MicroRecipeNearIdentity

/-!
# Point-base microscopic recipes in a nonlinear physical chart

In physical dimension one there is no equator. The two sheet images are
singletons, and their actual distance controls the affine-fiber lens.
Endpoint distance plus positive physical thickness therefore gives the full
support radius. The vacuous horizontal Lipschitz condition is proved with
constant zero, and is not used to infer a bound on endpoint separation.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [Subsingleton E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace GraphLens

omit [NormedSpace ℝ F] [NormedAddCommGroup F] in
theorem image_lowerSheet_eq_singleton (g : GraphLens E) (Φ : E × ℝ → F) :
    Φ '' g.lowerSheet = {Φ (0, g.lower 0)} := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    change t = g.lower 0 at ht
    subst t
    rfl
  · rintro rfl
    exact ⟨(0, g.lower 0), ⟨by simp, rfl⟩, rfl⟩

omit [NormedSpace ℝ F] [NormedAddCommGroup F] in
theorem image_upperSheet_eq_singleton (g : GraphLens E) (Φ : E × ℝ → F) :
    Φ '' g.upperSheet = {Φ (0, g.upper 0)} := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    change t = g.upper 0 at ht
    subst t
    rfl
  · rintro rfl
    exact ⟨(0, g.upper 0), ⟨by simp, rfl⟩, rfl⟩

omit [Subsingleton E] in
/-- The actual endpoint gap has an explicit expression in the local normal. -/
theorem point_endpoint_dist_of_fiber_affine (g : GraphLens E)
    (Φ : E × ℝ → F) (q n : E → F)
    (hΦ : Set.EqOn Φ (fun p => q p.1 + p.2 • n p.1) g.closedLens) :
    dist (Φ (0, g.upper 0)) (Φ (0, g.lower 0)) =
      (g.upper 0 - g.lower 0) * ‖n 0‖ := by
  have hl : (0, g.lower 0) ∈ g.closedLens :=
    g.lowerSheet_subset_closedLens ⟨by simp, rfl⟩
  have hu : (0, g.upper 0) ∈ g.closedLens :=
    g.upperSheet_subset_closedLens ⟨by simp, rfl⟩
  rw [hΦ hu, hΦ hl]
  dsimp
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (g.interior_lt 0 (by simp)))]

/-- With a point base, convexity bounds the full closed lens by the actual
distance between its two physical endpoints. -/
theorem point_image_closedLens_subset_closedBall (g : GraphLens E)
    (Φ : E × ℝ → F) (q n : E → F)
    (hΦ : Set.EqOn Φ (fun p => q p.1 + p.2 • n p.1) g.closedLens) :
    Φ '' g.closedLens ⊆ Metric.closedBall (Φ (0, g.lower 0))
      (dist (Φ (0, g.upper 0)) (Φ (0, g.lower 0))) := by
  apply g.image_closedLens_subset_closedBall_of_fiber_affine Φ q n hΦ
  · rw [g.image_lowerSheet_eq_singleton]
    exact Set.singleton_subset_iff.mpr (by simp)
  · rw [g.image_upperSheet_eq_singleton]
    exact Set.singleton_subset_iff.mpr (by simp)

/-- A genuine endpoint bound yields support containment for the literal
physical neighborhoods and enclosed region. -/
theorem point_configurationOfMap_support_subset_ball (g : GraphLens E)
    (Φ : E × ℝ → F) (q n : E → F)
    (hΦ : Set.EqOn Φ (fun p => q p.1 + p.2 • n p.1) g.closedLens)
    {a R : ℝ} (ha : 0 < a)
    (hgap : dist (Φ (0, g.upper 0)) (Φ (0, g.lower 0)) + a ≤ R) :
    (g.configurationOfMap Φ a).support ⊆ Metric.ball (Φ (0, g.lower 0)) R :=
  (g.configurationOfMap_support_subset_ball_of_closedLens_bound Φ ha
    (g.point_image_closedLens_subset_closedBall Φ q n hΦ)).trans
    (Metric.ball_subset_ball hgap)

end GraphLens

variable [NormedSpace ℝ E]

/-- The unique horizontal linear isometry from the point space. -/
def pointHorizontalLinearIsometry : E →ₗᵢ[ℝ] F where
  toFun _ := 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  norm_map' x := by rw [Subsingleton.elim x 0]; simp

/-- Nonlinear point-base recipes with the actual endpoint gap recorded.
Radius positivity follows from the displayed gap condition and thickness. -/
structure StandardPointNearIdentityRecipe (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a R : ℝ) where
  lens : GraphLens E
  chart : (E × ℝ) ≃ₜ F
  localBase : E → F
  localNormal : E → F
  agrees : Set.EqOn chart (fun p => localBase p.1 + p.2 • localNormal p.1) lens.closedLens
  thickness_pos : 0 < a
  gap_enclosed : dist (chart (0, lens.upper 0)) (chart (0, lens.lower 0)) + a ≤ R

namespace StandardPointNearIdentityRecipe

variable {a R : ℝ}

def scale (_p : StandardPointNearIdentityRecipe E F a R) : ℝ := R / 6

def horizontal (_p : StandardPointNearIdentityRecipe E F a R) : E →ₗᵢ[ℝ] F :=
  pointHorizontalLinearIsometry

def lowerEndpoint (p : StandardPointNearIdentityRecipe E F a R) : F :=
  p.chart (0, p.lens.lower 0)

def upperEndpoint (p : StandardPointNearIdentityRecipe E F a R) : F :=
  p.chart (0, p.lens.upper 0)

def endpointGap (p : StandardPointNearIdentityRecipe E F a R) : ℝ :=
  dist p.upperEndpoint p.lowerEndpoint

theorem endpointGap_pos (p : StandardPointNearIdentityRecipe E F a R) : 0 < p.endpointGap := by
  apply dist_pos.mpr
  intro h
  have he := congrArg Prod.snd (p.chart.injective h)
  exact (ne_of_lt (p.lens.interior_lt 0 (by simp))) he.symm

theorem endpointGap_eq (p : StandardPointNearIdentityRecipe E F a R) :
    p.endpointGap = (p.lens.upper 0 - p.lens.lower 0) * ‖p.localNormal 0‖ :=
  p.lens.point_endpoint_dist_of_fiber_affine p.chart p.localBase p.localNormal p.agrees

theorem radius_pos (p : StandardPointNearIdentityRecipe E F a R) : 0 < R := by
  have hg : p.endpointGap + a ≤ R := p.gap_enclosed
  linarith [p.endpointGap_pos, p.thickness_pos]

theorem scale_pos (p : StandardPointNearIdentityRecipe E F a R) : 0 < p.scale :=
  div_pos p.radius_pos (by norm_num)

def lowerSheet (p : StandardPointNearIdentityRecipe E F a R) : Set F :=
  p.chart '' p.lens.lowerSheet

def upperSheet (p : StandardPointNearIdentityRecipe E F a R) : Set F :=
  p.chart '' p.lens.upperSheet

def interior (p : StandardPointNearIdentityRecipe E F a R) : Set F :=
  p.chart '' p.lens.interior

def configuration (p : StandardPointNearIdentityRecipe E F a R) : Configuration F :=
  p.lens.pushforwardConfiguration p.chart a

def sphereMap (p : StandardPointNearIdentityRecipe E F a R) : UnitSphere E → F :=
  p.lens.pushforwardSphereMap p.chart

theorem lowerSheet_eq_singleton (p : StandardPointNearIdentityRecipe E F a R) :
    p.lowerSheet = {p.lowerEndpoint} := p.lens.image_lowerSheet_eq_singleton p.chart

theorem upperSheet_eq_singleton (p : StandardPointNearIdentityRecipe E F a R) :
    p.upperSheet = {p.upperEndpoint} := p.lens.image_upperSheet_eq_singleton p.chart

theorem normalized_lower_lipschitz (p : StandardPointNearIdentityRecipe E F a R) :
    LipschitzWith 0
      (fun x => p.scale⁻¹ • p.chart (x, p.lens.lower x) - p.horizontal x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Subsingleton.elim x y]
  simp

theorem normalized_upper_lipschitz (p : StandardPointNearIdentityRecipe E F a R) :
    LipschitzWith 0
      (fun x => p.scale⁻¹ • p.chart (x, p.lens.upper x) - p.horizontal x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Subsingleton.elim x y]
  simp

theorem closedLens_image_subset_closedBall (p : StandardPointNearIdentityRecipe E F a R) :
    p.chart '' p.lens.closedLens ⊆ Metric.closedBall p.lowerEndpoint p.endpointGap :=
  p.lens.point_image_closedLens_subset_closedBall p.chart p.localBase p.localNormal p.agrees

theorem support_subset_ball (p : StandardPointNearIdentityRecipe E F a R) :
    p.configuration.support ⊆ Metric.ball p.lowerEndpoint R :=
  p.lens.point_configurationOfMap_support_subset_ball p.chart p.localBase p.localNormal
    p.agrees p.thickness_pos p.gap_enclosed

/-- The point base is automatically proper, so no dimension assumption is
needed to obtain the genuine two-point sphere embedding. -/
theorem isEmbedding_sphereMap (p : StandardPointNearIdentityRecipe E F a R) :
    Topology.IsEmbedding p.sphereMap := p.lens.isEmbedding_pushforwardSphereMap p.chart

theorem image_lowerHemisphere (p : StandardPointNearIdentityRecipe E F a R) :
    p.sphereMap '' lowerHemisphere = p.lowerSheet :=
  p.lens.image_pushforwardSphereMap_lowerHemisphere p.chart

theorem image_upperHemisphere (p : StandardPointNearIdentityRecipe E F a R) :
    p.sphereMap '' upperHemisphere = p.upperSheet :=
  p.lens.image_pushforwardSphereMap_upperHemisphere p.chart

theorem range_sphereMap (p : StandardPointNearIdentityRecipe E F a R) :
    Set.range p.sphereMap = p.lowerSheet ∪ p.upperSheet :=
  p.lens.range_pushforwardSphereMap p.chart

theorem interior_eq_component (p : StandardPointNearIdentityRecipe E F a R) :
    p.interior = connectedComponentIn (Set.range p.sphereMap)ᶜ
      (p.chart ((0 : E), (p.lens.lower 0 + p.lens.upper 0) / 2)) :=
  p.lens.pushforwardInterior_eq_component_of_midpoint p.chart

theorem configuration_C (p : StandardPointNearIdentityRecipe E F a R) :
    p.configuration.C = p.interior \
      (Metric.thickening a p.lowerSheet ∪ Metric.thickening a p.upperSheet) := rfl

theorem configuration_C_eq_component (p : StandardPointNearIdentityRecipe E F a R) :
    p.configuration.C =
      connectedComponentIn (Set.range p.sphereMap)ᶜ
        (p.chart ((0 : E), (p.lens.lower 0 + p.lens.upper 0) / 2)) \
      (Metric.thickening a p.lowerSheet ∪ Metric.thickening a p.upperSheet) := by
  rw [p.configuration_C, p.interior_eq_component]

theorem configuration_input (p : StandardPointNearIdentityRecipe E F a R) :
    p.configuration.input = Metric.thickening a p.lowerSheet :=
  p.lens.configurationOfMap_input p.chart a

theorem configuration_discardedSide (p : StandardPointNearIdentityRecipe E F a R) :
    p.configuration.discardedSide = Metric.thickening a p.upperSheet :=
  p.lens.configurationOfMap_discardedSide p.chart a

theorem configuration_toGate_eq_graphBand (p : StandardPointNearIdentityRecipe E F a R) :
    p.configuration.toGate = Gate.replacement
      (p.chart '' TameGrowth.graphBand (Metric.closedBall 0 1) p.lens.lower p.lens.upper)
      (Metric.thickening a p.lowerSheet) (Metric.thickening a p.upperSheet) :=
  p.lens.pushforwardConfiguration_toGate_eq_graphBand p.chart p.thickness_pos

theorem configuration_eq_local (p : StandardPointNearIdentityRecipe E F a R) :
    p.configuration = p.lens.configurationOfMap
      (fun z => p.localBase z.1 + z.2 • p.localNormal z.1) a :=
  p.lens.pushforwardConfiguration_eq_local p.chart _ p.agrees a

theorem sphereMap_eq_local (p : StandardPointNearIdentityRecipe E F a R) :
    p.sphereMap =
      (fun z => p.localBase z.1 + z.2 • p.localNormal z.1) ∘
        graphSphereMap p.lens.lower p.lens.upper :=
  p.lens.pushforwardSphereMap_eq_local p.chart _ p.agrees

end StandardPointNearIdentityRecipe

def standardPointNearIdentityConfigurations (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a R : ℝ) : Set (Configuration F) :=
  Set.range (fun p : StandardPointNearIdentityRecipe E F a R => p.configuration)

theorem standardPointNearIdentityConfigurations_support_bounded {a R : ℝ}
    {p : Configuration F} (hp : p ∈ standardPointNearIdentityConfigurations E F a R) :
    ∃ c : F, p.support ⊆ Metric.ball c R := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨q.lowerEndpoint, q.support_subset_ball⟩

end ExtendibilityPaper.Geometry.MicroRecipe
