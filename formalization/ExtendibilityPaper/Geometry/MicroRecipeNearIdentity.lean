import ExtendibilityPaper.Geometry.MicroRecipePushforwardBounds
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Standard microscopic recipes in a nonlinear chart

The normalized endpoint maps satisfy the manuscript's half-Lipschitz
deviation condition from one common linear isometry. The chart is required
to have an actual affine formula on each vertical fiber of the closed lens.
Consequently its entire enclosed region lies in the convex hull of its two
sheet images. The support bound is a conclusion of these geometric data.
-/

noncomputable section
open scoped NNReal

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal normalized deviation from a common horizontal isometry. -/
def normalizedSheetDeviation (r : ℝ) (h : E → F) (v : E →ₗᵢ[ℝ] F) (x : E) : F :=
  r⁻¹ • h x - v x

theorem dist_le_of_normalizedSheetDeviation {r : ℝ} (hr : 0 < r)
    (h : E → F) (v : E →ₗᵢ[ℝ] F)
    (hh : LipschitzOnWith (1 / 2) (normalizedSheetDeviation r h v)
      (Metric.closedBall (0 : E) 1))
    {x y : E} (hx : x ∈ Metric.closedBall (0 : E) 1)
    (hy : y ∈ Metric.closedBall (0 : E) 1) :
    dist (h x) (h y) ≤ r * (dist x y + (1 / 2 : ℝ) * dist x y) := by
  have heq (z : E) : h z = r • (v z + normalizedSheetDeviation r h v z) := by
    simp [normalizedSheetDeviation, smul_smul, hr.ne']
  rw [heq x, heq y, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
  apply mul_le_mul_of_nonneg_left _ hr.le
  calc
    _ ≤ dist (v x) (v y) +
        dist (normalizedSheetDeviation r h v x) (normalizedSheetDeviation r h v y) :=
      dist_add_add_le _ _ _ _
    _ ≤ dist x y + (1 / 2 : ℝ) * dist x y := by
      rw [v.isometry.dist_eq]
      exact add_le_add le_rfl (by simpa using hh.dist_le_mul x hx y hy)

theorem image_disk_subset_closedBall_of_normalizedSheetDeviation {r : ℝ} (hr : 0 < r)
    (h : E → F) (v : E →ₗᵢ[ℝ] F)
    (hh : LipschitzOnWith (1 / 2) (normalizedSheetDeviation r h v)
      (Metric.closedBall (0 : E) 1))
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    h '' Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall (h x₀) (3 * r) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hx₀' : x₀ ∈ Metric.closedBall (0 : E) 1 := by simp [hx₀]
  have hdist : dist x x₀ ≤ 2 := by
    rw [dist_eq_norm]
    have := norm_sub_le x x₀
    linarith
  have hbound := dist_le_of_normalizedSheetDeviation hr h v hh hx hx₀'
  change dist (h x) (h x₀) ≤ 3 * r
  nlinarith

namespace GraphLens

omit [NormedSpace ℝ E] in
/-- An affine vertical fiber stays in every convex set containing its endpoints.
The equality with the affine formula is needed only on the actual closed lens. -/
theorem image_closedLens_subset_of_fiber_affine (g : GraphLens E)
    (Φ : E × ℝ → F) (q n : E → F)
    (hΦ : Set.EqOn Φ (fun p => q p.1 + p.2 • n p.1) g.closedLens)
    {S : Set F} (hS : Convex ℝ S)
    (hlower : Φ '' g.lowerSheet ⊆ S) (hupper : Φ '' g.upperSheet ⊆ S) :
    Φ '' g.closedLens ⊆ S := by
  rintro _ ⟨⟨x, t⟩, hp, rfl⟩
  have hl : (x, g.lower x) ∈ g.lowerSheet := ⟨hp.1, rfl⟩
  have hu : (x, g.upper x) ∈ g.upperSheet := ⟨hp.1, rfl⟩
  have hle : g.lower x ≤ g.upper x := hp.2.1.trans hp.2.2
  rcases hle.eq_or_lt with heq | hlt
  · have ht : t = g.lower x := by linarith [hp.2.1, hp.2.2]
    subst t
    exact hlower ⟨_, hl, rfl⟩
  · let α : ℝ := (t - g.lower x) / (g.upper x - g.lower x)
    have hden : 0 < g.upper x - g.lower x := sub_pos.mpr hlt
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hp.2.1) hden.le
    have hα₁ : α ≤ 1 := (div_le_one hden).mpr (by linarith [hp.2.2])
    have hαeq : α * (g.upper x - g.lower x) = t - g.lower x :=
      div_mul_cancel₀ _ hden.ne'
    have ht : (1 - α) * g.lower x + α * g.upper x = t := by nlinarith
    have hf : Φ (x, t) = (1 - α) • Φ (x, g.lower x) + α • Φ (x, g.upper x) := by
      rw [hΦ hp, hΦ (g.lowerSheet_subset_closedLens hl),
        hΦ (g.upperSheet_subset_closedLens hu)]
      dsimp
      rw [smul_add, smul_add, smul_smul, smul_smul]
      calc
        q x + t • n x = ((1 - α) + α) • q x +
            ((1 - α) * g.lower x + α * g.upper x) • n x := by rw [ht]; simp
        _ = _ := by rw [add_smul, add_smul]; abel
    rw [hf]
    exact hS (hlower ⟨_, hl, rfl⟩) (hupper ⟨_, hu, rfl⟩)
      (sub_nonneg.mpr hα₁) hα (by ring)

omit [NormedSpace ℝ E] in
theorem image_closedLens_subset_closedBall_of_fiber_affine (g : GraphLens E)
    (Φ : E × ℝ → F) (q n : E → F)
    (hΦ : Set.EqOn Φ (fun p => q p.1 + p.2 • n p.1) g.closedLens)
    {c : F} {D : ℝ}
    (hlower : Φ '' g.lowerSheet ⊆ Metric.closedBall c D)
    (hupper : Φ '' g.upperSheet ⊆ Metric.closedBall c D) :
    Φ '' g.closedLens ⊆ Metric.closedBall c D :=
  g.image_closedLens_subset_of_fiber_affine Φ q n hΦ (convex_closedBall c D) hlower hupper

theorem image_closedLens_subset_closedBall_of_nearIdentity (g : GraphLens E)
    (Φ : E × ℝ → F) (q n : E → F)
    (hΦ : Set.EqOn Φ (fun p => q p.1 + p.2 • n p.1) g.closedLens)
    {r : ℝ} (hr : 0 < r) (v : E →ₗᵢ[ℝ] F)
    (hlower : LipschitzOnWith (1 / 2)
      (normalizedSheetDeviation r (fun x => Φ (x, g.lower x)) v)
      (Metric.closedBall (0 : E) 1))
    (hupper : LipschitzOnWith (1 / 2)
      (normalizedSheetDeviation r (fun x => Φ (x, g.upper x)) v)
      (Metric.closedBall (0 : E) 1))
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    Φ '' g.closedLens ⊆ Metric.closedBall (Φ (x₀, g.lower x₀)) (3 * r) := by
  apply g.image_closedLens_subset_closedBall_of_fiber_affine Φ q n hΦ
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    dsimp at hx ht
    subst t
    apply image_disk_subset_closedBall_of_normalizedSheetDeviation hr
      (fun x => Φ (x, g.lower x)) v hlower x₀ hx₀
    exact ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    dsimp at hx ht
    subst t
    rw [g.boundary_eq x₀ hx₀]
    apply image_disk_subset_closedBall_of_normalizedSheetDeviation hr
      (fun x => Φ (x, g.upper x)) v hupper x₀ hx₀
    exact ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩

/-- Half-Lipschitz endpoint deviations and actual affine fibers imply the
full radius estimate, including the physical thickening. -/
theorem configurationOfMap_support_subset_ball_of_nearIdentity (g : GraphLens E)
    (Φ : E × ℝ → F) (q n : E → F)
    (hΦ : Set.EqOn Φ (fun p => q p.1 + p.2 • n p.1) g.closedLens)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (har : a ≤ 3 * r)
    (v : E →ₗᵢ[ℝ] F)
    (hlower : LipschitzOnWith (1 / 2)
      (normalizedSheetDeviation r (fun x => Φ (x, g.lower x)) v)
      (Metric.closedBall (0 : E) 1))
    (hupper : LipschitzOnWith (1 / 2)
      (normalizedSheetDeviation r (fun x => Φ (x, g.upper x)) v)
      (Metric.closedBall (0 : E) 1))
    (x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    (g.configurationOfMap Φ a).support ⊆
      Metric.ball (Φ (x₀, g.lower x₀)) (6 * r) := by
  have hbound := g.image_closedLens_subset_closedBall_of_nearIdentity
    Φ q n hΦ hr v hlower hupper x₀ hx₀
  exact (g.configurationOfMap_support_subset_ball_of_closedLens_bound Φ ha hbound).trans
    (Metric.ball_subset_ball (by linarith))

end GraphLens

/-- Standard recipes with nonlinear coordinates. The vertical formula is
local to the lens and includes variable-normal charts `q x + t • n x`.
The half-Lipschitz sheet conditions use the exact scale `R / 6`. -/
structure StandardNearIdentityRecipe (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a R : ℝ) where
  lens : GraphLens E
  chart : (E × ℝ) ≃ₜ F
  horizontal : E →ₗᵢ[ℝ] F
  localBase : E → F
  localNormal : E → F
  agrees : Set.EqOn chart (fun p => localBase p.1 + p.2 • localNormal p.1) lens.closedLens
  equator : E
  equator_norm : ‖equator‖ = 1
  radius_pos : 0 < R
  thickness_pos : 0 < a
  thickness_le : a ≤ R / 2
  lower_nearflat : LipschitzOnWith (1 / 2)
    (normalizedSheetDeviation (R / 6) (fun x => chart (x, lens.lower x)) horizontal)
    (Metric.closedBall (0 : E) 1)
  upper_nearflat : LipschitzOnWith (1 / 2)
    (normalizedSheetDeviation (R / 6) (fun x => chart (x, lens.upper x)) horizontal)
    (Metric.closedBall (0 : E) 1)

namespace StandardNearIdentityRecipe

variable {a R : ℝ}

def scale (_p : StandardNearIdentityRecipe E F a R) : ℝ := R / 6

theorem scale_pos (p : StandardNearIdentityRecipe E F a R) : 0 < p.scale := by
  dsimp [scale]
  linarith [p.radius_pos]

theorem thickness_le_three_scale (p : StandardNearIdentityRecipe E F a R) :
    a ≤ 3 * p.scale := by
  dsimp [scale]
  linarith [p.thickness_le]

def lowerSheet (p : StandardNearIdentityRecipe E F a R) : Set F :=
  p.chart '' p.lens.lowerSheet

def upperSheet (p : StandardNearIdentityRecipe E F a R) : Set F :=
  p.chart '' p.lens.upperSheet

def interior (p : StandardNearIdentityRecipe E F a R) : Set F :=
  p.chart '' p.lens.interior

def configuration (p : StandardNearIdentityRecipe E F a R) : Configuration F :=
  p.lens.pushforwardConfiguration p.chart a

def referenceCenter (p : StandardNearIdentityRecipe E F a R) : F :=
  p.chart (p.equator, p.lens.lower p.equator)

def sphereMap (p : StandardNearIdentityRecipe E F a R) : UnitSphere E → F :=
  p.lens.pushforwardSphereMap p.chart

theorem normalized_lower_lipschitzOn (p : StandardNearIdentityRecipe E F a R) :
    LipschitzOnWith (1 / 2)
      (fun x => p.scale⁻¹ • p.chart (x, p.lens.lower x) - p.horizontal x)
      (Metric.closedBall (0 : E) 1) := p.lower_nearflat

theorem normalized_upper_lipschitzOn (p : StandardNearIdentityRecipe E F a R) :
    LipschitzOnWith (1 / 2)
      (fun x => p.scale⁻¹ • p.chart (x, p.lens.upper x) - p.horizontal x)
      (Metric.closedBall (0 : E) 1) := p.upper_nearflat

theorem closedLens_image_subset_closedBall (p : StandardNearIdentityRecipe E F a R) :
    p.chart '' p.lens.closedLens ⊆ Metric.closedBall p.referenceCenter (R / 2) := by
  have h := p.lens.image_closedLens_subset_closedBall_of_nearIdentity
    p.chart p.localBase p.localNormal p.agrees p.scale_pos p.horizontal
    p.lower_nearflat p.upper_nearflat p.equator p.equator_norm
  have hs : 3 * p.scale = R / 2 := by dsimp [scale]; ring
  rw [hs] at h
  exact h

theorem support_subset_ball (p : StandardNearIdentityRecipe E F a R) :
    p.configuration.support ⊆ Metric.ball p.referenceCenter R := by
  have h := p.lens.configurationOfMap_support_subset_ball_of_nearIdentity
    p.chart p.localBase p.localNormal p.agrees p.scale_pos p.thickness_pos
    p.thickness_le_three_scale p.horizontal p.lower_nearflat p.upper_nearflat
    p.equator p.equator_norm
  have hs : 6 * p.scale = R := by dsimp [scale]; ring
  rw [hs] at h
  exact h

theorem isEmbedding_sphereMap [ProperSpace E] (p : StandardNearIdentityRecipe E F a R) :
    Topology.IsEmbedding p.sphereMap := p.lens.isEmbedding_pushforwardSphereMap p.chart

theorem image_lowerHemisphere (p : StandardNearIdentityRecipe E F a R) :
    p.sphereMap '' lowerHemisphere = p.lowerSheet :=
  p.lens.image_pushforwardSphereMap_lowerHemisphere p.chart

theorem image_upperHemisphere (p : StandardNearIdentityRecipe E F a R) :
    p.sphereMap '' upperHemisphere = p.upperSheet :=
  p.lens.image_pushforwardSphereMap_upperHemisphere p.chart

theorem range_sphereMap (p : StandardNearIdentityRecipe E F a R) :
    Set.range p.sphereMap = p.lowerSheet ∪ p.upperSheet :=
  p.lens.range_pushforwardSphereMap p.chart

theorem interior_eq_component (p : StandardNearIdentityRecipe E F a R) :
    p.interior = connectedComponentIn (Set.range p.sphereMap)ᶜ
      (p.chart ((0 : E), (p.lens.lower 0 + p.lens.upper 0) / 2)) :=
  p.lens.pushforwardInterior_eq_component_of_midpoint p.chart

theorem configuration_C (p : StandardNearIdentityRecipe E F a R) :
    p.configuration.C = p.interior \
      (Metric.thickening a p.lowerSheet ∪ Metric.thickening a p.upperSheet) := rfl

theorem configuration_C_eq_component (p : StandardNearIdentityRecipe E F a R) :
    p.configuration.C =
      connectedComponentIn (Set.range p.sphereMap)ᶜ
        (p.chart ((0 : E), (p.lens.lower 0 + p.lens.upper 0) / 2)) \
      (Metric.thickening a p.lowerSheet ∪ Metric.thickening a p.upperSheet) := by
  rw [p.configuration_C, p.interior_eq_component]

theorem configuration_input (p : StandardNearIdentityRecipe E F a R) :
    p.configuration.input = Metric.thickening a p.lowerSheet :=
  p.lens.configurationOfMap_input p.chart a

theorem configuration_discardedSide (p : StandardNearIdentityRecipe E F a R) :
    p.configuration.discardedSide = Metric.thickening a p.upperSheet :=
  p.lens.configurationOfMap_discardedSide p.chart a

theorem configuration_toGate_eq_graphBand (p : StandardNearIdentityRecipe E F a R) :
    p.configuration.toGate = Gate.replacement
      (p.chart '' TameGrowth.graphBand (Metric.closedBall 0 1) p.lens.lower p.lens.upper)
      (Metric.thickening a p.lowerSheet) (Metric.thickening a p.upperSheet) :=
  p.lens.pushforwardConfiguration_toGate_eq_graphBand p.chart p.thickness_pos

/-- Every physical region is already the region computed from the literal
local variable-normal chart; values outside the closed lens are irrelevant. -/
theorem configuration_eq_local (p : StandardNearIdentityRecipe E F a R) :
    p.configuration = p.lens.configurationOfMap
      (fun z => p.localBase z.1 + z.2 • p.localNormal z.1) a :=
  p.lens.pushforwardConfiguration_eq_local p.chart _ p.agrees a

theorem sphereMap_eq_local (p : StandardNearIdentityRecipe E F a R) :
    p.sphereMap =
      (fun z => p.localBase z.1 + z.2 • p.localNormal z.1) ∘
        graphSphereMap p.lens.lower p.lens.upper :=
  p.lens.pushforwardSphereMap_eq_local p.chart _ p.agrees

end StandardNearIdentityRecipe

/-- The standard nonlinear family uses literal sheet neighborhoods and the
actual complement component enclosed by an embedded graph sphere. -/
def standardNearIdentityConfigurations (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a R : ℝ) : Set (Configuration F) :=
  Set.range (fun p : StandardNearIdentityRecipe E F a R => p.configuration)

theorem standardNearIdentityConfigurations_support_bounded {a R : ℝ} {p : Configuration F}
    (hp : p ∈ standardNearIdentityConfigurations E F a R) :
    ∃ c : F, p.support ⊆ Metric.ball c R := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨q.referenceCenter, q.support_subset_ball⟩

end ExtendibilityPaper.Geometry.MicroRecipe
