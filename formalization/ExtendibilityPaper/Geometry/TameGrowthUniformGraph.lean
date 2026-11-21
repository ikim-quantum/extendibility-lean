import ExtendibilityPaper.Geometry.TameGrowthStraightContinuation
import ExtendibilityPaper.Geometry.TameGrowthPathLifting
import ExtendibilityPaper.Geometry.TameGrowthRadialSection
import ExtendibilityPaper.Geometry.TameGrowthGraphRegularity

/-!
# Uniform graph neighborhoods from curvature and compactness

Short radial paths in the tangent hyperplane admit source lifts by the
proved continuation criterion. Their endpoints assemble into an actual
open embedded graph over the radius-`R/8` ball. Thus the graph radius is
uniform in the immersed region and is derived from curvature, rather than
assumed as part of a local-chart package.
-/

noncomputable section
open Set Filter Topology unitInterval
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]

/-- Curvature and compactness produce a full lift of every unit-speed
straight path of duration at most `R/8`. -/
theorem CurvatureBound.exists_short_straight_capLift
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (hT : 0 ≤ T) (hTR : T ≤ R / 8) (y : N)
    (w : normalHyperplane (normal.map y)) (hw : ‖w‖ ≤ 1) :
    ∃ γ : ℝ → normalCap normal y,
      IsInitialPathLift (f.capProjection normal y)
        (fun t ↦ f.projectedBoundary normal y y + t • w)
        (normalCapBasepoint normal y) T γ := by
  apply exists_initialPathLift_of_endpoint (f.capProjection_isLocalHomeomorph normal y)
    hT (by fun_prop) (by simp)
  intro t ht γ hγ hproj hzero
  exact hcurvature.straightCapPath_exists_endpoint hR ht.1 (ht.2.trans hTR)
    y w hw hγ hzero hproj

omit [CompactSpace N] [T2Space N] in
/-- Every continuous short straight lift through the initial point stays
in the quarter cap, including its final endpoint. -/
theorem CurvatureBound.straight_capLift_normalVariation
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R T : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R)
    (hT : 0 < T) (hTR : T ≤ R / 8) (y : N)
    (w : normalHyperplane (normal.map y)) (hw : ‖w‖ ≤ 1)
    {γ : ℝ → normalCap normal y}
    (hγ : IsInitialPathLift (f.capProjection normal y)
      (fun t ↦ f.projectedBoundary normal y y + t • w)
      (normalCapBasepoint normal y) T γ) :
    ∀ t ∈ Icc 0 T, ‖normal.map (γ t).val - normal.map y‖ ≤ (1 : ℝ)/4 := by
  let curve : ℝ → N := fun t ↦ (γ t).val
  have hzero : curve 0 = y := congrArg Subtype.val hγ.2.2
  obtain ⟨hder, hspeed⟩ := f.affineProjectedLift_derivative_data normal y
    (curve := curve) (f.projectedBoundary normal y y) w
    (continuous_subtype_val.comp_continuousOn hγ.1)
    (fun t _ ↦ (γ t).property) hγ.2.1 (uniqueDiffOn_Icc hT) hw
  have hspeed' : ∀ t ∈ Ico 0 T,
      ‖f.projectedBoundaryDerivative normal (curve 0) (curve t)
        (projectedLiftDerivative curve (Icc 0 T) t 1)‖ ≤ 1 := by
    intro t ht
    rw [hzero]
    exact hspeed t (Ico_subset_Icc_self ht)
  simpa only [hzero] using hcurvature.projectedPath_normalVariation hR hTR hder hspeed'

/-- Rescaling the proved short lifts gives radial lifts on the unit time
interval for every endpoint in the uniform tangent ball. -/
theorem CurvatureBound.exists_uniform_radial_lift
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N)
    (v : Metric.ball (f.projectedBoundary normal y y) (R/8)) :
    ∃ Γ : C(I, normalCap normal y),
      Γ 0 = normalCapBasepoint normal y ∧
      (∀ t : I, f.capProjection normal y (Γ t) =
        f.projectedBoundary normal y y + (t : ℝ) • ((v : normalHyperplane (normal.map y)) -
          f.projectedBoundary normal y y)) ∧
      ‖normal.map (Γ 1).val - normal.map y‖ ≤ (1 : ℝ)/4 := by
  let τ := R / 8
  have hτ : 0 < τ := div_pos hR (by norm_num)
  let w := τ⁻¹ • ((v : normalHyperplane (normal.map y)) - f.projectedBoundary normal y y)
  have hw : ‖w‖ ≤ 1 := by
    have hv : ‖(v : normalHyperplane (normal.map y)) - f.projectedBoundary normal y y‖ ≤ τ :=
      (Metric.mem_ball.mp v.property).le
    change ‖τ⁻¹ • _‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
    calc
      _ ≤ τ⁻¹ * τ := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hτ.le)
      _ = 1 := inv_mul_cancel₀ hτ.ne'
  obtain ⟨γ, hγ⟩ := hcurvature.exists_short_straight_capLift hR hτ.le le_rfl y w hw
  have htime : ∀ t : I, τ * (t : ℝ) ∈ Icc 0 τ := by
    intro t
    exact ⟨mul_nonneg hτ.le t.property.1, (mul_le_mul_of_nonneg_left t.property.2 hτ.le).trans_eq (mul_one τ)⟩
  let Γ : C(I, normalCap normal y) :=
    ⟨fun t ↦ γ (τ * (t : ℝ)), hγ.1.comp_continuous (by fun_prop) htime⟩
  refine ⟨Γ, ?_, ?_, ?_⟩
  · simpa [Γ] using hγ.2.2
  · intro t
    have hp := hγ.2.1 (htime t)
    change f.capProjection normal y (Γ t) = f.projectedBoundary normal y y + (τ * (t : ℝ)) • w at hp
    rw [show (τ * (t : ℝ)) • w = (t : ℝ) •
        ((v : normalHyperplane (normal.map y)) - f.projectedBoundary normal y y) by
      dsimp only [w]
      rw [smul_smul, mul_comm τ (t : ℝ), mul_inv_cancel_right₀ hτ.ne']] at hp
    exact hp
  · have hn := hcurvature.straight_capLift_normalVariation hR hτ le_rfl y w hw hγ τ
      ⟨hτ.le, le_rfl⟩
    simpa [Γ] using hn

/-- A genuine uniform graph section into the open cap. Its points satisfy
the improved quarter-cap estimate established along the radial lifts. -/
theorem CurvatureBound.exists_uniform_cap_section
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N) :
    ∃ F : C(Metric.ball (f.projectedBoundary normal y y) (R/8), normalCap normal y),
      (∀ v, f.capProjection normal y (F v) = (v : normalHyperplane (normal.map y))) ∧
      F ⟨f.projectedBoundary normal y y, by simpa using (div_pos hR (by norm_num : (0:ℝ)<8))⟩ =
        normalCapBasepoint normal y ∧
      IsOpenEmbedding F ∧
      ∀ v, ‖normal.map (F v).val - normal.map y‖ ≤ (1 : ℝ)/4 := by
  apply exists_radial_section_with_property (f.capProjection normal y)
    (f.capProjection_isLocalHomeomorph normal y) (normalCapBasepoint normal y)
    (fun x ↦ ‖normal.map x.val - normal.map y‖ ≤ (1 : ℝ)/4)
    (div_pos hR (by norm_num))
  exact hcurvature.exists_uniform_radial_lift hR y

/-- Uniform graph neighborhoods in the actual boundary source, rather than
in the possibly self-intersecting ambient image. This derives the radius
`R/8`, the graph identity, the open embedding, and the normal estimate from
curvature and compactness alone. -/
theorem CurvatureBound.exists_uniform_source_graph
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N) :
    ∃ F : C(Metric.ball (f.projectedBoundary normal y y) (R/8), N),
      (∀ v, f.projectedBoundary normal y (F v) = (v : normalHyperplane (normal.map y))) ∧
      F ⟨f.projectedBoundary normal y y, by simpa using (div_pos hR (by norm_num : (0:ℝ)<8))⟩ = y ∧
      IsOpenEmbedding F ∧
      ∀ v, ‖normal.map (F v) - normal.map y‖ ≤ (1 : ℝ)/4 := by
  obtain ⟨F, hp, hc, he, hn⟩ := hcurvature.exists_uniform_cap_section hR y
  refine ⟨⟨fun v ↦ (F v).val, continuous_subtype_val.comp F.continuous⟩, hp, ?_, ?_, hn⟩
  · exact congrArg Subtype.val hc
  · exact (normalCap_isOpenEmbedding normal y).comp he

/-- The graph data produced below. Existence is proved from curvature in
`CurvatureBound.exists_uniform_boundaryGraph`; this package is its output. -/
structure LocalBoundaryGraph (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (y : N) (r : ℝ) where
  map : normalHyperplane (normal.map y) → N
  basepoint : map (f.projectedBoundary normal y y) = y
  smooth : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ map
    (Metric.ball (f.projectedBoundary normal y y) r)
  projection : ∀ v ∈ Metric.ball (f.projectedBoundary normal y y) r,
    f.projectedBoundary normal y (map v) = v
  normal_variation : ∀ v ∈ Metric.ball (f.projectedBoundary normal y y) r,
    ‖normal.map (map v) - normal.map y‖ ≤ (1 : ℝ)/4
  height_lipschitz : LipschitzOnWith (1/3 : ℝ≥0) (f.graphHeight normal y map)
    (Metric.ball (f.projectedBoundary normal y y) r)
  open_embedding : IsOpenEmbedding
    ((Metric.ball (f.projectedBoundary normal y y) r).domRestrict map)

/-- A uniform smooth graph with height slope at most one third, constructed
from the actual immersed boundary and the curvature bound. -/
theorem CurvatureBound.exists_uniform_boundaryGraph
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N) :
    Nonempty (f.LocalBoundaryGraph normal y (R/8)) := by
  obtain ⟨F, hp, hc, he, hn⟩ := hcurvature.exists_uniform_source_graph hR y
  obtain ⟨g, hbase, _, _, hsmooth, _, hproj, hnormal, hslope, hopen⟩ :=
    f.exists_smooth_graph_of_open_section normal y (div_pos hR (by norm_num)) F hp hc hn he
  exact ⟨⟨g, hbase, hsmooth, hproj, hnormal, hslope, hopen⟩⟩

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_short_straight_capLift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_uniform_radial_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_uniform_source_graph,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_uniform_boundaryGraph] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
