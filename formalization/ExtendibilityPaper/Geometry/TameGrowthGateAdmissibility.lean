import ExtendibilityPaper.Geometry.TameGrowthAdmissibleBall
import ExtendibilityPaper.Geometry.TameGrowthPointRecipe

/-!
# Entire source gates lie in actual admissible physical-ball branches

The physical support bound of a standard recipe puts every gate parameter
inside one inverse physical ball. The selected source placement therefore
puts the complete source gate inside the actual open embedded branch over
that ball. Both the equator and point-horizontal recipes are included.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open TameGrowth MicroRecipe

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N} {R : ℝ}

/-- A physical support ball contains every parameter used by the copied
source gate; its actual source branch therefore contains the entire gate. -/
theorem sourceGraphGate_support_subset_section (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (s : ℝ) (lower upper : normalHyperplane (normal.map y) → ℝ) (micro : ℝ)
    (q : normalHyperplane (normal.map y) × ℝ) (rho : ℝ)
    (hsupport : (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support ⊆
        ball (g.offsetCoordinateHomeomorph hc hR q) rho) :
    (g.sourceGraphGate hc hR s lower upper micro).support ⊆
      Set.range (g.sourceBallSection hc hR q rho) := by
  rw [g.sourceBallSection_range hc hR q rho]
  rintro p ⟨z,hz,rfl⟩
  exact ⟨z,hsupport hz,rfl⟩

/-- An explicit physical support ball, together with the quantitative chart
margins, supplies an open embedded right-inverse branch containing the gate. -/
theorem sourceGraphGate_admissible_ball (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (s : ℝ) (lower upper : normalHyperplane (normal.map y) → ℝ) (micro : ℝ)
    (q : normalHyperplane (normal.map y) × ℝ) (rho : ℝ) {height : ℝ}
    (hsupport : (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support ⊆
        ball (g.offsetCoordinateHomeomorph hc hR q) rho)
    (hq : dist q.1 (f.projectedBoundary normal y y) ≤ s) (ht : |q.2| ≤ height)
    (hsize : s+2*rho ≤ R/32) (hdepth : height+2*rho ≤ R/32) :
    IsOpenEmbedding (g.sourceBallSection hc hR q rho) ∧
      (∀ z, f.sourceOffsetMap normal (g.sourceBallSection hc hR q rho z) = z) ∧
      (g.sourceGraphGate hc hR s lower upper micro).support ⊆
        Set.range (g.sourceBallSection hc hR q rho) :=
  ⟨g.sourceBallSection_isOpenEmbedding hc hR hq hsize,
    g.sourceBallSection_rightInverse hc hR hq ht hsize hdepth,
    g.sourceGraphGate_support_subset_section hc hR s lower upper micro q rho hsupport⟩

section Equator

variable (g : f.LocalBoundaryGraph normal y (R/8))
variable (hc : f.CurvatureBound normal R) (hR : 0 < R)
variable {s micro : ℝ} (hs : 0 < s) (hsR : s ≤ R/32)
variable (hmicro : 0 < micro) (hmicros : micro ≤ 3*s)
variable (lower upper : normalHyperplane (normal.map y) → ℝ)
variable (hlower : LipschitzOnWith (1/48 : ℝ≥0) lower
  (closedBall (f.projectedBoundary normal y y) (R/32)))
variable (hupper : LipschitzOnWith (1/48 : ℝ≥0) upper
  (closedBall (f.projectedBoundary normal y y) (R/32)))
variable (hlheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |lower v| ≤ R/32)
variable (huheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |upper v| ≤ R/32)
variable (hboundary : ∀ v, dist v (f.projectedBoundary normal y y) = s → lower v = upper v)
variable (hinterior : ∀ v, dist v (f.projectedBoundary normal y y) < s → lower v < upper v)
variable (equator : normalHyperplane (normal.map y)) (hequator : ‖equator‖ = 1)

local notation "𝒫" => g.standardRecipe hc hR hs hsR hmicro hmicros lower upper
  hlower hupper hlheight huheight hboundary hinterior equator hequator
local notation "q" => (f.projectedBoundary normal y y+s • equator,
  lower (f.projectedBoundary normal y y+s • equator))

/-- The standard recipe's reference center has its explicit actual collar
parameters on the equator of the source graph disk. -/
theorem standardRecipe_referenceCenter_eq :
    (𝒫).referenceCenter = g.offsetCoordinateHomeomorph hc hR q := by
  change g.normalizedOffsetChart hc hR hs (equator,_) = _
  dsimp only [standardRecipe]
  rw [GraphLens.ofLocalDisk_lower_on_disk _ _ _ _ _ _ _ _ _ equator hequator.le,
    g.normalizedOffsetChart_apply hc hR hs]
  simp only [GraphLens.rescaledHeight, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

include hs hsR hmicro hmicros hlower hupper hlheight huheight hboundary hinterior hequator in
/-- The original physical gate support lies in the actual recipe ball. -/
theorem standardRecipe_physical_support_subset_ball :
    (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support ⊆
        ball (g.offsetCoordinateHomeomorph hc hR q) (6*s) := by
  rw [← g.standardRecipe_configuration_toGate hc hR hs hsR hmicro hmicros lower upper
    hlower hupper hlheight huheight hboundary hinterior equator hequator]
  change (𝒫).configuration.support ⊆ _
  rw [← g.standardRecipe_referenceCenter_eq hc hR hs hsR hmicro hmicros lower upper
    hlower hupper hlheight huheight hboundary hinterior equator hequator]
  exact (𝒫).support_subset_ball

include hs hsR hmicro hmicros hlower hupper hlheight huheight hboundary hinterior hequator in
/-- Every source gate from an actual equator recipe lies in an open embedded
physical-ball branch, with the original offset map as exact right inverse. -/
theorem standardRecipe_admissible_ball {height : ℝ}
    (hrefheight : |lower (f.projectedBoundary normal y y+s • equator)| ≤ height)
    (hsize : s+2*(6*s) ≤ R/32) (hdepth : height+2*(6*s) ≤ R/32) :
    IsOpenEmbedding (g.sourceBallSection hc hR q (6*s)) ∧
      (∀ z, f.sourceOffsetMap normal (g.sourceBallSection hc hR q (6*s) z) = z) ∧
      (g.sourceGraphGate hc hR s lower upper micro).support ⊆
        Set.range (g.sourceBallSection hc hR q (6*s)) := by
  apply g.sourceGraphGate_admissible_ball hc hR s lower upper micro q (6*s)
    (g.standardRecipe_physical_support_subset_ball hc hR hs hsR hmicro hmicros lower upper
      hlower hupper hlheight huheight hboundary hinterior equator hequator)
    _ hrefheight hsize hdepth
  change dist (f.projectedBoundary normal y y+s • equator) (f.projectedBoundary normal y y) ≤ s
  rw [GraphLens.dist_affine_scale_base _ _ _ hs.le, hequator, mul_one]

end Equator

section Point

variable [Subsingleton (normalHyperplane (normal.map y))]
variable (g : f.LocalBoundaryGraph normal y (R/8))
variable (hc : f.CurvatureBound normal R) (hR : 0 < R)
variable {s micro : ℝ} (hs : 0 < s) (hsR : s ≤ R/32)
variable (hmicro : 0 < micro)
variable (lower upper : normalHyperplane (normal.map y) → ℝ)
variable (hlheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |lower v| ≤ R/32)
variable (huheight : ∀ v ∈ closedBall (f.projectedBoundary normal y y) (R/32), |upper v| ≤ R/32)
variable (hgap : 0 < upper (f.projectedBoundary normal y y) - lower (f.projectedBoundary normal y y))
variable (hgapEnclosed : upper (f.projectedBoundary normal y y) -
  lower (f.projectedBoundary normal y y) + micro ≤ 6*s)

local notation "𝒫" => g.pointRecipe hc hR hs hsR hmicro lower upper hlheight huheight hgap hgapEnclosed
local notation "q" => (f.projectedBoundary normal y y,lower (f.projectedBoundary normal y y))

/-- The point recipe's lower endpoint has the original basepoint and lower
height as its actual collar parameters. -/
theorem pointRecipe_lowerEndpoint_eq :
    (𝒫).lowerEndpoint = g.offsetCoordinateHomeomorph hc hR q := by
  change g.normalizedOffsetChart hc hR hs (0,_) = _
  dsimp only [pointRecipe]
  rw [GraphLens.ofPointDisk_lower_on_disk _ _ _ _ _ _ 0 (by simp),
    g.normalizedOffsetChart_apply hc hR hs]
  simp only [GraphLens.rescaledHeight, smul_zero, add_zero, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

include hs hsR hmicro hlheight huheight hgap hgapEnclosed in
theorem pointRecipe_physical_support_subset_ball :
    (physicalGraphGate (g.offsetCoordinateHomeomorph hc hR)
      (closedBall (f.projectedBoundary normal y y) s) lower upper micro).support ⊆
        ball (g.offsetCoordinateHomeomorph hc hR q) (6*s) := by
  rw [← g.pointRecipe_configuration_toGate hc hR hs hsR hmicro lower upper
    hlheight huheight hgap hgapEnclosed]
  change (𝒫).configuration.support ⊆ _
  rw [← g.pointRecipe_lowerEndpoint_eq hc hR hs hsR hmicro lower upper
    hlheight huheight hgap hgapEnclosed]
  exact (𝒫).support_subset_ball

include hs hsR hmicro hlheight huheight hgap hgapEnclosed in
/-- The point-horizontal case has the same actual ball branch, with its
proved endpoint-gap support bound replacing the equator argument. -/
theorem pointRecipe_admissible_ball {height : ℝ}
    (hrefheight : |lower (f.projectedBoundary normal y y)| ≤ height)
    (hsize : s+2*(6*s) ≤ R/32) (hdepth : height+2*(6*s) ≤ R/32) :
    IsOpenEmbedding (g.sourceBallSection hc hR q (6*s)) ∧
      (∀ z, f.sourceOffsetMap normal (g.sourceBallSection hc hR q (6*s) z) = z) ∧
      (g.sourceGraphGate hc hR s lower upper micro).support ⊆
        Set.range (g.sourceBallSection hc hR q (6*s)) := by
  apply g.sourceGraphGate_admissible_ball hc hR s lower upper micro q (6*s)
    (g.pointRecipe_physical_support_subset_ball hc hR hs hsR hmicro lower upper
      hlheight huheight hgap hgapEnclosed)
    _ hrefheight hsize hdepth
  change dist (f.projectedBoundary normal y y) (f.projectedBoundary normal y y) ≤ s
  simpa only [dist_self] using hs.le

end Point

end ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_support_subset_section,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.sourceGraphGate_admissible_ball,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.standardRecipe_admissible_ball,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.pointRecipe_admissible_ball] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
