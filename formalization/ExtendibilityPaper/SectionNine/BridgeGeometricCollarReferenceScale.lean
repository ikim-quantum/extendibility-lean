import ExtendibilityPaper.SectionNine.BridgeGeometricCollarSectors
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! Changing the geometric control radius keeps all reference equations on
the same working completion when the original data buffer is available. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily ImmersedConstraints
universe u
variable {E P : Type*} [MetricSpace E] [ProperSpace E] [TopologicalSpace P] [CompactSpace P]
  {H : AmbientSpinSystem E} (s : Source H P) {U : Set E} (hU : Bornology.IsBounded U)
  (σ : H.RegionState U hU) {r R Q : ℝ}

private theorem finite_reference (center : E) (hrR : r≤R) (admit : ball center R⊆U) :
    (BallDataOn.ofFiniteState (R:=R) hU σ).reference r hrR center admit =
      (H.restriction isBounded_ball hU ((ball_subset_ball hrR).trans admit)).mapState σ :=
  H.restriction_trans _ _ _ _ _ σ

theorem buffered_consistency_scale (hr : 0<r) (hrQ : r≤Q) (hQR : Q≤R)
    (guard : ∀ z, ball (s.map z) R⊆U) (W : Set P) (ρ : s.RegionState W) :
    IsConsistentOn s (BallDataOn.ofFiniteState (R:=Q) hU σ) W r hrQ ρ ↔
    IsConsistentOn s (BallDataOn.ofFiniteState (R:=R) hU σ) W r (hrQ.trans hQR) ρ := by
  rw [isConsistentOn_iff_reference_equations,isConsistentOn_iff_reference_equations]
  constructor
  · intro h q
    let small : ReferenceQuery s U W Q r :=
      ⟨q.center,q.branch,q.patch_subset,(ball_subset_ball hQR).trans q.data_admitted⟩
    exact (h small).trans ((finite_reference hU σ small.center hrQ small.data_admitted).trans
      (finite_reference hU σ q.center (hrQ.trans hQR) q.data_admitted).symm)
  · intro h q
    let x : ball q.center r := ⟨q.center,mem_ball_self hr⟩
    have big : ball q.center R⊆U := by
      have hx := guard (q.branch.section x)
      rwa [q.branch.right_inverse] at hx
    let large : ReferenceQuery s U W R r := ⟨q.center,q.branch,q.patch_subset,big⟩
    exact (h large).trans ((finite_reference hU σ large.center (hrQ.trans hQR) big).trans
      (finite_reference hU σ q.center hrQ q.data_admitted).symm)

theorem buffered_convex_scale (hr : 0<r) (hrQ : r≤Q) (hQR : Q≤R)
    (guard : ∀ z, ball (s.map z) R⊆U) {V W : Set P} (vis : V⊆W) :
    informationConvexOn s (BallDataOn.ofFiniteState (R:=Q) hU σ) V W vis r hrQ =
      informationConvexOn s (BallDataOn.ofFiniteState (R:=R) hU σ) V W vis r (hrQ.trans hQR) := by
  ext ρ
  simp only [mem_informationConvexOn_iff,buffered_consistency_scale s hU σ hr hrQ hQR guard]

section
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} (p : Point b R) (H₀ : AmbientSpinSystem.{0,u} (Ambient d))

theorem restricted_host_source {a : ℝ} (ha : 0≤a) (haQ : a<Q) (hQ : 0<Q) (hQR : Q≤R) :
    workingSource H₀ (p.restrictScale hQ hQR) a ha haQ = workingSource H₀ p a ha (haQ.trans_le hQR) := rfl
end
end ExtendibilityPaper.SectionNine.GeometricCollar
