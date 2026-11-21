import ExtendibilityPaper.Geometry.RoundBallCompletion
import ExtendibilityPaper.Geometry.WorkingCollarCircuit

/-!
# Round balls with a fixed smaller tame scale

The physical radius and the scale controlling curvature and the inward collar
are independent. Restricting a genuine collar gives the same round immersion
at any positive scale no larger than its radius. Its working completion and
nonnegative cuts retain their literal round-ball physical images.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

namespace ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R Q : ℝ}

/-- Restrict the actual collar chart and its actual smooth inverse. -/
def restrictScale (u : f.InnerNormalCollar normal R) (hQR : Q ≤ R) :
    f.InnerNormalCollar normal Q where
  chart := u.chart.restrOpen {p | collarParameter p < Q}
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const)
  source_eq := by
    rw [OpenPartialHomeomorph.restrOpen_source, u.source_eq]
    exact inter_eq_right.mpr (fun _ hp => lt_of_lt_of_le hp hQR)
  smooth := u.smooth.mono inter_subset_left
  smooth_symm := u.smooth_symm.mono inter_subset_left
  boundary_eq := u.boundary_eq
  normal_formula p hp := u.normal_formula p hp.1

@[simp] theorem restrictScale_chart_apply (u : f.InnerNormalCollar normal R)
    (hQR : Q ≤ R) (p : N × EuclideanHalfSpace 1) :
    (u.restrictScale hQR).chart p = u.chart p := rfl

@[simp] theorem restrictScale_chart_symm_apply (u : f.InnerNormalCollar normal R)
    (hQR : Q ≤ R) (x : M) :
    (u.restrictScale hQR).chart.symm x = u.chart.symm x := rfl

end ImmersedRegion.InnerNormalCollar

namespace TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R Q : ℝ}

/-- Keep the immersion and normal while decreasing the geometric control scale. -/
def restrictScale (p : Point b R) (hQ : 0 < Q) (hQR : Q ≤ R) : Point b Q where
  f := p.f
  boundary_eq := p.boundary_eq
  normal := p.normal
  positive := hQ
  curvature := p.curvature.mono hQR
  collar_exists := ⟨p.collar.restrictScale hQR⟩

@[simp] theorem restrictScale_completedMap (p : Point b R) (hQ : 0 < Q)
    (hQR : Q ≤ R) (a : ℝ) : (p.restrictScale hQ hQR).completedMap a = p.completedMap a := rfl

end TameParameterSpace.Point

namespace RoundBall

open WorkingCollar
variable (d : ℕ) [NeZero d]

/-- A ball of physical radius `S`, controlled at the fixed smaller scale `Q`. -/
def pointAtScale (center : Ambient d) (S Q : ℝ) (hQ : 0 < Q) (hQS : Q ≤ S) :
    TameParameterSpace.Point (boundary d) Q :=
  (point d center S (hQ.trans_le hQS)).restrictScale hQ hQS

@[simp] theorem pointAtScale_map (center : Ambient d) (S Q : ℝ)
    (hQ : 0 < Q) (hQS : Q ≤ S) :
    (pointAtScale d center S Q hQ hQS).f.map = physicalMap d center S := rfl

@[simp] theorem pointAtScale_normal (center : Ambient d) (S Q : ℝ)
    (hQ : 0 < Q) (hQS : Q ≤ S) (n : Boundary d) :
    (pointAtScale d center S Q hQ hQS).normal.map n = (n : Ambient d) := rfl

@[simp] theorem pointAtScale_completedMap (center : Ambient d) (S Q : ℝ)
    (hQ : 0 < Q) (hQS : Q ≤ S) (a : ℝ) :
    (pointAtScale d center S Q hQ hQS).completedMap a =
      completedPhysicalMap d center S (hQ.trans_le hQS) a := rfl

theorem pointAtScale_completedMap_injective (center : Ambient d) (S Q : ℝ)
    (hQ : 0 < Q) (hQS : Q ≤ S) (a : ℝ) :
    Function.Injective ((pointAtScale d center S Q hQ hQS).completedMap a) :=
  completedPhysicalMap_injective d center S (hQ.trans_le hQS) a

theorem pointAtScale_completedMap_range (center : Ambient d) (S Q : ℝ)
    (hQ : 0 < Q) (hQS : Q ≤ S) (a : ℝ) (ha : 0 ≤ a) :
    range ((pointAtScale d center S Q hQ hQS).completedMap a) =
      Metric.closedBall center (S+a) :=
  completedPhysicalMap_range d center S (hQ.trans_le hQS) a ha

/-- Nonnegative cuts are exactly inverse images of the concentric closed balls.
This statement uses the point's chosen genuine collar; no radial-choice
assumption on that choice is needed. -/
theorem pointAtScale_cutRegion_eq_preimage (center : Ambient d) (S Q : ℝ)
    (hQ : 0 < Q) (hQS : Q ≤ S) (a b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    cutRegion (pointAtScale d center S Q hQ hQS).collar a b t =
      (pointAtScale d center S Q hQ hQS).completedMap a ⁻¹'
        Metric.closedBall center (S+t) := by
  ext z
  rw [mem_cutRegion_iff _ a b hb ht]
  change -t ≤ z.val.2 ↔
    completedPhysicalMap d center S (hQ.trans_le hQS) a z ∈ Metric.closedBall center (S+t)
  rw [completion_height_eq_min d center S (hQ.trans_le hQS) a z,
    le_min_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro hz
    linarith [hz.1]
  · intro hz
    exact ⟨by linarith, by linarith⟩

/-- The cut's image includes the boundary sphere, including any spins on it. -/
theorem pointAtScale_cutRegion_physical_image (center : Ambient d) (S Q : ℝ)
    (hQ : 0 < Q) (hQS : Q ≤ S) (a b t : ℝ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hta : t ≤ a) :
    (pointAtScale d center S Q hQ hQS).completedMap a ''
        cutRegion (pointAtScale d center S Q hQ hQS).collar a b t =
      Metric.closedBall center (S+t) := by
  rw [pointAtScale_cutRegion_eq_preimage d center S Q hQ hQS a b t hb ht]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, hz, rfl⟩
    exact hz
  · intro y hy
    have hya : y ∈ Metric.closedBall center (S+a) :=
      Metric.closedBall_subset_closedBall (by linarith) hy
    rw [← pointAtScale_completedMap_range d center S Q hQ hQS a (ht.trans hta)] at hya
    obtain ⟨z, rfl⟩ := hya
    exact ⟨z, hy, rfl⟩

end RoundBall
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.restrictScale,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.restrictScale,
      ``ExtendibilityPaper.Geometry.RoundBall.pointAtScale,
      ``ExtendibilityPaper.Geometry.RoundBall.pointAtScale_completedMap_injective,
      ``ExtendibilityPaper.Geometry.RoundBall.pointAtScale_completedMap_range,
      ``ExtendibilityPaper.Geometry.RoundBall.pointAtScale_cutRegion_eq_preimage,
      ``ExtendibilityPaper.Geometry.RoundBall.pointAtScale_cutRegion_physical_image] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
