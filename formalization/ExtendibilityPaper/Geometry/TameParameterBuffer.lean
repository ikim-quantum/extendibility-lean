import ExtendibilityPaper.Geometry.WorkingCollarRestriction
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Physical data buffers on the whole working completion

The buffer includes every attached source point, even when the physical
immersion overlaps itself. Compact families have one finite physical guard,
chosen using geometry alone and before any spin system or quantum state.
The buffered parameter space has the subspace topology; no openness of an
exact-radius buffer condition is asserted.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

namespace Point

/-- Every original-radius data ball around the entire completed source is
admitted. This condition does not merely concern visible spins. -/
def HasDataBuffer (p : Point b R) (U : Set (Ambient d)) (a : ℝ) : Prop :=
  ∀ z : WorkingCollar.Completion b a, Metric.ball (p.completedMap a z) R ⊆ U

theorem HasDataBuffer.mono {p : Point b R} {U V : Set (Ambient d)} {a : ℝ}
    (h : p.HasDataBuffer U a) (hUV : U ⊆ V) : p.HasDataBuffer V a :=
  fun z => (h z).trans hUV

theorem hasDataBuffer_univ (p : Point b R) (a : ℝ) : p.HasDataBuffer univ a :=
  fun _ => subset_univ _

theorem HasDataBuffer.restrict {p : Point b R} {U : Set (Ambient d)} {a c : ℝ}
    (h : p.HasDataBuffer U c) (hac : a ≤ c) : p.HasDataBuffer U a := by
  intro z
  simpa only [completedMap_inclusion] using h (WorkingCollar.inclusion hac z)

theorem HasDataBuffer.range_subset {p : Point b R} {U : Set (Ambient d)} {a : ℝ}
    (h : p.HasDataBuffer U a) : range (p.completedMap a) ⊆ U := by
  rintro _ ⟨z, rfl⟩
  exact h z (Metric.mem_ball_self p.positive)

theorem HasDataBuffer.original {p : Point b R} {U : Set (Ambient d)} {a : ℝ}
    (h : p.HasDataBuffer U a) (x : M) : Metric.ball (p.f.map x) R ⊆ U := by
  simpa only [completedMap_original] using h (WorkingCollar.original b a x)

theorem HasDataBuffer.outer {p : Point b R} {U : Set (Ambient d)} {a : ℝ}
    (h : p.HasDataBuffer U a) (x : N × Icc (-a) 0) :
    Metric.ball (p.f.map (b.inclusion x.1) - x.2.val • p.normal.map x.1) R ⊆ U := by
  simpa only [completedMap_outer] using h (WorkingCollar.outer b a x)

/-- Uniform displacement consumes only the explicitly supplied radial margin. -/
theorem hasDataBuffer_of_close {p q : Point b R} {U : Set (Ambient d)} {a δ : ℝ}
    (hbuffer : ∀ z : WorkingCollar.Completion b a,
      Metric.ball (p.completedMap a z) (R + δ) ⊆ U)
    (hclose : ∀ z, dist (q.completedMap a z) (p.completedMap a z) ≤ δ) :
    q.HasDataBuffer U a := by
  intro z y hy
  apply hbuffer z
  exact lt_of_le_of_lt (dist_triangle y (q.completedMap a z) (p.completedMap a z))
    (add_lt_add_of_lt_of_le hy (hclose z))

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]

/-- A strictly wider supplied buffer persists on a genuine neighborhood
of the immersion. The radial margin is explicit. -/
theorem exists_open_dataBuffer_of_margin (p : Point b R) {U : Set (Ambient d)}
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hbuffer : ∀ z : WorkingCollar.Completion b a,
      Metric.ball (p.completedMap a z) (R + δ) ⊆ U) :
    ∃ V : Set (Point b R), IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, q.HasDataBuffer U a := by
  let V := (fun q : Point b R => q.completedContinuous a) ⁻¹'
    Metric.ball (p.completedContinuous a) δ
  refine ⟨V, Metric.isOpen_ball.preimage (continuous_completedContinuous ha), ?_, ?_⟩
  · exact Metric.mem_ball_self hδ
  · intro q hq
    apply hasDataBuffer_of_close hbuffer
    intro z
    exact (ContinuousMap.dist_apply_le_dist
      (f := q.completedContinuous a) (g := p.completedContinuous a) z).trans hq.le

/-- One finite guard contains all original-radius balls for a compact
continuous family. Its construction has no quantum input. -/
theorem exists_uniform_dataGuard {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (f : P → Point b R) (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) :
    ∃ G > 0, ∀ p, (f p).HasDataBuffer (Metric.closedBall 0 G) a := by
  have hc : Continuous (fun z : P × WorkingCollar.Completion b a =>
      (f z.1).completedMap a z.2) :=
    (continuous_completedMap_joint ha).comp (hf.prodMap continuous_id)
  obtain ⟨L, hL, hbound⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
  refine ⟨L + |R| + 1, by positivity, ?_⟩
  intro p z y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz : ‖(f p).completedMap a z‖ ≤ L := hbound _ ⟨(p, z), rfl⟩
  have htri := dist_triangle y ((f p).completedMap a z) 0
  simp only [dist_zero_right] at htri
  have hy' : dist y ((f p).completedMap a z) < R := hy
  linarith [le_abs_self R]

end Point

/-- The exact finite-domain parameter space. Its topology is inherited
from the genuine C¹ topology of tame immersions. -/
abbrev BufferedPoint (b : SmoothBoundary d M N) (R a : ℝ) (U : Set (Ambient d)) :=
  {p : Point b R // p.HasDataBuffer U a}

end ExtendibilityPaper.Geometry.TameParameterSpace

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.hasDataBuffer_of_close,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_dataBuffer_of_margin,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_uniform_dataGuard] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
