import ExtendibilityPaper.Geometry.TameParameterSpace
import ExtendibilityPaper.Geometry.WorkingCollar
import Mathlib.Topology.ContinuousMap.Compact

/-! # Continuity of the actual completed physical map
The source completion uses the fixed boundary parametrization. Its physical
map uses only the immersion and normal, never a chosen collar chart.
-/
noncomputable section
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

def completedMap (p : Point b R) (a : ℝ) : WorkingCollar.Completion b a → Ambient d :=
  p.boundary_eq ▸ WorkingCollar.extendedMap p.f p.normal a

@[simp] theorem completedMap_original (p : Point b R) (a : ℝ) (x : M) :
    p.completedMap a (WorkingCollar.original b a x) = p.f.map x := by
  rcases p with ⟨f,h,n,hr,hk,hc⟩
  cases h
  exact WorkingCollar.extendedMap_original f n a x

@[simp] theorem completedMap_outer (p : Point b R) (a : ℝ) (x : N × Set.Icc (-a) 0) :
    p.completedMap a (WorkingCollar.outer b a x) =
      p.f.map (b.inclusion x.1) - x.2.val • p.normal.map x.1 := by
  rcases p with ⟨f,h,n,hr,hk,hc⟩
  cases h
  exact WorkingCollar.extendedMap_outer f n a x

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

theorem continuous_completedMap (p : Point b R) (a : ℝ) : Continuous (p.completedMap a) := by
  rcases p with ⟨f,h,n,hr,hk,hc⟩
  cases h
  exact WorkingCollar.continuous_extendedMap f n a

def completedContinuous (p : Point b R) (a : ℝ) : C(WorkingCollar.Completion b a, Ambient d) :=
  ⟨p.completedMap a, p.continuous_completedMap a⟩

variable [CompactSpace N]

omit [IsManifold (𝓡∂ d) ∞ M] [T2Space M] in
theorem completedMap_dist_le (p q : Point b R) {a : ℝ} (ha : 0 ≤ a)
    (z : WorkingCollar.Completion b a) :
    dist (p.completedMap a z) (q.completedMap a z) ≤
      dist p.mapContinuous q.mapContinuous + a * dist p.normalContinuous q.normalContinuous := by
  obtain ⟨z, rfl⟩ := WorkingCollar.cover_surjective b a z
  cases z with
  | inl x =>
    simp only [WorkingCollar.cover, Sum.elim_inl, completedMap_original]
    exact (ContinuousMap.dist_apply_le_dist (f := p.mapContinuous) (g := q.mapContinuous) x).trans
      (le_add_of_nonneg_right (mul_nonneg ha dist_nonneg))
  | inr x =>
    simp only [WorkingCollar.cover, Sum.elim_inr, completedMap_outer]
    calc
      _ ≤ dist (p.f.map (b.inclusion x.1)) (q.f.map (b.inclusion x.1)) +
          dist (x.2.val • p.normal.map x.1) (x.2.val • q.normal.map x.1) := dist_sub_sub_le _ _ _ _
      _ = dist (p.f.map (b.inclusion x.1)) (q.f.map (b.inclusion x.1)) +
          |x.2.val| * dist (p.normal.map x.1) (q.normal.map x.1) := by rw [dist_smul₀, Real.norm_eq_abs]
      _ ≤ dist p.mapContinuous q.mapContinuous + a * dist p.normalContinuous q.normalContinuous := by
        apply add_le_add (ContinuousMap.dist_apply_le_dist (f := p.mapContinuous) (g := q.mapContinuous) _)
        apply mul_le_mul
        · rw [abs_of_nonpos x.2.property.2]
          linarith [x.2.property.1]
        · exact ContinuousMap.dist_apply_le_dist (f := p.normalContinuous) (g := q.normalContinuous) _
        · exact dist_nonneg
        · exact ha

theorem completedContinuous_dist_le (p q : Point b R) {a : ℝ} (ha : 0 ≤ a) :
    dist (p.completedContinuous a) (q.completedContinuous a) ≤
      dist p.mapContinuous q.mapContinuous + a * dist p.normalContinuous q.normalContinuous :=
  (ContinuousMap.dist_le (add_nonneg dist_nonneg (mul_nonneg ha dist_nonneg))).mpr
    (p.completedMap_dist_le q ha)

variable [IsManifold (𝓡 (d - 1)) ∞ N]

omit [CompactSpace N] in
theorem continuous_completedContinuous {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun p : Point b R => p.completedContinuous a) := by
  let : CompactSpace N := b.compactSpace
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hf : Continuous (fun q : Point b R => dist q.mapContinuous p.mapContinuous) :=
    continuous_mapContinuous.dist continuous_const
  have hn : Continuous (fun q : Point b R => dist q.normalContinuous p.normalContinuous) :=
    continuous_normalContinuous.dist continuous_const
  have hlim : Filter.Tendsto
      (fun q : Point b R => dist q.mapContinuous p.mapContinuous +
        a * dist q.normalContinuous p.normalContinuous) (𝓝 p) (𝓝 0) := by
    have hh : Continuous (fun q : Point b R => dist q.mapContinuous p.mapContinuous +
        a * dist q.normalContinuous p.normalContinuous) := hf.add (continuous_const.mul hn)
    simpa only [dist_self, mul_zero, add_zero] using (hh.tendsto p)
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => q.completedContinuous_dist_le p ha) hlim

omit [CompactSpace N] in
theorem continuous_completedMap_joint {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun z : Point b R × WorkingCollar.Completion b a =>
      z.1.completedMap a z.2) :=
  continuous_eval.comp ((continuous_completedContinuous ha).prodMap continuous_id)

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_dist_le,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_completedContinuous,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_completedMap_joint] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
