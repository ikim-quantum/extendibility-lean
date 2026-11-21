import ExtendibilityPaper.Geometry.WorkingCollarInwardSmooth
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalOuter

/-! The physical signed graph has a fixed smooth inward branch and a varying
normal-offset outward branch. At depth zero the two values agree literally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R r : ℝ} {n : N}
variable (p : Point b R) (u : p.f.InnerNormalCollar p.normal R)
variable (g : p.f.LocalBoundaryGraph p.normal n r)

def signedGraphMap (q : Point b R) (z : normalHyperplane (p.normal.map n) × ℝ) : Ambient d :=
  if z.2 ≤ 0 then q.f.map (p.f.boundary.inclusion (g.map z.1)) - z.2 • q.normal.map (g.map z.1)
  else q.f.map (inwardGraph u g z)

theorem signedGraphMap_of_nonpos (q : Point b R)
    (z : normalHyperplane (p.normal.map n) × ℝ) (hz : z.2 ≤ 0) :
    signedGraphMap p u g q z =
      q.f.map (p.f.boundary.inclusion (g.map z.1)) - z.2 • q.normal.map (g.map z.1) := by
  simp only [signedGraphMap, ite_eq_left hz]

theorem signedGraphMap_of_nonneg (q : Point b R)
    (z : normalHyperplane (p.normal.map n) × ℝ) (hz : 0 ≤ z.2) :
    signedGraphMap p u g q z = q.f.map (inwardGraph u g z) := by
  by_cases ht : z.2 ≤ 0
  · have he : z.2 = 0 := le_antisymm ht hz
    simp only [signedGraphMap, he, zero_smul, sub_zero,
      inwardGraph, inwardHalf_eq_zero (le_refl 0), u.boundary_eq, ite_self]
  · exact ite_eq_right ht

theorem signedGraphMap_hasFDerivWithinAt_inward (q : Point b R)
    {z : normalHyperplane (p.normal.map n) × ℝ}
    (hz : z ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R) :
    HasFDerivWithinAt (signedGraphMap p u g q)
      (inwardDerivative q.f u g z)
      (Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R) z := by
  exact (hasFDerivWithinAt_map_inwardGraph q.f u g hz).congr
    (fun y hy => signedGraphMap_of_nonneg p u g q y hy.2.1)
    (signedGraphMap_of_nonneg p u g q z hz.2.1)

private theorem inward_side :
    (Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio R) ∩
      {z : normalHyperplane (p.normal.map n) × ℝ | 0 ≤ z.2} =
      Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R := by
  ext z
  simp only [mem_inter_iff, mem_prod, mem_Iio, mem_ofPred_eq, mem_Ico]
  tauto

theorem inwardDerivative_eq_outerGraphDerivative
    {z : normalHyperplane (p.normal.map n) × ℝ}
    (hz : z ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R) :
    inwardDerivative p.f u g z = p.outerGraphDerivative g (p,z) := by
  have he : EqOn (fun z => p.f.map (inwardGraph u g z)) (p.outerGraph g p)
      (Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R) :=
    fun z hz => map_inwardGraph u g z hz.2
  exact ((Metric.isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Ico 0 R)) z hz).eq
    (hasFDerivWithinAt_map_inwardGraph p.f u g hz)
    ((p.hasFDerivAt_outerGraph g p hz.1).hasFDerivWithinAt.congr he (he hz))

/-- Uniform injectivity of the actual piecewise signed physical map follows
from its common invertible derivative at the seam. Both one-sided derivatives
and their parameter continuity are proved from the immersion family. -/
theorem exists_uniform_signedGraph_injOn_of_baseEquiv (hr : 0 < r)
    (e : (normalHyperplane (p.normal.map n) × ℝ) ≃L[ℝ] Ambient d)
    (he : p.outerGraphDerivative g (p, (p.f.projectedBoundary p.normal n n, 0)) =
      e.toContinuousLinearMap) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p,
      InjOn (signedGraphMap p u g q)
        ((Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio R) ∩
          Metric.ball (p.f.projectedBoundary p.normal n n, 0) δ) := by
  let s := Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio R
  let x : normalHyperplane (p.normal.map n) × ℝ := (p.f.projectedBoundary p.normal n n, 0)
  let Dp := fun qz : Point b R × (normalHyperplane (p.normal.map n) × ℝ) =>
    inwardDerivative qz.1.f u g qz.2
  have hx : x ∈ Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R :=
    ⟨Metric.mem_ball_self hr, le_rfl, p.positive⟩
  have hsp : s ∩ {z | 0 ≤ z.2} =
      Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Ico 0 R := inward_side p
  have hsm : Convex ℝ (s ∩ {z | z.2 ≤ 0}) :=
    ((convex_ball _ _).prod (convex_Iio R)).inter
      ((convex_Iic (0 : ℝ)).linear_preimage (LinearMap.snd ℝ _ _))
  have hdp : ContinuousWithinAt Dp (univ ×ˢ (s ∩ {z | 0 ≤ z.2})) (p,x) := by
    rw [hsp]
    exact continuousWithinAt_inwardDerivative (fun q : Point b R => q.f)
      Point.continuous_differential_eval u g p hx
  apply exists_uniform_injOn_of_two_sided_derivative (signedGraphMap p u g)
    (p.outerGraphDerivative g) Dp Prod.snd continuous_snd
    ((convex_ball _ _).prod (convex_Iio R)) hsm
    (by rw [hsp]; exact (convex_ball _ _).prod (convex_Ico 0 R))
    (p.continuousAt_outerGraphDerivative g hx.1).continuousWithinAt hdp
    ?_ ?_ e he ?_
  · filter_upwards [self_mem_nhdsWithin] with qz hqz
    exact ((p.hasFDerivAt_outerGraph g qz.1 hqz.2.1.1).hasFDerivWithinAt).congr
      (fun y hy => signedGraphMap_of_nonpos p u g qz.1 y hy.2)
      (signedGraphMap_of_nonpos p u g qz.1 qz.2 hqz.2.2)
  · rw [hsp]
    filter_upwards [self_mem_nhdsWithin] with qz hqz
    exact signedGraphMap_hasFDerivWithinAt_inward p u g qz.1 hqz.2
  · exact (inwardDerivative_eq_outerGraphDerivative p u g hx).trans he


/-- Nearby tame immersions are uniformly injective on an actual signed
boundary-graph neighborhood of the seam. The base derivative is invertible
by the proved graph projection and curvature/normal algebra. -/
theorem exists_uniform_signedGraph_injOn (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p,
      InjOn (signedGraphMap p u g q)
        ((Metric.ball (p.f.projectedBoundary p.normal n n) r ×ˢ Iio R) ∩
          Metric.ball (p.f.projectedBoundary p.normal n n, 0) δ) := by
  let x : normalHyperplane (p.normal.map n) × ℝ := (p.f.projectedBoundary p.normal n n, 0)
  let A := p.outerGraphDerivative g (p,x)
  have hA : Function.Injective A := p.outerGraphDerivative_injective g
    (Metric.mem_ball_self hr) (by simpa [x] using p.positive)
  have hd : Module.finrank ℝ (normalHyperplane (p.normal.map n) × ℝ) =
      Module.finrank ℝ (Ambient d) :=
    (normalFrame (p.normal.map n) (p.normal.norm_one n)).toLinearEquiv.finrank_eq
  let e := (A.toLinearMap.linearEquivOfInjective hA hd).toContinuousLinearEquiv
  apply exists_uniform_signedGraph_injOn_of_baseEquiv p u g hr e
  rfl


end ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.signedGraphMap_of_nonneg,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.signedGraphMap_hasFDerivWithinAt_inward,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.inwardDerivative_eq_outerGraphDerivative,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.exists_uniform_signedGraph_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
