import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalDerivative
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Smooth inward coordinates and their actual one-sided differentials for
the fixed source collar used in nearby completed-immersion comparisons.
No smoothness of the clamped depth across the seam is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth

def realAxis : ℝ →L[ℝ] Ambient 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ)

@[simp] theorem realAxis_apply (t : ℝ) (i : Fin 1) : realAxis t i = t := rfl

theorem inwardHalf_eq_model_symm (t : ℝ) :
    inwardHalf t = (𝓡∂ 1).symm (realAxis t) := by
  apply Subtype.ext
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [inwardHalf, modelWithCornersEuclideanHalfSpace_symm_apply,
    realAxis_apply, max_comm]
  simp

/-- The clamped totalization of inward depth is genuinely smooth on the
nonnegative side; no smoothness across depth zero is asserted. -/
theorem contMDiffOn_inwardHalf :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ inwardHalf (Ici 0) := by
  have h := ((𝓡∂ 1).contMDiffOn_symm (n := ∞)).comp
    realAxis.contDiff.contMDiff.contMDiffOn
    (show MapsTo realAxis (Ici 0) (range (𝓡∂ 1)) from by
      intro t ht
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact ht)
  simpa only [← inwardHalf_eq_model_symm, Function.comp_def] using h

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R r : ℝ} {n : N}

/-- Fixed inward branch of signed boundary-graph coordinates. -/
def inwardGraph (u : f.InnerNormalCollar normal R) (g : f.LocalBoundaryGraph normal n r)
    (z : normalHyperplane (normal.map n) × ℝ) : M :=
  u.chart (g.map z.1, inwardHalf z.2)

theorem contMDiffOn_inwardGraph (u : f.InnerNormalCollar normal R)
    (g : f.LocalBoundaryGraph normal n r) :
    ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map n) × ℝ) (𝓡∂ d) ∞ (inwardGraph u g)
      (Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  apply u.smooth.comp
    ((g.smooth.comp contMDiffOn_fst (fun _ hz => hz.1)).prodMk
      (contMDiffOn_inwardHalf.comp contMDiffOn_snd (fun _ hz => hz.2.1)))
  intro z hz
  rw [u.source_eq]
  change max 0 z.2 < R
  rw [max_eq_right hz.2.1]
  exact hz.2.2

/-- Literal inward physical formula on the full half-strip. -/
theorem map_inwardGraph (u : f.InnerNormalCollar normal R)
    (g : f.LocalBoundaryGraph normal n r)
    (z : normalHyperplane (normal.map n) × ℝ) (hz : z.2 ∈ Ico 0 R) :
    f.map (inwardGraph u g z) =
      f.boundaryMap (g.map z.1) - z.2 • normal.map (g.map z.1) := by
  have hm : (g.map z.1, inwardHalf z.2) ∈ u.chart.source := by
    rw [u.source_eq]
    change max 0 z.2 < R
    rw [max_eq_right hz.1]
    exact hz.2
  rw [inwardGraph, u.normal_formula _ hm]
  simp only [ImmersedRegion.collarParameter, inwardHalf_coord, max_eq_right hz.1]

def inwardDerivative (q : ImmersedRegion d M N)
    (u : f.InnerNormalCollar normal R) (g : f.LocalBoundaryGraph normal n r)
    (z : normalHyperplane (normal.map n) × ℝ) :
    (normalHyperplane (normal.map n) × ℝ) →L[ℝ] Ambient d :=
  (mfderiv (𝓡∂ d) (𝓡 d) q.map (inwardGraph u g z)).comp
    (mfderivWithin 𝓘(ℝ, normalHyperplane (normal.map n) × ℝ) (𝓡∂ d)
      (inwardGraph u g) (Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R) z)

/-- The inward differential is an actual one-sided derivative even at the seam. -/
theorem hasFDerivWithinAt_map_inwardGraph (q : ImmersedRegion d M N)
    (u : f.InnerNormalCollar normal R) (g : f.LocalBoundaryGraph normal n r)
    {z : normalHyperplane (normal.map n) × ℝ}
    (hz : z ∈ Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R) :
    HasFDerivWithinAt (fun z => q.map (inwardGraph u g z))
      (inwardDerivative q u g z)
      (Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R) z := by
  have hi := ((contMDiffOn_inwardGraph u g z hz).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have hq := (q.map.contMDiff.mdifferentiableAt (x := inwardGraph u g z)
    (by simp)).hasMFDerivAt
  exact (hq.comp_hasMFDerivWithinAt z hi).hasFDerivWithinAt

/-- At the base immersion, the inward derivative equals the derivative of
its explicit normal-offset formula, including at depth zero. -/
theorem inwardDerivative_base (u : f.InnerNormalCollar normal R)
    (g : f.LocalBoundaryGraph normal n r)
    {z : normalHyperplane (normal.map n) × ℝ}
    (hz : z ∈ Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R) :
    inwardDerivative f u g z =
      jointNormalDerivative
        (f.ambientGraphDerivative normal n g.map (Metric.ball (f.projectedBoundary normal n n) r) z.1)
        (-f.normalGraphDerivative normal n g.map (Metric.ball (f.projectedBoundary normal n n) r) z.1)
        (-normal.map (g.map z.1)) z.2 := by
  have hA := (f.ambientGraph_hasFDerivWithinAt normal n g.smooth hz.1).hasFDerivAt
    (Metric.isOpen_ball.mem_nhds hz.1)
  have hB := (f.normalGraph_hasFDerivWithinAt normal n g.smooth hz.1).hasFDerivAt
    (Metric.isOpen_ball.mem_nhds hz.1)
  have h := (hasFDerivAt_normalOffset hA hB.neg).hasFDerivWithinAt
      (s := Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R)
  have he : EqOn (fun z => f.boundaryMap (g.map z.1) + z.2 • -normal.map (g.map z.1))
      (fun z => f.map (inwardGraph u g z))
      (Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R) := by
    intro x hx
    dsimp only
    rw [map_inwardGraph u g x hx.2, smul_neg, sub_eq_add_neg]
  exact ((Metric.isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Ico 0 R)) z hz).eq
    (hasFDerivWithinAt_map_inwardGraph f u g hz)
    (h.congr he.symm (he hz).symm)


/-- Joint continuity of the genuine inward derivative follows from the
ambient-valued tangent evaluation of the varying immersion family. -/
theorem continuousWithinAt_inwardDerivative
    {P : Type*} [TopologicalSpace P] (q : P → ImmersedRegion d M N)
    (hq : Continuous (fun pv : P × TangentBundle (𝓡∂ d) M =>
      (show Ambient d from mfderiv (𝓡∂ d) (𝓡 d) (q pv.1).map pv.2.1 pv.2.2)))
    (u : f.InnerNormalCollar normal R) (g : f.LocalBoundaryGraph normal n r)
    (p : P) {z : normalHyperplane (normal.map n) × ℝ}
    (hz : z ∈ Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R) :
    ContinuousWithinAt (fun pz : P × (normalHyperplane (normal.map n) × ℝ) =>
      inwardDerivative (q pz.1) u g pz.2)
      (univ ×ˢ (Metric.ball (f.projectedBoundary normal n n) r ×ˢ Ico 0 R)) (p,z) := by
  exact continuousWithinAt_composed_tangent (𝓡∂ d)
    (fun p x => (show TangentSpace (𝓡∂ d) x →L[ℝ] Ambient d from
      mfderiv (𝓡∂ d) (𝓡 d) (q p).map x)) hq
    (inwardGraph u g) (contMDiffOn_inwardGraph u g)
    (Metric.isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Ico 0 R)) p hz


end ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.contMDiffOn_inwardHalf,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.contMDiffOn_inwardGraph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.map_inwardGraph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.hasFDerivWithinAt_map_inwardGraph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.inwardDerivative_base,
      ``ExtendibilityPaper.Geometry.WorkingCollar.InwardSmooth.continuousWithinAt_inwardDerivative] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
