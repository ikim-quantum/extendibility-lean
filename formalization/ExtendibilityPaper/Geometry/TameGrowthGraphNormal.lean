import ExtendibilityPaper.Geometry.TameGrowthGraphRegularity
import ExtendibilityPaper.Geometry.TameGrowthGraphSlope
import ExtendibilityPaper.Geometry.TameGrowthNormalFrame

/-!
# Normal variation on an actual smooth graph

The projection identity bounds the ambient derivative of a graph by two on
the half normal cap.  The geometric curvature bound then bounds the actual
derivative of its unit normal by `2 / R`.  On a convex parameter patch this
gives a Lipschitz estimate, with no assumed normal regularity estimate.
-/

noncomputable section
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]

namespace ImmersedRegion

/-- The actual derivative of the normal field along the source graph. -/
def normalGraphDerivative (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N)
    (g : normalHyperplane (normal.map y) → N) (s : Set (normalHyperplane (normal.map y)))
    (v : normalHyperplane (normal.map y)) : normalHyperplane (normal.map y) →L[ℝ] Ambient d :=
  (normal.derivative (g v)).comp
    (mfderivWithin 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) g s v)

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
theorem normalGraph_hasFDerivWithinAt (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    {v : normalHyperplane (normal.map y)} (hv : v ∈ s) :
    HasFDerivWithinAt (normal.map ∘ g) (f.normalGraphDerivative normal y g s v) s v := by
  have hD := ((hg v hv).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hn := (normal.map.contMDiff.mdifferentiableAt (x := g v) (by simp)).hasMFDerivAt
  exact (hn.comp_hasMFDerivWithinAt v hD).hasFDerivWithinAt

/-- The graph projection equation determines its projected ambient derivative. -/
theorem ambientGraphDerivative_projection_eq_id (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    {v : normalHyperplane (normal.map y)} (hv : v ∈ s) :
    (projectionToHyperplane (normal.map y) (normal.norm_one y)).comp
      (f.ambientGraphDerivative normal y g s v) =
      ContinuousLinearMap.id ℝ (normalHyperplane (normal.map y)) := by
  have hD := (projectionToHyperplane (normal.map y) (normal.norm_one y)).hasFDerivAt
    |>.comp_hasFDerivWithinAt v (f.ambientGraph_hasFDerivWithinAt normal y hg hv)
  exact hu.eq hv (hD.congr' hproj.symm hv) (hasFDerivWithinAt_id v s)

/-- The ambient derivative of a graph in the half normal cap has norm at
most two, proved from its tangency and projection equation. -/
theorem ambientGraphDerivative_norm_le_two (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    {v : normalHyperplane (normal.map y)} (hv : v ∈ s)
    (hcap : ‖normal.map (g v) - normal.map y‖ ≤ 1 / 2) :
    ‖f.ambientGraphDerivative normal y g s v‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  have hp : horizontalProjection (normal.map y) (f.ambientGraphDerivative normal y g s v w) =
      (w : Ambient d) :=
    congrArg Subtype.val (congrArg (fun A : normalHyperplane (normal.map y) →L[ℝ]
      normalHyperplane (normal.map y) => A w)
      (f.ambientGraphDerivative_projection_eq_id normal y hu hg hproj hv))
  have h := norm_le_two_mul_horizontalProjection (normal.norm_one y)
    (f.ambientGraphDerivative_orthogonal normal y g s v w) hcap
  simpa only [hp, Submodule.norm_coe] using h

/-- The actual ambient graph is two-Lipschitz on a convex half-cap patch. -/
theorem ambientGraph_lipschitzOnWith_two (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    (hcap : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 2) :
    LipschitzOnWith 2 (f.boundaryMap ∘ g) s := by
  apply Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := f.ambientGraphDerivative normal y g s) _ _ hs
  · intro v hv
    exact f.ambientGraph_hasFDerivWithinAt normal y hg hv
  · intro v hv
    exact_mod_cast f.ambientGraphDerivative_norm_le_two normal y hu hg hproj hv (hcap v hv)

/-- Curvature bounds the actual normal derivative on a graph, in parameter
coordinates and with the explicit constant `2 / R`. -/
theorem CurvatureBound.normalGraphDerivative_norm_le
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    {v : normalHyperplane (normal.map y)} (hv : v ∈ s)
    (hcap : ‖normal.map (g v) - normal.map y‖ ≤ 1 / 2) :
    ‖f.normalGraphDerivative normal y g s v‖ ≤ 2 / R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hc : R * ‖f.normalGraphDerivative normal y g s v w‖ ≤
      ‖f.ambientGraphDerivative normal y g s v w‖ :=
    hcurvature (g v) _
  have ha : ‖f.ambientGraphDerivative normal y g s v w‖ ≤ 2 * ‖w‖ :=
    (f.ambientGraphDerivative normal y g s v).le_of_opNorm_le
      (f.ambientGraphDerivative_norm_le_two normal y hu hg hproj hv hcap) w
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  simpa only [mul_comm] using hc.trans ha

/-- On a convex graph patch with half-cap normals, curvature makes the
normal field Lipschitz with constant `2 / R`. -/
theorem CurvatureBound.normalGraph_lipschitzOnWith
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    (hcap : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 2) :
    LipschitzOnWith ⟨2 / R, by positivity⟩ (normal.map ∘ g) s := by
  apply Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := f.normalGraphDerivative normal y g s) _ _ hs
  · intro v hv
    exact f.normalGraph_hasFDerivWithinAt normal y hg hv
  · intro v hv
    exact hcurvature.normalGraphDerivative_norm_le hR y hu hg hproj hv (hcap v hv)

end ImmersedRegion

section OffsetInjectivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A two-Lipschitz graph with quarter-cap unit normals and normal Lipschitz
constant `2 / R` has an injective normal-offset map for `|t| ≤ R / 16`.
This is a direct quantitative argument, not an assumption of a collar. -/
theorem normalOffsetGraph_injOn {n₀ : E} (hn₀ : ‖n₀‖ = 1) {R : ℝ} (hR : 0 < R)
    {s : Set (normalHyperplane n₀)} {g n : normalHyperplane n₀ → E}
    (hproj : Set.EqOn (fun v => projectionToHyperplane n₀ hn₀ (g v)) id s)
    (hg : LipschitzOnWith 2 g s)
    (hn : LipschitzOnWith ⟨2 / R, by positivity⟩ n s)
    (hunit : ∀ v ∈ s, ‖n v‖ = 1)
    (hcap : ∀ v ∈ s, ‖n v - n₀‖ ≤ 1 / 4) :
    Set.InjOn (fun z : normalHyperplane n₀ × ℝ => g z.1 + z.2 • n z.1)
      (s ×ˢ Set.Icc (-R / 16) (R / 16)) := by
  intro p hp q hq heq
  let P := projectionToHyperplane n₀ hn₀
  have hPn₀ : P n₀ = 0 := by
    apply Subtype.ext
    simp [P, horizontalProjection_apply, hn₀]
  have hPgraph : P (g p.1 - g q.1) = p.1 - q.1 := by
    rw [map_sub]
    exact congrArg₂ (fun a b : normalHyperplane n₀ => a - b) (hproj hp.1) (hproj hq.1)
  have hPnormal : ‖P (n q.1)‖ ≤ 1 / 4 := by
    calc
      ‖P (n q.1)‖ = ‖P (n q.1 - n₀)‖ := by rw [map_sub, hPn₀, sub_zero]
      _ ≤ ‖n q.1 - n₀‖ := projectionToHyperplane_norm_le n₀ hn₀ _
      _ ≤ _ := hcap q.1 hq.1
  have hnormal : ‖n q.1 - n p.1‖ ≤ (2 / R) * ‖p.1 - q.1‖ := by
    have h := hn.dist_le_mul p.1 hp.1 q.1 hq.1
    simp only [dist_eq_norm] at h
    change ‖n p.1 - n q.1‖ ≤ (2 / R) * ‖p.1 - q.1‖ at h
    rwa [norm_sub_rev] at h
  have hgraph : ‖g q.1 - g p.1‖ ≤ 2 * ‖p.1 - q.1‖ := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat, norm_sub_rev] using
      hg.dist_le_mul p.1 hp.1 q.1 hq.1
  have ht : |p.2| ≤ R / 16 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
  have herror : ‖p.2 • (n q.1 - n p.1)‖ ≤ ‖p.1 - q.1‖ / 8 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |p.2| * ‖n q.1 - n p.1‖ ≤ (R / 16) * ((2 / R) * ‖p.1 - q.1‖) :=
        mul_le_mul ht hnormal (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have hdiff : g p.1 - g q.1 = (q.2 - p.2) • n q.1 + p.2 • (n q.1 - n p.1) := by
    calc
      g p.1 - g q.1 = q.2 • n q.1 - p.2 • n p.1 :=
        sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))
      _ = _ := by module
  have hhorizontal : ‖p.1 - q.1‖ ≤ |p.2 - q.2| / 4 + ‖p.1 - q.1‖ / 8 := by
    calc
      ‖p.1 - q.1‖ = ‖P (g p.1 - g q.1)‖ := by rw [hPgraph]
      _ = ‖(q.2 - p.2) • P (n q.1) + P (p.2 • (n q.1 - n p.1))‖ := by
        rw [hdiff, map_add, map_smul]
      _ ≤ ‖(q.2 - p.2) • P (n q.1)‖ + ‖P (p.2 • (n q.1 - n p.1))‖ :=
        norm_add_le _ _
      _ ≤ |p.2 - q.2| / 4 + ‖p.1 - q.1‖ / 8 := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          nlinarith [mul_le_mul_of_nonneg_left hPnormal (abs_nonneg (p.2 - q.2))]
        · exact (projectionToHyperplane_norm_le n₀ hn₀ _).trans herror
  have hverticalEq : (p.2 - q.2) • n q.1 =
      (g q.1 - g p.1) + p.2 • (n q.1 - n p.1) := by
    rw [show g q.1 - g p.1 = -(g p.1 - g q.1) by abel, hdiff]
    module
  have hvertical : |p.2 - q.2| ≤ 2 * ‖p.1 - q.1‖ + ‖p.1 - q.1‖ / 8 := by
    calc
      |p.2 - q.2| = ‖(p.2 - q.2) • n q.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, hunit q.1 hq.1, mul_one]
      _ = ‖(g q.1 - g p.1) + p.2 • (n q.1 - n p.1)‖ := by rw [hverticalEq]
      _ ≤ ‖g q.1 - g p.1‖ + ‖p.2 • (n q.1 - n p.1)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hgraph herror
  have hbase : p.1 = q.1 := sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [norm_nonneg (p.1 - q.1), abs_nonneg (p.2 - q.2)]))
  have hheight : p.2 = q.2 := by
    rw [hbase, sub_self, norm_zero] at hvertical
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using hvertical)
      (abs_nonneg _)))
  exact Prod.ext hbase hheight

end OffsetInjectivity

namespace ImmersedRegion

/-- Actual immersed graph patches have injective ambient normal-offset maps
up to signed depth `R / 16`, as a consequence of curvature and the quarter cap. -/
theorem CurvatureBound.normalOffsetGraph_injOn
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    (hcap : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 4) :
    Set.InjOn (fun z : normalHyperplane (normal.map y) × ℝ =>
      f.boundaryMap (g z.1) + z.2 • normal.map (g z.1))
      (s ×ˢ Set.Icc (-R / 16) (R / 16)) := by
  have hhalf : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 2 := by
    intro v hv
    linarith [hcap v hv]
  exact ExtendibilityPaper.Geometry.normalOffsetGraph_injOn (normal.norm_one y) hR hproj
    (f.ambientGraph_lipschitzOnWith_two normal y hs hu hg hproj hhalf)
    (hcurvature.normalGraph_lipschitzOnWith hR y hs hu hg hproj hhalf)
    (fun v _ => normal.norm_one (g v)) hcap

end ImmersedRegion
end ExtendibilityPaper.Geometry
