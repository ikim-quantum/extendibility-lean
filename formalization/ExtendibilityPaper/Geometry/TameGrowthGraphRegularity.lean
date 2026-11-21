import ExtendibilityPaper.Geometry.TameGrowthLiftRegularity
import ExtendibilityPaper.Geometry.TameGrowthGraphSlope

/-!
# Smooth graph maps from continuous projected sections

A continuous section on a hyperplane patch is extended by a chosen source
point outside the patch. Its projection identity and normal cap upgrade it
to a smooth source graph on the patch. The ambient derivative is obtained by
the actual manifold chain rule and is tangent to the moving boundary normal.
-/

noncomputable section

open Set Filter Topology
open scoped Topology Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

/-- A total representative of a continuous section, with a specified default
outside its domain. Only regularity on the section domain is asserted. -/
def graphSectionExtension {E N : Type*} [TopologicalSpace E] [TopologicalSpace N]
    (s : Set E) (F : C(s, N)) (y : N) (v : E) : N := by
  classical
  exact if hv : v ∈ s then F ⟨v,hv⟩ else y

@[simp]
theorem graphSectionExtension_of_mem {E N : Type*} [TopologicalSpace E] [TopologicalSpace N]
    (s : Set E) (F : C(s, N)) (y : N) {v : E} (hv : v ∈ s) :
    graphSectionExtension s F y v = F ⟨v,hv⟩ := by
  simp [graphSectionExtension, hv]

@[simp]
theorem graphSectionExtension_of_notMem {E N : Type*} [TopologicalSpace E] [TopologicalSpace N]
    (s : Set E) (F : C(s, N)) (y : N) {v : E} (hv : v ∉ s) :
    graphSectionExtension s F y v = y := by
  simp [graphSectionExtension, hv]

theorem graphSectionExtension_continuousOn {E N : Type*}
    [TopologicalSpace E] [TopologicalSpace N] (s : Set E) (F : C(s, N)) (y : N) :
    ContinuousOn (graphSectionExtension s F y) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : s.domRestrict (graphSectionExtension s F y) = F := by
    funext v
    exact graphSectionExtension_of_mem s F y v.property
  rw [heq]
  exact F.continuous

/-- The induced graph on the patch is exactly the given open embedded section. -/
theorem graphSectionExtension_isOpenEmbedding {E N : Type*}
    [TopologicalSpace E] [TopologicalSpace N] (s : Set E) (F : C(s, N)) (y : N)
    (hF : IsOpenEmbedding F) :
    IsOpenEmbedding (s.domRestrict (graphSectionExtension s F y)) := by
  have heq : s.domRestrict (graphSectionExtension s F y) = F := by
    funext v
    exact graphSectionExtension_of_mem s F y v.property
  rwa [heq]

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]

namespace ImmersedRegion

/-- The continuous section extends to an actual smooth graph over its patch. -/
theorem graphSectionExtension_contMDiffOn (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) (s : Set (normalHyperplane (normal.map y)))
    (F : C(s, N))
    (hprojected : ∀ v, f.projectedBoundary normal y (F v) = (v : normalHyperplane (normal.map y)))
    (hcap : ∀ v, ‖normal.map (F v) - normal.map y‖ < 1) :
    ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞
      (graphSectionExtension s F y) s := by
  apply f.projectedLift_contMDiffOn normal y
    (graphSectionExtension_continuousOn s F y) (contDiff_id.contDiffOn)
  · intro v hv
    rw [graphSectionExtension_of_mem s F y hv]
    exact hcap ⟨v,hv⟩
  · intro v hv
    rw [graphSectionExtension_of_mem s F y hv]
    exact hprojected ⟨v,hv⟩

/-- Composing with the actual immersed boundary gives a smooth ambient graph. -/
theorem ambientGraph_contDiffOn (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s) :
    ContDiffOn ℝ ∞ (f.boundaryMap ∘ g) s :=
  (f.boundaryMap.contMDiff.comp_contMDiffOn hg).contDiffOn

/-- The ambient derivative obtained by composing the source graph derivative
with the derivative of the immersed boundary. -/
def ambientGraphDerivative (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N)
    (g : normalHyperplane (normal.map y) → N) (s : Set (normalHyperplane (normal.map y)))
    (v : normalHyperplane (normal.map y)) : normalHyperplane (normal.map y) →L[ℝ] Ambient d :=
  (f.boundaryDerivative (g v)).comp
    (mfderivWithin 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) g s v)

/-- The displayed ambient derivative is an actual derivative of the graph,
including within arbitrary parameter patches. -/
theorem ambientGraph_hasFDerivWithinAt (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    {v : normalHyperplane (normal.map y)} (hv : v ∈ s) :
    HasFDerivWithinAt (f.boundaryMap ∘ g) (f.ambientGraphDerivative normal y g s v) s v := by
  have hD := ((hg v hv).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hf := (f.boundaryMap.contMDiff.mdifferentiableAt (x := g v) (by simp)).hasMFDerivAt
  exact (hf.comp_hasMFDerivWithinAt v hD).hasFDerivWithinAt

/-- Every ambient graph derivative is tangent to the moving immersed boundary. -/
theorem ambientGraphDerivative_orthogonal (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    (g : normalHyperplane (normal.map y) → N) (s : Set (normalHyperplane (normal.map y)))
    (v w : normalHyperplane (normal.map y)) :
    inner ℝ (normal.map (g v)) (f.ambientGraphDerivative normal y g s v w) = 0 := by
  rw [real_inner_comm]
  exact normal.orthogonal (g v) _

/-- The normal height relative to the chosen basepoint. -/
def graphHeight (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N)
    (g : normalHyperplane (normal.map y) → N) (v : normalHyperplane (normal.map y)) : ℝ :=
  inner ℝ (normal.map y) (f.boundaryMap (g v) - f.boundaryMap y)

/-- The actual ambient graph has height Lipschitz constant one third when
its normal stays in the closed quarter cap. -/
theorem graphHeight_lipschitzOnWith (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hprojected : ∀ v ∈ s, f.projectedBoundary normal y (g v) = v)
    (hcap : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ (1:ℝ)/4) :
    LipschitzOnWith (1/3 : ℝ≥0) (f.graphHeight normal y g) s := by
  have hheight := graph_height_lipschitzOnWith_of_projection_eqOn
    (normal.norm_one y) hs hu
    (fun v hv ↦ f.ambientGraph_hasFDerivWithinAt normal y hg hv)
    hprojected (fun v _ w ↦ f.ambientGraphDerivative_orthogonal normal y g s v w) hcap
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  simpa only [graphHeight, inner_sub_right, dist_sub_right, Function.comp_apply]
    using hheight.dist_le_mul v hv w hw

/-- A continuous open section in the quarter cap produces an actual smooth
open embedded graph over the ball, with the prescribed basepoint and a
proved one-third height slope. The total map is fixed to `y` off the ball. -/
theorem exists_smooth_graph_of_open_section (f : ImmersedRegion d M N)
    (normal : f.UnitNormal) (y : N) {r : ℝ} (hr : 0 < r)
    (F : C(Metric.ball (f.projectedBoundary normal y y) r, N))
    (hprojected : ∀ v, f.projectedBoundary normal y (F v) = (v : normalHyperplane (normal.map y)))
    (hbase : F ⟨f.projectedBoundary normal y y, Metric.mem_ball_self hr⟩ = y)
    (hcap : ∀ v, ‖normal.map (F v) - normal.map y‖ ≤ (1:ℝ)/4)
    (hFopen : IsOpenEmbedding F) :
    ∃ g : normalHyperplane (normal.map y) → N,
      g (f.projectedBoundary normal y y) = y ∧
      (∀ v : Metric.ball (f.projectedBoundary normal y y) r, g v = F v) ∧
      (∀ v ∉ Metric.ball (f.projectedBoundary normal y y) r, g v = y) ∧
      ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g
        (Metric.ball (f.projectedBoundary normal y y) r) ∧
      ContDiffOn ℝ ∞ (f.boundaryMap ∘ g) (Metric.ball (f.projectedBoundary normal y y) r) ∧
      (∀ v ∈ Metric.ball (f.projectedBoundary normal y y) r,
        f.projectedBoundary normal y (g v) = v) ∧
      (∀ v ∈ Metric.ball (f.projectedBoundary normal y y) r,
        ‖normal.map (g v) - normal.map y‖ ≤ (1:ℝ)/4) ∧
      LipschitzOnWith (1/3 : ℝ≥0) (f.graphHeight normal y g)
        (Metric.ball (f.projectedBoundary normal y y) r) ∧
      IsOpenEmbedding ((Metric.ball (f.projectedBoundary normal y y) r).domRestrict g) := by
  let s := Metric.ball (f.projectedBoundary normal y y) r
  let g := graphSectionExtension s F y
  have hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s :=
    f.graphSectionExtension_contMDiffOn normal y s F hprojected
      (fun v ↦ (hcap v).trans_lt (by norm_num))
  have hp : ∀ v ∈ s, f.projectedBoundary normal y (g v) = v := by
    intro v hv
    rw [show g v = F ⟨v,hv⟩ from graphSectionExtension_of_mem s F y hv]
    exact hprojected ⟨v,hv⟩
  have hc : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ (1:ℝ)/4 := by
    intro v hv
    rw [show g v = F ⟨v,hv⟩ from graphSectionExtension_of_mem s F y hv]
    exact hcap ⟨v,hv⟩
  refine ⟨g,?_,?_,?_,hg,f.ambientGraph_contDiffOn normal y hg,hp,hc,?_,?_⟩
  · exact (graphSectionExtension_of_mem s F y (Metric.mem_ball_self hr)).trans hbase
  · intro v
    exact graphSectionExtension_of_mem s F y v.property
  · intro v hv
    exact graphSectionExtension_of_notMem s F y hv
  · exact f.graphHeight_lipschitzOnWith normal y (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn
      hg hp hc
  · exact graphSectionExtension_isOpenEmbedding s F y hFopen


end ImmersedRegion

end ExtendibilityPaper.Geometry
