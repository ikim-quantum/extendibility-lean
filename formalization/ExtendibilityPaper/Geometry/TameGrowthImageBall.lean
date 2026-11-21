import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Quantitative ball containment in a local homeomorphism image

The image of a compact parameter set is closed. If a connected target region
cannot have preimages on the parameter boundary, the image of the open
parameter patch is also relatively closed in that region. Local
homeomorphisms make the image open, so meeting the region implies covering it.
An inverse distance bound supplies the boundary exclusion for metric balls.
-/

noncomputable section

open Set Filter Metric Topology

namespace ExtendibilityPaper.Geometry

/-- A local homeomorphism maps an open part of its local-homeomorphism locus
to an open set, without any injectivity assumption. -/
theorem isOpen_image_of_isLocalHomeomorphOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {G : X → Y} {U : Set X}
    (hU : IsOpen U) (hG : IsLocalHomeomorphOn G U) : IsOpen (G '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [← hG.map_nhds_eq hx]
  exact Filter.image_mem_map (hU.mem_nhds hx)

/-- Compactness and exclusion of boundary preimages force a local
homeomorphism image to cover any preconnected target region that it meets. -/
theorem subset_image_of_preconnected_of_compact_of_localHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {G : X → Y} {U K : Set X} {T : Set Y}
    (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (hG : ContinuousOn G K) (hlocal : IsLocalHomeomorphOn G U)
    (hT : IsPreconnected T) (hmeet : (T ∩ G '' U).Nonempty)
    (hinterior : ∀ z ∈ K, G z ∈ T → z ∈ U) : T ⊆ G '' U := by
  have hopen : IsOpen (G '' U) := isOpen_image_of_isLocalHomeomorphOn hU hlocal
  have hclosed : IsClosed (G '' K) := (hK.image_of_continuousOn hG).isClosed
  have hclosure : closure (G '' U) ⊆ G '' K :=
    closure_minimal (Set.image_mono hUK) hclosed
  apply hT.subset_of_closure_inter_subset hopen hmeet
  rintro y ⟨hy,hyT⟩
  obtain ⟨z,hz,rfl⟩ := hclosure hy
  exact ⟨z,hinterior z hz hyT,rfl⟩

/-- A radial inverse distance bound on the compact closed parameter ball gives
a target ball in the image of the open parameter ball. Neither global nor
local injectivity beyond the stated local homeomorphism is assumed.

The source can be any proper metric space; only the target ball needs the
preconnectedness supplied here by its real normed-space structure. -/
theorem ball_subset_image_ball_of_inverse_bound
    {E F : Type*} [MetricSpace E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (x : E) {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hG : ContinuousOn G (Metric.closedBall x r))
    (hlocal : IsLocalHomeomorphOn G (Metric.ball x r))
    (hinverse : ∀ z ∈ Metric.closedBall x r, dist z x ≤ L * dist (G z) (G x)) :
    Metric.ball (G x) (r / L) ⊆ G '' Metric.ball x r := by
  apply subset_image_of_preconnected_of_compact_of_localHomeomorph
    Metric.isOpen_ball (isCompact_closedBall x r) Metric.ball_subset_closedBall
    hG hlocal isPreconnected_ball
  · exact ⟨G x, Metric.mem_ball_self (div_pos hr hL), x, Metric.mem_ball_self hr, rfl⟩
  · intro z hz htarget
    have hdist : dist (G z) (G x) < r / L := htarget
    have hmul : L * dist (G z) (G x) < r := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp hdist
    exact (hinverse z hz).trans_lt hmul

end ExtendibilityPaper.Geometry
