import ExtendibilityPaper.Geometry.WorkingCollarNearbyEmbedding
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

/-- Lipschitz bounds on the two closed sides of a continuous scalar cut
glue on a convex domain. No derivative at the seam is required. -/
theorem lipschitzOnWith_of_two_sides
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace E]
    {s : Set V} (hs : Convex ℝ s) (t : V → ℝ) (ht : Continuous t)
    {G : V → E} {C : ℝ≥0}
    (hminus : LipschitzOnWith C G (s ∩ {z | t z ≤ 0}))
    (hplus : LipschitzOnWith C G (s ∩ {z | 0 ≤ t z})) :
    LipschitzOnWith C G s := by
  have hcross {x y : V} (hx : x ∈ s) (hy : y ∈ s)
      (hxt : t x ≤ 0) (hyt : 0 ≤ t y) : dist (G x) (G y) ≤ C * dist x y := by
    have hseg : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
    obtain ⟨z, hz, htz⟩ := hseg.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) ht.continuousOn
      (show (0 : ℝ) ∈ Icc (t x) (t y) from ⟨hxt, hyt⟩)
    have hzs : z ∈ s := hs.segment_subset hx hy hz
    calc
      dist (G x) (G y) ≤ dist (G x) (G z) + dist (G z) (G y) := dist_triangle _ _ _
      _ ≤ C * dist x z + C * dist z y := add_le_add
        (hminus.dist_le_mul x ⟨hx, hxt⟩ z ⟨hzs, htz.le⟩)
        (hplus.dist_le_mul z ⟨hzs, htz.ge⟩ y ⟨hy, hyt⟩)
      _ = C * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hz]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rcases le_total (t x) 0 with hxm | hxp
  · rcases le_total (t y) 0 with hym | hyp
    · exact hminus.dist_le_mul x ⟨hx, hxm⟩ y ⟨hy, hym⟩
    · exact hcross hx hy hxm hyp
  · rcases le_total (t y) 0 with hym | hyp
    · simpa only [dist_comm] using hcross hy hx hym hxp
    · exact hplus.dist_le_mul x ⟨hx, hxp⟩ y ⟨hy, hyp⟩

/-- Uniformly small derivative remainders give a common Lipschitz estimate
on a convex one-sided neighborhood for all nearby parameters. -/
theorem exists_uniform_lipschitz_remainder
    {P V E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : P → V → E) (D : P × V → V →L[ℝ] E)
    {p : P} {x : V} {s : Set V} (hs : Convex ℝ s)
    (hD : ContinuousWithinAt D (univ ×ˢ s) (p, x))
    (hder : ∀ᶠ qy in 𝓝[univ ×ˢ s] (p, x),
      HasFDerivWithinAt (G qy.1) (D qy) s qy.2)
    (A : V →L[ℝ] E) (he : D (p, x) = A) (C : ℝ≥0) (hC : 0 < C) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p,
      LipschitzOnWith C (fun z => G q z - A z) (s ∩ Metric.ball x r) := by
  have hbound : ∀ᶠ qy in 𝓝[univ ×ˢ s] (p, x), ‖D qy - A‖₊ < C :=
    (hD.sub continuousWithinAt_const).nnnorm.eventually
      (gt_mem_nhds (by simpa only [Pi.sub_apply, he, sub_self, nnnorm_zero] using hC))
  have hall := hder.and hbound
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hall
  obtain ⟨U, hU, V', hV, hUV⟩ := Filter.mem_prod_iff.mp hall
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhdsWithin_iff.mp hV
  refine ⟨r, hr, ?_⟩
  filter_upwards [hU] with q hq
  apply (hs.inter (convex_ball x r)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := fun y => D (q, y) - A)
  · intro y hy
    have h := (hUV (show (q, y) ∈ U ×ˢ V' from ⟨hq, hVr ⟨hy.2, hy.1⟩⟩)).1
    exact (h.sub A.hasFDerivAt.hasFDerivWithinAt).mono inter_subset_left
  · intro y hy
    exact (hUV (show (q, y) ∈ U ×ˢ V' from ⟨hq, hVr ⟨hy.2, hy.1⟩⟩)).2.le

/-- The inverse estimate remains uniform across a seam when the two
one-sided differential families agree only at the central parameter. -/
theorem exists_uniform_injOn_of_two_sided_derivative
    {P V E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : P → V → E) (Dm Dp : P × V → V →L[ℝ] E)
    (t : V → ℝ) (ht : Continuous t)
    {s : Set V} (hs : Convex ℝ s)
    (hsm : Convex ℝ (s ∩ {z | t z ≤ 0})) (hsp : Convex ℝ (s ∩ {z | 0 ≤ t z}))
    {p : P} {x : V}
    (hDm : ContinuousWithinAt Dm (univ ×ˢ (s ∩ {z | t z ≤ 0})) (p, x))
    (hDp : ContinuousWithinAt Dp (univ ×ˢ (s ∩ {z | 0 ≤ t z})) (p, x))
    (hderm : ∀ᶠ qy in 𝓝[univ ×ˢ (s ∩ {z | t z ≤ 0})] (p, x),
      HasFDerivWithinAt (G qy.1) (Dm qy) (s ∩ {z | t z ≤ 0}) qy.2)
    (hderp : ∀ᶠ qy in 𝓝[univ ×ˢ (s ∩ {z | 0 ≤ t z})] (p, x),
      HasFDerivWithinAt (G qy.1) (Dp qy) (s ∩ {z | 0 ≤ t z}) qy.2)
    (e : V ≃L[ℝ] E) (hem : Dm (p, x) = e.toContinuousLinearMap)
    (hep : Dp (p, x) = e.toContinuousLinearMap) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p, InjOn (G q) (s ∩ Metric.ball x r) := by
  rcases e.subsingleton_or_nnnorm_symm_pos with hV | hpos
  · let := hV
    exact ⟨1, one_pos, Eventually.of_forall fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  let C : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2
  have hC : 0 < C := half_pos (inv_pos.mpr hpos)
  obtain ⟨rm, hrm, hm⟩ := exists_uniform_lipschitz_remainder G Dm hsm hDm hderm
    e.toContinuousLinearMap hem C hC
  obtain ⟨rp, hrp, hp⟩ := exists_uniform_lipschitz_remainder G Dp hsp hDp hderp
    e.toContinuousLinearMap hep C hC
  refine ⟨min rm rp, lt_min hrm hrp, ?_⟩
  filter_upwards [hm, hp] with q hqminus hqplus
  have hL : LipschitzOnWith C (fun z => G q z - e z) (s ∩ Metric.ball x (min rm rp)) := by
    apply lipschitzOnWith_of_two_sides (hs.inter (convex_ball _ _)) t ht
    · exact hqminus.mono (fun z hz =>
        ⟨⟨hz.1.1, hz.2⟩, (Metric.ball_subset_ball (min_le_left rm rp)) hz.1.2⟩)
    · exact hqplus.mono (fun z hz =>
        ⟨⟨hz.1.1, hz.2⟩, (Metric.ball_subset_ball (min_le_right rm rp)) hz.1.2⟩)
  exact hL.approximatesLinearOn.injOn
    (Or.inr (NNReal.half_lt_self (ne_of_gt (inv_pos.mpr hpos))))

end ExtendibilityPaper.Geometry
