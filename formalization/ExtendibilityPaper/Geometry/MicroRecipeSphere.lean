import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.OrderClosed

/-!
# A sphere obtained from two continuous graph sheets

The sheets agree on the boundary of the unit ball and are strictly ordered
inside. Gluing the lower and upper hemispheres gives an actual embedded
sphere, with no assumption about a Jordan separation or an enclosed region.
-/

noncomputable section
open Set

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {E : Type*} [NormedAddCommGroup E]

/-- The unit sphere for the Euclidean sum norm on `E × ℝ`. -/
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] :=
  {p : WithLp 2 (E × ℝ) // ‖p‖ = 1}

/-- The lower and upper closed hemispheres include their common equator. -/
def lowerHemisphere : Set (UnitSphere E) := {p | p.val.snd ≤ 0}
def upperHemisphere : Set (UnitSphere E) := {p | 0 ≤ p.val.snd}

/-- The graph over the closed unit ball in the base space. -/
def graphSheetClosedBall (f : E → ℝ) : Set (E × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ p.2 = f p.1}

/-- Parametrize the lower sheet by the lower hemisphere and the upper sheet
by the upper hemisphere; the prescribed boundary agreement glues the equator. -/
def graphSphereMap (lower upper : E → ℝ) (p : UnitSphere E) : E × ℝ :=
  (p.val.fst, if p.val.snd ≤ 0 then lower p.val.fst else upper p.val.fst)

theorem sphere_norm_sq (p : UnitSphere E) :
    ‖p.val.fst‖ ^ 2 + p.val.snd ^ 2 = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 p.val
  rw [p.property] at h
  simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm

theorem sphere_fst_norm_le (p : UnitSphere E) : ‖p.val.fst‖ ≤ 1 := by
  have h := sphere_norm_sq p
  nlinarith [sq_nonneg p.val.snd, norm_nonneg p.val.fst]

theorem sphere_fst_norm_eq_one_iff (p : UnitSphere E) :
    ‖p.val.fst‖ = 1 ↔ p.val.snd = 0 := by
  have h := sphere_norm_sq p
  constructor <;> intro he
  · rw [he] at h
    nlinarith [sq_nonneg p.val.snd]
  · rw [he] at h
    nlinarith [norm_nonneg p.val.fst]

theorem continuous_graphSphereMap {lower upper : E → ℝ}
    (hl : Continuous lower) (hu : Continuous upper)
    (hboundary : ∀ x, ‖x‖ = 1 → lower x = upper x) :
    Continuous (graphSphereMap lower upper) := by
  have hfst : Continuous (fun p : UnitSphere E => p.val.fst) :=
    (WithLp.continuous_fst 2 E ℝ).comp continuous_subtype_val
  have hsnd : Continuous (fun p : UnitSphere E => p.val.snd) :=
    (WithLp.continuous_snd 2 E ℝ).comp continuous_subtype_val
  apply hfst.prodMk
  apply (hl.comp hfst).if_le (hu.comp hfst) hsnd continuous_const
  intro p hp
  exact hboundary _ ((sphere_fst_norm_eq_one_iff p).mpr hp)

theorem injective_graphSphereMap {lower upper : E → ℝ}
    (hstrict : ∀ x, ‖x‖ < 1 → lower x < upper x) :
    Function.Injective (graphSphereMap lower upper) := by
  intro p q he
  have hx := congrArg (fun z : E × ℝ => z.1) he
  change p.val.fst = q.val.fst at hx
  have hh := congrArg Prod.snd he
  change (if p.val.snd ≤ 0 then lower p.val.fst else upper p.val.fst) =
    (if q.val.snd ≤ 0 then lower q.val.fst else upper q.val.fst) at hh
  have hp := sphere_norm_sq p
  have hq := sphere_norm_sq q
  rw [hx] at hp hh
  have hy : p.val.snd = q.val.snd := by
    by_cases hp0 : p.val.snd ≤ 0 <;> by_cases hq0 : q.val.snd ≤ 0
    · nlinarith
    · have hqi : ‖q.val.fst‖ < 1 := by
        have := sphere_fst_norm_le q
        have hqn : q.val.snd ≠ 0 := ne_of_gt (lt_of_not_ge hq0)
        exact lt_of_le_of_ne this (by
          intro h
          exact hqn ((sphere_fst_norm_eq_one_iff q).mp h))
      have hgap := hstrict q.val.fst hqi
      simp only [hp0, hq0, ite_true, ite_false] at hh
      exact (ne_of_lt hgap hh).elim
    · have hpi : ‖q.val.fst‖ < 1 := by
        rw [← hx]
        have := sphere_fst_norm_le p
        have hpn : p.val.snd ≠ 0 := ne_of_gt (lt_of_not_ge hp0)
        exact lt_of_le_of_ne this (by
          intro h
          exact hpn ((sphere_fst_norm_eq_one_iff p).mp h))
      have hgap := hstrict q.val.fst hpi
      simp only [hp0, hq0, ite_true, ite_false] at hh
      exact (ne_of_lt hgap hh.symm).elim
    · have hp_pos := lt_of_not_ge hp0
      have hq_pos := lt_of_not_ge hq0
      nlinarith
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext hx hy

/-- The sphere is compact whenever closed bounded subsets of `E` are compact.
This avoids needing a separate proper-space instance for the `WithLp` norm. -/
theorem isCompact_unitSphere [ProperSpace E] :
    IsCompact {p : WithLp 2 (E × ℝ) | ‖p‖ = 1} := by
  have hk : IsCompact ((WithLp.toLp 2) ''
      (Metric.closedBall (0 : E) 1 ×ˢ Metric.closedBall (0 : ℝ) 1)) :=
    ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : ℝ) 1)).image
      (WithLp.prod_continuous_toLp 2 E ℝ)
  apply hk.of_isClosed_subset (isClosed_eq continuous_norm continuous_const)
  intro p hp
  refine ⟨WithLp.ofLp p, ⟨?_, ?_⟩, rfl⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, WithLp.fst] using
      (WithLp.norm_fst_le E p).trans_eq hp
  · simpa only [Metric.mem_closedBall, dist_zero_right, WithLp.snd] using
      (WithLp.norm_snd_le E p).trans_eq hp

/-- The glued graph parametrization is an embedding of the actual unit sphere. -/
theorem isEmbedding_graphSphereMap [ProperSpace E] {lower upper : E → ℝ}
    (hl : Continuous lower) (hu : Continuous upper)
    (hboundary : ∀ x, ‖x‖ = 1 → lower x = upper x)
    (hstrict : ∀ x, ‖x‖ < 1 → lower x < upper x) :
    Topology.IsEmbedding (graphSphereMap lower upper) := by
  let : CompactSpace (UnitSphere E) :=
    isCompact_iff_compactSpace.mp (isCompact_unitSphere (E := E))
  exact ((continuous_graphSphereMap hl hu hboundary).isClosedEmbedding
    (injective_graphSphereMap hstrict)).isEmbedding

theorem norm_toLp_sqrt (x : E) (hx : ‖x‖ ≤ 1) :
    ‖WithLp.toLp 2 (x, Real.sqrt (1 - ‖x‖ ^ 2))‖ = 1 := by
  have hnonneg : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsq := WithLp.prod_norm_sq_eq_of_L2
    (WithLp.toLp 2 (x, Real.sqrt (1 - ‖x‖ ^ 2)))
  change ‖WithLp.toLp 2 (x, Real.sqrt (1 - ‖x‖ ^ 2))‖ ^ 2 =
    ‖x‖ ^ 2 + ‖Real.sqrt (1 - ‖x‖ ^ 2)‖ ^ 2 at hsq
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnonneg] at hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, Real.sqrt (1 - ‖x‖ ^ 2)))]

theorem norm_toLp_neg_sqrt (x : E) (hx : ‖x‖ ≤ 1) :
    ‖WithLp.toLp 2 (x, -Real.sqrt (1 - ‖x‖ ^ 2))‖ = 1 := by
  have hnonneg : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsq := WithLp.prod_norm_sq_eq_of_L2
    (WithLp.toLp 2 (x, -Real.sqrt (1 - ‖x‖ ^ 2)))
  change ‖WithLp.toLp 2 (x, -Real.sqrt (1 - ‖x‖ ^ 2))‖ ^ 2 =
    ‖x‖ ^ 2 + ‖-Real.sqrt (1 - ‖x‖ ^ 2)‖ ^ 2 at hsq
  rw [norm_neg, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hnonneg] at hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, -Real.sqrt (1 - ‖x‖ ^ 2)))]

/-- Explicit lower-hemisphere lift of every point of the closed unit ball. -/
def lowerSpherePoint (x : E) (hx : ‖x‖ ≤ 1) : UnitSphere E :=
  ⟨WithLp.toLp 2 (x, -Real.sqrt (1 - ‖x‖ ^ 2)), norm_toLp_neg_sqrt x hx⟩

/-- Explicit upper-hemisphere lift of every point of the closed unit ball. -/
def upperSpherePoint (x : E) (hx : ‖x‖ ≤ 1) : UnitSphere E :=
  ⟨WithLp.toLp 2 (x, Real.sqrt (1 - ‖x‖ ^ 2)), norm_toLp_sqrt x hx⟩

theorem lowerSpherePoint_mem (x : E) (hx : ‖x‖ ≤ 1) :
    lowerSpherePoint x hx ∈ lowerHemisphere := neg_nonpos.mpr (Real.sqrt_nonneg _)

theorem upperSpherePoint_mem (x : E) (hx : ‖x‖ ≤ 1) :
    upperSpherePoint x hx ∈ upperHemisphere := Real.sqrt_nonneg _

theorem graphSphereMap_lower (lower upper : E → ℝ) (p : UnitSphere E)
    (hp : p ∈ lowerHemisphere) :
    graphSphereMap lower upper p = (p.val.fst, lower p.val.fst) := by
  change p.val.snd ≤ 0 at hp
  simp only [graphSphereMap, hp, ite_true]

theorem graphSphereMap_upper {lower upper : E → ℝ}
    (hboundary : ∀ x, ‖x‖ = 1 → lower x = upper x)
    (p : UnitSphere E) (hp : p ∈ upperHemisphere) :
    graphSphereMap lower upper p = (p.val.fst, upper p.val.fst) := by
  unfold graphSphereMap
  by_cases he : p.val.snd ≤ 0
  · have hz : p.val.snd = 0 := le_antisymm he hp
    simp only [he, ite_true, hboundary _ ((sphere_fst_norm_eq_one_iff p).mpr hz)]
  · simp only [he, ite_false]

/-- The closed lower hemisphere maps onto exactly the lower graph sheet. -/
theorem image_lowerHemisphere (lower upper : E → ℝ) :
    graphSphereMap lower upper '' lowerHemisphere = graphSheetClosedBall lower := by
  ext ⟨x,t⟩
  constructor
  · rintro ⟨p, hp, he⟩
    rw [graphSphereMap_lower lower upper p hp] at he
    cases he
    exact ⟨sphere_fst_norm_le p, rfl⟩
  · rintro ⟨hx, ht⟩
    refine ⟨lowerSpherePoint x hx, lowerSpherePoint_mem x hx, ?_⟩
    rw [graphSphereMap_lower lower upper _ (lowerSpherePoint_mem x hx)]
    exact Prod.ext rfl ht.symm

/-- The closed upper hemisphere maps onto exactly the upper graph sheet. -/
theorem image_upperHemisphere {lower upper : E → ℝ}
    (hboundary : ∀ x, ‖x‖ = 1 → lower x = upper x) :
    graphSphereMap lower upper '' upperHemisphere = graphSheetClosedBall upper := by
  ext ⟨x,t⟩
  constructor
  · rintro ⟨p, hp, he⟩
    rw [graphSphereMap_upper hboundary p hp] at he
    cases he
    exact ⟨sphere_fst_norm_le p, rfl⟩
  · rintro ⟨hx, ht⟩
    refine ⟨upperSpherePoint x hx, upperSpherePoint_mem x hx, ?_⟩
    rw [graphSphereMap_upper hboundary _ (upperSpherePoint_mem x hx)]
    exact Prod.ext rfl ht.symm

theorem graphSheetClosedBall_eq_image (f : E → ℝ) :
    graphSheetClosedBall f = (fun x => (x, f x)) '' Metric.closedBall (0 : E) 1 := by
  ext ⟨x,t⟩
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨x, ?_, Prod.ext rfl ht.symm⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  · rintro ⟨y, hy, he⟩
    cases he
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hy, rfl⟩

/-- The image of the embedded sphere is precisely the union of the two sheets. -/
theorem range_graphSphereMap {lower upper : E → ℝ}
    (hboundary : ∀ x, ‖x‖ = 1 → lower x = upper x) :
    Set.range (graphSphereMap lower upper) =
      graphSheetClosedBall lower ∪ graphSheetClosedBall upper := by
  rw [← image_lowerHemisphere lower upper, ← image_upperHemisphere hboundary,
    ← Set.image_union]
  have hcover : lowerHemisphere ∪ upperHemisphere = (Set.univ : Set (UnitSphere E)) := by
    ext p
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact le_total p.val.snd 0
  rw [hcover, Set.image_univ]

end ExtendibilityPaper.Geometry.MicroRecipe
