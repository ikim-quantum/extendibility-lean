import ExtendibilityPaper.Geometry.TameGrowthGraphNormal
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Quantitative distances in normal-offset coordinates

On a quarter-cap graph with curvature radius `R`, the normal-offset map on
signed depths at most `R / 16` is four-Lipschitz and has inverse distance
bound sixteen.  These estimates compare the product maximum metric with
physical ambient distance, without assuming image-ball containment.
-/

noncomputable section
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry

section Normed

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem offset_normal_error_le {R : ℝ} (hR : 0 < R) {s : Set V} {n : V → E}
    (hn : LipschitzOnWith ⟨2 / R, by positivity⟩ n s)
    {p q : V × ℝ} (hp : p ∈ s ×ˢ Set.Icc (-R / 16) (R / 16))
    (hq : q ∈ s ×ˢ Set.Icc (-R / 16) (R / 16)) :
    ‖p.2 • (n q.1 - n p.1)‖ ≤ ‖p.1 - q.1‖ / 8 := by
  have hnormal : ‖n q.1 - n p.1‖ ≤ (2 / R) * ‖p.1 - q.1‖ := by
    have h := hn.dist_le_mul p.1 hp.1 q.1 hq.1
    simp only [dist_eq_norm] at h
    change ‖n p.1 - n q.1‖ ≤ (2 / R) * ‖p.1 - q.1‖ at h
    rwa [norm_sub_rev] at h
  have ht : |p.2| ≤ R / 16 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |p.2| * ‖n q.1 - n p.1‖ ≤ (R / 16) * ((2 / R) * ‖p.1 - q.1‖) :=
      mul_le_mul ht hnormal (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

/-- Forward distance control needs only the graph and normal Lipschitz
bounds and unit length of the normal. -/
theorem normalOffsetGraph_lipschitzOnWith {R : ℝ} (hR : 0 < R)
    {s : Set V} {g n : V → E} (hg : LipschitzOnWith 2 g s)
    (hn : LipschitzOnWith ⟨2 / R, by positivity⟩ n s)
    (hunit : ∀ v ∈ s, ‖n v‖ = 1) :
    LipschitzOnWith 4 (fun z : V × ℝ => g z.1 + z.2 • n z.1)
      (s ×ˢ Set.Icc (-R / 16) (R / 16)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hgraph : ‖g p.1 - g q.1‖ ≤ 2 * ‖p.1 - q.1‖ := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using hg.dist_le_mul p.1 hp.1 q.1 hq.1
  have herr := offset_normal_error_le hR hn hp hq
  have hdiff : (g p.1 + p.2 • n p.1) - (g q.1 + q.2 • n q.1) =
      (g p.1 - g q.1) + (p.2 - q.2) • n q.1 - p.2 • (n q.1 - n p.1) := by module
  have hdist : ‖(g p.1 + p.2 • n p.1) - (g q.1 + q.2 • n q.1)‖ ≤
      2 * ‖p.1 - q.1‖ + |p.2 - q.2| + ‖p.1 - q.1‖ / 8 := by
    calc
      _ = ‖(g p.1 - g q.1) + (p.2 - q.2) • n q.1 - p.2 • (n q.1 - n p.1)‖ := by
        rw [hdiff]
      _ ≤ (‖g p.1 - g q.1‖ + ‖(p.2 - q.2) • n q.1‖) +
          ‖p.2 • (n q.1 - n p.1)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, hunit q.1 hq.1, mul_one]
        exact add_le_add (add_le_add hgraph le_rfl) herr
  have ha : ‖p.1 - q.1‖ ≤ dist p q := by
    rw [dist_eq_norm]
    exact norm_fst_le (p - q)
  have hb : |p.2 - q.2| ≤ dist p q := by
    rw [dist_eq_norm]
    exact norm_snd_le (p - q)
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  change ‖(g p.1 + p.2 • n p.1) - (g q.1 + q.2 • n q.1)‖ ≤ 4 * ‖p - q‖
  rw [dist_eq_norm] at ha hb
  linarith [norm_nonneg (p - q)]

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inverse distance control for the actual normal-offset formula. -/
theorem normalOffsetGraph_inverse_dist_bound {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    {R : ℝ} (hR : 0 < R) {s : Set (normalHyperplane n₀)}
    {g n : normalHyperplane n₀ → E}
    (hproj : Set.EqOn (fun v => projectionToHyperplane n₀ hn₀ (g v)) id s)
    (hg : LipschitzOnWith 2 g s)
    (hn : LipschitzOnWith ⟨2 / R, by positivity⟩ n s)
    (hunit : ∀ v ∈ s, ‖n v‖ = 1)
    (hcap : ∀ v ∈ s, ‖n v - n₀‖ ≤ 1 / 4)
    {p q : normalHyperplane n₀ × ℝ}
    (hp : p ∈ s ×ˢ Set.Icc (-R / 16) (R / 16))
    (hq : q ∈ s ×ˢ Set.Icc (-R / 16) (R / 16)) :
    dist p q ≤ 16 * dist (g p.1 + p.2 • n p.1) (g q.1 + q.2 • n q.1) := by
  let P := projectionToHyperplane n₀ hn₀
  let Δ := (g p.1 + p.2 • n p.1) - (g q.1 + q.2 • n q.1)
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
  have hgraph : ‖g q.1 - g p.1‖ ≤ 2 * ‖p.1 - q.1‖ := by
    simpa only [dist_eq_norm, NNReal.coe_ofNat, norm_sub_rev] using
      hg.dist_le_mul p.1 hp.1 q.1 hq.1
  have herror := offset_normal_error_le hR hn hp hq
  have hdiff : g p.1 - g q.1 =
      Δ + (q.2 - p.2) • n q.1 + p.2 • (n q.1 - n p.1) := by
    dsimp [Δ]
    module
  have hhorizontal : ‖p.1 - q.1‖ ≤ ‖Δ‖ + |p.2 - q.2| / 4 + ‖p.1 - q.1‖ / 8 := by
    calc
      ‖p.1 - q.1‖ = ‖P (g p.1 - g q.1)‖ := by rw [hPgraph]
      _ = ‖P Δ + (q.2 - p.2) • P (n q.1) + P (p.2 • (n q.1 - n p.1))‖ := by
        rw [hdiff, map_add, map_add, map_smul]
      _ ≤ (‖P Δ‖ + ‖(q.2 - p.2) • P (n q.1)‖) +
          ‖P (p.2 • (n q.1 - n p.1))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        apply add_le_add
        · apply add_le_add (projectionToHyperplane_norm_le n₀ hn₀ Δ)
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          nlinarith [mul_le_mul_of_nonneg_left hPnormal (abs_nonneg (p.2 - q.2))]
        · exact (projectionToHyperplane_norm_le n₀ hn₀ _).trans herror
  have hverticalEq : (p.2 - q.2) • n q.1 =
      Δ + (g q.1 - g p.1) + p.2 • (n q.1 - n p.1) := by
    dsimp [Δ]
    module
  have hvertical : |p.2 - q.2| ≤ ‖Δ‖ + 2 * ‖p.1 - q.1‖ + ‖p.1 - q.1‖ / 8 := by
    calc
      |p.2 - q.2| = ‖(p.2 - q.2) • n q.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, hunit q.1 hq.1, mul_one]
      _ = ‖Δ + (g q.1 - g p.1) + p.2 • (n q.1 - n p.1)‖ := by rw [hverticalEq]
      _ ≤ (‖Δ‖ + ‖g q.1 - g p.1‖) + ‖p.2 • (n q.1 - n p.1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add le_rfl hgraph) herror
  rw [Prod.dist_eq, max_le_iff]
  simp only [dist_eq_norm, Real.norm_eq_abs]
  change ‖p.1 - q.1‖ ≤ 16 * ‖Δ‖ ∧ |p.2 - q.2| ≤ 16 * ‖Δ‖
  constructor <;> nlinarith [norm_nonneg Δ]

/-- The restricted normal-offset map has a quantitative inverse on its image. -/
theorem normalOffsetGraph_antilipschitzWith {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    {R : ℝ} (hR : 0 < R) {s : Set (normalHyperplane n₀)}
    {g n : normalHyperplane n₀ → E}
    (hproj : Set.EqOn (fun v => projectionToHyperplane n₀ hn₀ (g v)) id s)
    (hg : LipschitzOnWith 2 g s)
    (hn : LipschitzOnWith ⟨2 / R, by positivity⟩ n s)
    (hunit : ∀ v ∈ s, ‖n v‖ = 1)
    (hcap : ∀ v ∈ s, ‖n v - n₀‖ ≤ 1 / 4) :
    AntilipschitzWith 16 (fun z : s ×ˢ Set.Icc (-R / 16) (R / 16) =>
      g z.val.1 + z.val.2 • n z.val.1) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  exact normalOffsetGraph_inverse_dist_bound hn₀ hR hproj hg hn hunit hcap
    p.property q.property

/-- The same collar bounds in physical normal-frame coordinates. The
maximum product norm costs at most a factor two in the inverse estimate. -/
theorem normalOffsetGraph_frame_dist_bounds {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    {R : ℝ} (hR : 0 < R) {s : Set (normalHyperplane n₀)}
    {g n : normalHyperplane n₀ → E}
    (hproj : Set.EqOn (fun v => projectionToHyperplane n₀ hn₀ (g v)) id s)
    (hg : LipschitzOnWith 2 g s)
    (hn : LipschitzOnWith ⟨2 / R, by positivity⟩ n s)
    (hunit : ∀ v ∈ s, ‖n v‖ = 1)
    (hcap : ∀ v ∈ s, ‖n v - n₀‖ ≤ 1 / 4)
    {p q : normalHyperplane n₀ × ℝ}
    (hp : p ∈ s ×ˢ Set.Icc (-R / 16) (R / 16))
    (hq : q ∈ s ×ˢ Set.Icc (-R / 16) (R / 16)) :
    dist (g p.1 + p.2 • n p.1) (g q.1 + q.2 • n q.1) ≤
        4 * dist (normalFrame n₀ hn₀ p) (normalFrame n₀ hn₀ q) ∧
      dist (normalFrame n₀ hn₀ p) (normalFrame n₀ hn₀ q) ≤
        32 * dist (g p.1 + p.2 • n p.1) (g q.1 + q.2 • n q.1) := by
  have hlower : dist p q ≤ dist (normalFrame n₀ hn₀ p) (normalFrame n₀ hn₀ q) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      normalFrame_symm_dist_le n₀ hn₀ (normalFrame n₀ hn₀ p) (normalFrame n₀ hn₀ q)
  have hupper := normalFrame_dist_le n₀ hn₀ p q
  have hforward := (normalOffsetGraph_lipschitzOnWith hR hg hn hunit).dist_le_mul p hp q hq
  have hinverse := normalOffsetGraph_inverse_dist_bound hn₀ hR hproj hg hn hunit hcap hp hq
  norm_num only [NNReal.coe_ofNat] at hforward
  constructor <;> linarith

/-- The restricted offset chart is a topological embedding as a consequence
of the two quantitative distance estimates. -/
theorem normalOffsetGraph_isEmbedding {n₀ : E} (hn₀ : ‖n₀‖ = 1)
    {R : ℝ} (hR : 0 < R) {s : Set (normalHyperplane n₀)}
    {g n : normalHyperplane n₀ → E}
    (hproj : Set.EqOn (fun v => projectionToHyperplane n₀ hn₀ (g v)) id s)
    (hg : LipschitzOnWith 2 g s)
    (hn : LipschitzOnWith ⟨2 / R, by positivity⟩ n s)
    (hunit : ∀ v ∈ s, ‖n v‖ = 1)
    (hcap : ∀ v ∈ s, ‖n v - n₀‖ ≤ 1 / 4) :
    Topology.IsEmbedding (fun z : s ×ˢ Set.Icc (-R / 16) (R / 16) =>
      g z.val.1 + z.val.2 • n z.val.1) := by
  apply (normalOffsetGraph_antilipschitzWith hn₀ hR hproj hg hn hunit hcap).isEmbedding
  have hf : LipschitzWith 4 (fun z : s ×ˢ Set.Icc (-R / 16) (R / 16) =>
      g z.val.1 + z.val.2 • n z.val.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    exact (normalOffsetGraph_lipschitzOnWith hR hg hn hunit).dist_le_mul
      p.val p.property q.val q.property
  exact hf.continuous

end InnerProduct

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]

namespace ImmersedRegion

/-- The normal-offset chart of an actual smooth graph is four-Lipschitz. -/
theorem CurvatureBound.normalOffsetGraph_lipschitzOnWith
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    (hcap : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 2) :
    LipschitzOnWith 4 (fun z : normalHyperplane (normal.map y) × ℝ =>
      f.boundaryMap (g z.1) + z.2 • normal.map (g z.1))
      (s ×ˢ Set.Icc (-R / 16) (R / 16)) := by
  exact ExtendibilityPaper.Geometry.normalOffsetGraph_lipschitzOnWith
    (g := f.boundaryMap ∘ g) (n := normal.map ∘ g) hR
    (f.ambientGraph_lipschitzOnWith_two normal y hs hu hg hproj hcap)
    (hcurvature.normalGraph_lipschitzOnWith hR y hs hu hg hproj hcap)
    (fun v _ => normal.norm_one (g v))

/-- The actual normal-offset chart has inverse distance bound sixteen. -/
theorem CurvatureBound.normalOffsetGraph_inverse_dist_bound
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    (hcap : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 4)
    {p q : normalHyperplane (normal.map y) × ℝ}
    (hp : p ∈ s ×ˢ Set.Icc (-R / 16) (R / 16))
    (hq : q ∈ s ×ˢ Set.Icc (-R / 16) (R / 16)) :
    dist p q ≤ 16 * dist (f.boundaryMap (g p.1) + p.2 • normal.map (g p.1))
      (f.boundaryMap (g q.1) + q.2 • normal.map (g q.1)) := by
  have hhalf : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 2 := by
    intro v hv
    linarith [hcap v hv]
  exact ExtendibilityPaper.Geometry.normalOffsetGraph_inverse_dist_bound (normal.norm_one y) hR
    hproj (f.ambientGraph_lipschitzOnWith_two normal y hs hu hg hproj hhalf)
    (hcurvature.normalGraph_lipschitzOnWith hR y hs hu hg hproj hhalf)
    (fun v _ => normal.norm_one (g v)) hcap hp hq

/-- The induced chart on its actual parameter domain has a Lipschitz inverse
on its image. -/
theorem CurvatureBound.normalOffsetGraph_antilipschitzWith
    {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
    (hcurvature : f.CurvatureBound normal R) (hR : 0 < R) (y : N)
    {s : Set (normalHyperplane (normal.map y))} {g : normalHyperplane (normal.map y) → N}
    (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn 𝓘(ℝ, normalHyperplane (normal.map y)) (𝓡 (d - 1)) ∞ g s)
    (hproj : Set.EqOn (f.projectedBoundary normal y ∘ g) id s)
    (hcap : ∀ v ∈ s, ‖normal.map (g v) - normal.map y‖ ≤ 1 / 4) :
    AntilipschitzWith 16 (fun z : s ×ˢ Set.Icc (-R / 16) (R / 16) =>
      f.boundaryMap (g z.val.1) + z.val.2 • normal.map (g z.val.1)) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  exact hcurvature.normalOffsetGraph_inverse_dist_bound hR y hs hu hg hproj hcap
    p.property q.property

end ImmersedRegion
end ExtendibilityPaper.Geometry
