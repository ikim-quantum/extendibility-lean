import ExtendibilityPaper.Geometry.TameGrowthOffsetChart

/-!
# Actual normal offsets are small perturbations of normal coordinates

The physical collar map has a displacement of Lipschitz constant `11/24`
on the smaller closed coordinate box. Small varying-height sheets have
displacement from horizontal inclusion at most `23/48`, hence less than
one half. Both estimates use the actual curvature-controlled normal field.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {y : N}

namespace LocalBoundaryGraph

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- The horizontal displacement of the actual graph is exactly its scalar
height difference times the fixed central normal. -/
theorem displacement_sub {r : ℝ} (g : f.LocalBoundaryGraph normal y r)
    {v w : normalHyperplane (normal.map y)}
    (hv : v ∈ ball (f.projectedBoundary normal y y) r)
    (hw : w ∈ ball (f.projectedBoundary normal y y) r) :
    (f.boundaryMap (g.map v) - (v : Ambient d)) -
      (f.boundaryMap (g.map w) - (w : Ambient d)) =
      (f.graphHeight normal y g.map v - f.graphHeight normal y g.map w) • normal.map y := by
  have hpv := congrArg Subtype.val (g.projection v hv)
  have hpw := congrArg Subtype.val (g.projection w hw)
  change horizontalProjection (normal.map y) (f.boundaryMap (g.map v)) = (v : Ambient d) at hpv
  change horizontalProjection (normal.map y) (f.boundaryMap (g.map w)) = (w : Ambient d) at hpw
  rw [horizontalProjection_apply] at hpv hpw
  rw [← hpv, ← hpw]
  simp only [graphHeight, inner_sub_right]
  module

omit [IsManifold (𝓡 (d - 1)) ∞ N] in
/-- Removing horizontal inclusion leaves a one-third-Lipschitz graph displacement. -/
theorem displacement_lipschitzOnWith {r : ℝ} (g : f.LocalBoundaryGraph normal y r) :
    LipschitzOnWith (1/3 : ℝ≥0)
      (fun v ↦ f.boundaryMap (g.map v) - (v : Ambient d))
      (ball (f.projectedBoundary normal y y) r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [dist_eq_norm, g.displacement_sub hv hw, norm_smul, normal.norm_one, mul_one]
  exact g.height_lipschitz.dist_le_mul v hv w hw

/-- The graph's actual normal is `2/R`-Lipschitz. -/
theorem normal_lipschitzOnWith {R : ℝ} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    LipschitzOnWith ⟨2/R, by positivity⟩ (normal.map ∘ g.map)
      (ball (f.projectedBoundary normal y y) (R/8)) := by
  exact hc.normalGraph_lipschitzOnWith hR y (convex_ball _ _) isOpen_ball.uniqueDiffOn
    g.smooth g.projection (fun v hv ↦ (g.normal_variation v hv).trans (by norm_num))

/-- On the radius-`R/32` disk the central normal varies by at most `1/16`. -/
theorem normal_variation_small {R : ℝ} (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    {v : normalHyperplane (normal.map y)}
    (hv : v ∈ closedBall (f.projectedBoundary normal y y) (R/32)) :
    ‖normal.map (g.map v) - normal.map y‖ ≤ 1/16 := by
  have hv' : v ∈ ball (f.projectedBoundary normal y y) (R/8) := by
    change dist v _ < R/8
    linarith [mem_closedBall.mp hv]
  have h := (g.normal_lipschitzOnWith hc hR).dist_le_mul v hv'
    (f.projectedBoundary normal y y) (mem_ball_self (by positivity))
  simp only [Function.comp_apply, g.basepoint, dist_eq_norm] at h
  change ‖normal.map (g.map v) - normal.map y‖ ≤ (2/R)*‖v-f.projectedBoundary normal y y‖ at h
  have heq : (2/R)*(R/32) = (1:ℝ)/16 := by field_simp; ring
  apply h.trans
  rw [← heq]
  exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hv) (by positivity)

/-- The actual offset map minus the fixed normal frame is strictly less
than half-Lipschitz on a uniform closed coordinate box. -/
theorem offset_displacement_lipschitzOnWith {R : ℝ}
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R) :
    LipschitzOnWith (11/24 : ℝ≥0)
      (fun z ↦ g.offsetMap z - normalFrame (normal.map y) (normal.norm_one y) z)
      (closedBall (f.projectedBoundary normal y y) (R/32) ×ˢ Icc (-R/32) (R/32)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hsmall {v : normalHyperplane (normal.map y)}
      (hv : v ∈ closedBall (f.projectedBoundary normal y y) (R/32)) :
      v ∈ ball (f.projectedBoundary normal y y) (R/8) := by
    change dist v _ < R/8
    linarith [mem_closedBall.mp hv]
  have hd := g.displacement_lipschitzOnWith.dist_le_mul p.1 (hsmall hp.1) q.1 (hsmall hq.1)
  have hn := (g.normal_lipschitzOnWith hc hR).dist_le_mul p.1 (hsmall hp.1) q.1 (hsmall hq.1)
  have hcap := g.normal_variation_small hc hR hq.1
  have ht : |p.2| ≤ R/32 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
  have ha : ‖p.1-q.1‖ ≤ dist p q := by
    rw [dist_eq_norm]; exact norm_fst_le (p-q)
  have hb : |p.2-q.2| ≤ dist p q := by
    rw [dist_eq_norm]; exact norm_snd_le (p-q)
  have herr : ‖p.2 • (normal.map (g.map p.1) - normal.map (g.map q.1))‖ ≤
      (1/16:ℝ)*dist p q := by
    rw [norm_smul, Real.norm_eq_abs]
    simp only [Function.comp_apply, dist_eq_norm] at hn
    change ‖normal.map (g.map p.1)-normal.map (g.map q.1)‖ ≤ (2/R)*‖p.1-q.1‖ at hn
    calc
      _ ≤ (R/32)*((2/R)*‖p.1-q.1‖) := mul_le_mul ht hn (norm_nonneg _) (by positivity)
      _ = (1/16:ℝ)*‖p.1-q.1‖ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by norm_num)
  have hlast : ‖(p.2-q.2) • (normal.map (g.map q.1)-normal.map y)‖ ≤
      (1/16:ℝ)*dist p q := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul hb hcap (norm_nonneg _) (dist_nonneg (x:=p) (y:=q))]
  have hid : (g.offsetMap p-normalFrame (normal.map y) (normal.norm_one y) p) -
      (g.offsetMap q-normalFrame (normal.map y) (normal.norm_one y) q) =
      ((f.boundaryMap (g.map p.1)-(p.1:Ambient d))-(f.boundaryMap (g.map q.1)-(q.1:Ambient d))) +
      p.2 • (normal.map (g.map p.1)-normal.map (g.map q.1)) +
      (p.2-q.2) • (normal.map (g.map q.1)-normal.map y) := by
    simp only [offsetMap, normalFrame_apply]; module
  rw [dist_eq_norm, hid]
  have hbnd := (norm_add_le
    (((f.boundaryMap (g.map p.1)-(p.1:Ambient d))-(f.boundaryMap (g.map q.1)-(q.1:Ambient d))) +
      p.2 • (normal.map (g.map p.1)-normal.map (g.map q.1)))
    ((p.2-q.2) • (normal.map (g.map q.1)-normal.map y))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] at hd ⊢
  simp only [dist_eq_norm] at hd
  linarith

/-- Adding a small varying height to the normal coordinate preserves a
less-than-half displacement estimate, including a variable slab coordinate.
The height restriction concerns the actual signed normal depth. -/
theorem offset_slab_displacement_lipschitzOnWith {R : ℝ}
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w
      (closedBall (f.projectedBoundary normal y y) (R/32))) :
    LipschitzOnWith (23/48 : ℝ≥0)
      (fun z ↦ g.offsetMap (z.1, w z.1 + z.2) -
        normalFrame (normal.map y) (normal.norm_one y) z)
      {z | z.1 ∈ closedBall (f.projectedBoundary normal y y) (R/32) ∧
        |w z.1 + z.2| ≤ R/32} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hsmall {v : normalHyperplane (normal.map y)}
      (hv : v ∈ closedBall (f.projectedBoundary normal y y) (R/32)) :
      v ∈ ball (f.projectedBoundary normal y y) (R/8) := by
    change dist v _ < R/8
    linarith [mem_closedBall.mp hv]
  have hd := g.displacement_lipschitzOnWith.dist_le_mul p.1 (hsmall hp.1) q.1 (hsmall hq.1)
  have hn := (g.normal_lipschitzOnWith hc hR).dist_le_mul p.1 (hsmall hp.1) q.1 (hsmall hq.1)
  have hcap := g.normal_variation_small hc hR hq.1
  have hweight := hw.dist_le_mul p.1 hp.1 q.1 hq.1
  have ha : ‖p.1-q.1‖ ≤ dist p q := by
    rw [dist_eq_norm]; exact norm_fst_le (p-q)
  have hb : |p.2-q.2| ≤ dist p q := by
    rw [dist_eq_norm]; exact norm_snd_le (p-q)
  have herr : ‖(w p.1+p.2) • (normal.map (g.map p.1) - normal.map (g.map q.1))‖ ≤
      (1/16:ℝ)*dist p q := by
    rw [norm_smul, Real.norm_eq_abs]
    simp only [Function.comp_apply, dist_eq_norm] at hn
    change ‖normal.map (g.map p.1)-normal.map (g.map q.1)‖ ≤ (2/R)*‖p.1-q.1‖ at hn
    calc
      _ ≤ (R/32)*((2/R)*‖p.1-q.1‖) := mul_le_mul hp.2 hn (norm_nonneg _) (by positivity)
      _ = (1/16:ℝ)*‖p.1-q.1‖ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by norm_num)
  have hlast : ‖(p.2-q.2) • (normal.map (g.map q.1)-normal.map y)‖ ≤
      (1/16:ℝ)*dist p q := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul hb hcap (norm_nonneg _) (dist_nonneg (x:=p) (y:=q))]
  have hwterm : ‖(w p.1-w q.1) • normal.map (g.map q.1)‖ ≤ (1/48:ℝ)*dist p q := by
    rw [norm_smul, normal.norm_one, mul_one]
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] at hweight
    exact hweight.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hid : (g.offsetMap (p.1,w p.1+p.2)-normalFrame (normal.map y) (normal.norm_one y) p) -
      (g.offsetMap (q.1,w q.1+q.2)-normalFrame (normal.map y) (normal.norm_one y) q) =
      ((f.boundaryMap (g.map p.1)-(p.1:Ambient d))-(f.boundaryMap (g.map q.1)-(q.1:Ambient d))) +
      (w p.1+p.2) • (normal.map (g.map p.1)-normal.map (g.map q.1)) +
      (w p.1-w q.1) • normal.map (g.map q.1) +
      (p.2-q.2) • (normal.map (g.map q.1)-normal.map y) := by
    simp only [offsetMap, normalFrame_apply]; module
  rw [dist_eq_norm, hid]
  have hbnd := norm_add_le
    ((((f.boundaryMap (g.map p.1)-(p.1:Ambient d))-(f.boundaryMap (g.map q.1)-(q.1:Ambient d))) +
      (w p.1+p.2) • (normal.map (g.map p.1)-normal.map (g.map q.1))) +
      (w p.1-w q.1) • normal.map (g.map q.1))
    ((p.2-q.2) • (normal.map (g.map q.1)-normal.map y))
  have hbnd' := norm_add_le
    (((f.boundaryMap (g.map p.1)-(p.1:Ambient d))-(f.boundaryMap (g.map q.1)-(q.1:Ambient d))) +
      (w p.1+p.2) • (normal.map (g.map p.1)-normal.map (g.map q.1)))
    ((w p.1-w q.1) • normal.map (g.map q.1))
  have hbnd'' := norm_add_le
    ((f.boundaryMap (g.map p.1)-(p.1:Ambient d))-(f.boundaryMap (g.map q.1)-(q.1:Ambient d)))
    ((w p.1+p.2) • (normal.map (g.map p.1)-normal.map (g.map q.1)))
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] at hd ⊢
  simp only [dist_eq_norm] at hd
  linarith

/-- The physical slab map cannot shrink product-coordinate distances by
more than a factor of two. This is the two-radius buffer estimate. -/
theorem offset_slab_inverse_dist_bound {R : ℝ}
    (g : f.LocalBoundaryGraph normal y (R/8))
    (hc : f.CurvatureBound normal R) (hR : 0 < R)
    (w : normalHyperplane (normal.map y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w
      (closedBall (f.projectedBoundary normal y y) (R/32)))
    {p q : normalHyperplane (normal.map y) × ℝ}
    (hp : p.1 ∈ closedBall (f.projectedBoundary normal y y) (R/32) ∧ |w p.1+p.2| ≤ R/32)
    (hq : q.1 ∈ closedBall (f.projectedBoundary normal y y) (R/32) ∧ |w q.1+q.2| ≤ R/32) :
    dist p q ≤ 2 * dist (g.offsetMap (p.1,w p.1+p.2)) (g.offsetMap (q.1,w q.1+q.2)) := by
  let F := normalFrame (normal.map y) (normal.norm_one y)
  let P := g.offsetMap (p.1,w p.1+p.2)
  let Q := g.offsetMap (q.1,w q.1+q.2)
  have herror := (g.offset_slab_displacement_lipschitzOnWith hc hR w hw).dist_le_mul p hp q hq
  have hframe : dist p q ≤ dist (F p) (F q) := by
    simpa only [F, ContinuousLinearEquiv.symm_apply_apply] using
      normalFrame_symm_dist_le (normal.map y) (normal.norm_one y) (F p) (F q)
  have htriangle : dist (F p) (F q) ≤ dist P Q + dist (P-F p) (Q-F q) := by
    simp only [dist_eq_norm]
    calc
      _ = ‖(P-Q)-((P-F p)-(Q-F q))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at herror
  change dist (P-F p) (Q-F q) ≤ (23/48:ℝ)*dist p q at herror
  change dist p q ≤ 2*dist P Q
  linarith [dist_nonneg (x:=p) (y:=q)]

end LocalBoundaryGraph
end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offset_displacement_lipschitzOnWith,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offset_slab_displacement_lipschitzOnWith,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.LocalBoundaryGraph.offset_slab_inverse_dist_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
