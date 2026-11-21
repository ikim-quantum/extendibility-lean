import ExtendibilityPaper.Geometry.RoundSphereOffsetChart
import ExtendibilityPaper.Geometry.TameGrowthChartMargins

/-!
# Actual shifted-chart inverse margins on a round sphere

The physical chart is the global extension of the genuine radial-offset
formula. A height function with slope at most `1/48` can be absorbed into
the vertical coordinate while preserving an inverse bound of two on the
controlled disk and depth. No inverse estimate for the shifted chart is
assumed.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere

variable {d : ℕ} {S : ℝ}

/-- A slowly varying shift of the vertical coordinate keeps the actual
offset chart within half a Lipschitz unit of the fixed normal frame. -/
theorem offsetMap_slab_displacement_lipschitzOnWith (hS : 0 < S) (y : Sphere d S)
    (w : normalHyperplane (unitNormal hS y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall 0 (7*S/40))) :
    LipschitzOnWith (563/1152 : ℝ≥0)
      (fun z ↦ offsetMap hS y (z.1,w z.1+z.2) -
        normalFrame (unitNormal hS y) (norm_unitNormal hS y) z)
      {z | z.1 ∈ closedBall 0 (7*S/40) ∧ |w z.1+z.2| ≤ S/128} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  let shift (z : normalHyperplane (unitNormal hS y) × ℝ) := (z.1,w z.1+z.2)
  let F := normalFrame (unitNormal hS y) (norm_unitNormal hS y)
  let D (z : normalHyperplane (unitNormal hS y) × ℝ) := offsetMap hS y z-F z
  have ha : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have hb : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  have hweight : dist (w p.1) (w q.1) ≤ (1/48:ℝ)*dist p q := by
    have h := hw.dist_le_mul p.1 hp.1 q.1 hq.1
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hshift : dist (shift p) (shift q) ≤ (49/48:ℝ)*dist p q := by
    rw [Prod.dist_eq]
    apply max_le
    · dsimp [shift]
      linarith [dist_nonneg (x:=p) (y:=q)]
    · have h := dist_add_add_le (w p.1) p.2 (w q.1) q.2
      change dist (w p.1+p.2) (w q.1+q.2) ≤ _
      linarith
  have hbox (z : normalHyperplane (unitNormal hS y) × ℝ)
      (hz : z.1 ∈ closedBall 0 (7*S/40) ∧ |w z.1+z.2| ≤ S/128) :
      shift z ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128) :=
    ⟨hz.1,abs_le.mp hz.2⟩
  have herror : dist (D (shift p)) (D (shift q)) ≤ (539/1152:ℝ)*dist p q := by
    have h := (offsetMap_displacement_lipschitzOnWith hS y).dist_le_mul
      (shift p) (hbox p hp) (shift q) (hbox q hq)
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at h
    change dist (D (shift p)) (D (shift q)) ≤ (11/24:ℝ)*dist (shift p) (shift q) at h
    linarith
  have hnormal : dist (w p.1 • unitNormal hS y) (w q.1 • unitNormal hS y) ≤
      (1/48:ℝ)*dist p q := by
    simpa only [dist_eq_norm, ← sub_smul, norm_smul, norm_unitNormal, mul_one,
      Real.norm_eq_abs] using hweight
  have heq (z : normalHyperplane (unitNormal hS y) × ℝ) :
      offsetMap hS y (shift z)-F z = D (shift z)+w z.1 • unitNormal hS y := by
    simp only [D,F,shift,normalFrame_apply]
    module
  change dist (offsetMap hS y (shift p)-F p) (offsetMap hS y (shift q)-F q) ≤ _
  rw [heq,heq]
  have htriangle := dist_add_add_le (D (shift p)) (w p.1 • unitNormal hS y)
    (D (shift q)) (w q.1 • unitNormal hS y)
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at ⊢
  linarith

/-- The actual radial-offset map in coordinates based at the graph has
inverse distortion at most two throughout the controlled slab. -/
theorem offsetMap_slab_inverse_dist_bound (hS : 0 < S) (y : Sphere d S)
    (w : normalHyperplane (unitNormal hS y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall 0 (7*S/40)))
    {p q : normalHyperplane (unitNormal hS y) × ℝ}
    (hp : p.1 ∈ closedBall 0 (7*S/40) ∧ |w p.1+p.2| ≤ S/128)
    (hq : q.1 ∈ closedBall 0 (7*S/40) ∧ |w q.1+q.2| ≤ S/128) :
    dist p q ≤ 2*dist (offsetMap hS y (p.1,w p.1+p.2))
      (offsetMap hS y (q.1,w q.1+q.2)) := by
  let F := normalFrame (unitNormal hS y) (norm_unitNormal hS y)
  let P := offsetMap hS y (p.1,w p.1+p.2)
  let Q := offsetMap hS y (q.1,w q.1+q.2)
  have herror := (offsetMap_slab_displacement_lipschitzOnWith hS y w hw).dist_le_mul p hp q hq
  have hframe : dist p q ≤ dist (F p) (F q) := by
    simpa only [F,ContinuousLinearEquiv.symm_apply_apply] using
      normalFrame_symm_dist_le (unitNormal hS y) (norm_unitNormal hS y) (F p) (F q)
  have htriangle : dist (F p) (F q) ≤ dist P Q+dist (P-F p) (Q-F q) := by
    simp only [dist_eq_norm]
    calc
      _ = ‖(P-Q)-((P-F p)-(Q-F q))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  norm_num only [NNReal.coe_div,NNReal.coe_ofNat] at herror
  change dist (P-F p) (Q-F q) ≤ (563/1152:ℝ)*dist p q at herror
  change dist p q ≤ 2*dist P Q
  linarith [dist_nonneg (x:=p) (y:=q)]

/-- The quantitative slab hypothesis used for physical two-micro margins
holds for the actual round-sphere coordinate homeomorphism. -/
theorem offsetCoordinateHomeomorph_slabInverseBound (hS : 0 < S) (y : Sphere d S)
    (w : normalHyperplane (unitNormal hS y) → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall 0 (7*S/40))) :
    TameGrowth.SlabInverseBound (offsetCoordinateHomeomorph hS y) w 0 (7*S/40) (S/128) := by
  intro p q hpbase hpdepth hqbase hqdepth
  have hpbox : (p.1,w p.1+p.2) ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128) :=
    ⟨hpbase,abs_le.mp hpdepth⟩
  have hqbox : (q.1,w q.1+q.2) ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128) :=
    ⟨hqbase,abs_le.mp hqdepth⟩
  rw [offsetCoordinateHomeomorph_eq hS y hpbox,offsetCoordinateHomeomorph_eq hS y hqbox]
  exact offsetMap_slab_inverse_dist_bound hS y w hw ⟨hpbase,hpdepth⟩ ⟨hqbase,hqdepth⟩

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_slab_displacement_lipschitzOnWith,
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_slab_inverse_dist_bound,
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph_slabInverseBound] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
