import ExtendibilityPaper.Geometry.RoundSphereTents
import ExtendibilityPaper.Geometry.RoundBallGraphEstimates
import ExtendibilityPaper.Geometry.TameGrowthGlobalChart

/-!
# An actual global extension of the round sphere's normal-offset chart

On the tangent disk of radius `7*S/40` and normal depths at most `S/128`,
the square-root graph has displacement at most `131/320`-Lipschitz from
the fixed normal frame. The explicit nonexpansive box projection then
extends that displacement, producing a global homeomorphism. Its local
formula is the genuine sphere graph plus its outward radial normal offset.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere

variable {d : ℕ} {S : ℝ}

/-- The actual radial normal-offset map of the square-root sphere graph. -/
def offsetMap (hS : 0 < S) (y : Sphere d S)
    (z : normalHyperplane (unitNormal hS y) × ℝ) : Ambient d :=
  RoundBallGraph.spherePoint S (normalHyperplane (unitNormal hS y)).subtypeₗᵢ
      (unitNormal hS y) z.1 +
    z.2 • RoundBallGraph.normalizedNormal S
      (normalHyperplane (unitNormal hS y)).subtypeₗᵢ (unitNormal hS y) z.1

@[simp] theorem offsetMap_zero_horizontal (hS : 0 < S) (y : Sphere d S) (t : ℝ) :
    offsetMap hS y (0, t) = (y : Ambient d) + t • unitNormal hS y := by
  simp only [offsetMap, RoundBallGraph.spherePoint_zero hS.le,
    RoundBallGraph.normalizedNormal_zero hS, radius_smul_unitNormal]

@[simp] theorem offsetMap_zero (hS : 0 < S) (y : Sphere d S) :
    offsetMap hS y 0 = (y : Ambient d) := by
  rw [show (0 : normalHyperplane (unitNormal hS y) × ℝ) = (0, 0) from rfl,
    offsetMap_zero_horizontal, zero_smul, add_zero]

/-- The displacement bound follows directly from the square-root graph:
`1/5` for graph height, `1/5` for tilt, and `3/320` for varying normals. -/
theorem offsetMap_displacement_lipschitzOnWith_sharp (hS : 0 < S) (y : Sphere d S) :
    LipschitzOnWith (131/320 : ℝ≥0)
      (fun z ↦ offsetMap hS y z - normalFrame (unitNormal hS y) (norm_unitNormal hS y) z)
      (closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  let n := unitNormal hS y
  let H := (normalHyperplane n).subtypeₗᵢ
  let P := RoundBallGraph.spherePoint S H n
  let N := RoundBallGraph.normalizedNormal S H n
  have hn : ‖n‖ = 1 := norm_unitNormal hS y
  have hd : ‖(P p.1 - (p.1 : Ambient d)) - (P q.1 - (q.1 : Ambient d))‖ ≤
      (1/5 : ℝ) * ‖p.1-q.1‖ := by
    have hid : (P p.1 - (p.1 : Ambient d)) - (P q.1 - (q.1 : Ambient d)) =
        (RoundBallGraph.capRoot S p.1 - RoundBallGraph.capRoot S q.1) • n := by
      dsimp [P, RoundBallGraph.spherePoint, H]
      module
    rw [hid, norm_smul, hn, mul_one, Real.norm_eq_abs]
    simpa only [dist_eq_norm, Real.norm_eq_abs] using
      RoundBallGraph.capRoot_dist_le hS (le_refl (7*S/40)) hp.1 hq.1
  have hnvar : ‖N p.1-N q.1‖ ≤ (6/(5*S))*‖p.1-q.1‖ := by
    simpa only [dist_eq_norm] using
      RoundBallGraph.normalizedNormal_dist_le hS (le_refl (7*S/40)) H hn hp.1 hq.1
  have hcap : ‖N q.1-n‖ ≤ (1/5:ℝ) :=
    RoundBallGraph.normalizedNormal_tilt_le_one_fifth hS (le_refl (7*S/40)) H hn hq.1
  have ht : |p.2| ≤ S/128 := abs_le.mpr ⟨hp.2.1, hp.2.2⟩
  have ha : ‖p.1-q.1‖ ≤ dist p q := by
    rw [dist_eq_norm]; exact norm_fst_le (p-q)
  have hb : |p.2-q.2| ≤ dist p q := by
    rw [dist_eq_norm]; exact norm_snd_le (p-q)
  have herr : ‖p.2 • (N p.1-N q.1)‖ ≤ (3/320:ℝ)*dist p q := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (S/128)*((6/(5*S))*‖p.1-q.1‖) :=
        mul_le_mul ht hnvar (norm_nonneg _) (by positivity)
      _ = (3/320:ℝ)*‖p.1-q.1‖ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by norm_num)
  have hlast : ‖(p.2-q.2) • (N q.1-n)‖ ≤ (1/5:ℝ)*dist p q := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul hb hcap (norm_nonneg _) (dist_nonneg (x:=p) (y:=q))]
  have hid : (offsetMap hS y p-normalFrame n hn p) -
      (offsetMap hS y q-normalFrame n hn q) =
      ((P p.1-(p.1:Ambient d))-(P q.1-(q.1:Ambient d))) +
      p.2 • (N p.1-N q.1) + (p.2-q.2) • (N q.1-n) := by
    simp only [offsetMap, normalFrame_apply]
    dsimp [P, N, H, n]
    module
  rw [dist_eq_norm, hid]
  have hbnd := (norm_add_le
    (((P p.1-(p.1:Ambient d))-(P q.1-(q.1:Ambient d))) + p.2 • (N p.1-N q.1))
    ((p.2-q.2) • (N q.1-n))).trans (add_le_add (norm_add_le _ _) le_rfl)
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at ⊢
  linarith

/-- A convenient bound shared with the general tame-growth chart API. -/
theorem offsetMap_displacement_lipschitzOnWith (hS : 0 < S) (y : Sphere d S) :
    LipschitzOnWith (11/24 : ℝ≥0)
      (fun z ↦ offsetMap hS y z - normalFrame (unitNormal hS y) (norm_unitNormal hS y) z)
      (closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128)) :=
  (offsetMap_displacement_lipschitzOnWith_sharp hS y).weaken (by
    apply NNReal.coe_le_coe.mp
    norm_num)

/-- Extend the actual chart displacement by the nonexpansive box projection. -/
def offsetAmbientHomeomorph (hS : 0 < S) (y : Sphere d S) : Ambient d ≃ₜ Ambient d :=
  globalNormalChartHomeomorph (unitNormal hS y) (norm_unitNormal hS y)
    0 (radius:=7*S/40) (depth:=S/128) (by positivity) (by positivity)
    (offsetMap hS y) (c:=11/24) (by norm_num)
    (offsetMap_displacement_lipschitzOnWith hS y)

/-- A global coordinate homeomorphism with the actual local normal-offset formula. -/
def offsetCoordinateHomeomorph (hS : 0 < S) (y : Sphere d S) :
    (normalHyperplane (unitNormal hS y) × ℝ) ≃ₜ Ambient d :=
  (normalFrame (unitNormal hS y) (norm_unitNormal hS y)).toHomeomorph.trans
    (offsetAmbientHomeomorph hS y)

theorem offsetCoordinateHomeomorph_eq (hS : 0 < S) (y : Sphere d S)
    {z : normalHyperplane (unitNormal hS y) × ℝ}
    (hz : z ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128)) :
    offsetCoordinateHomeomorph hS y z = offsetMap hS y z :=
  globalNormalChartHomeomorph_eq (unitNormal hS y) (norm_unitNormal hS y)
    0 (by positivity) (by positivity) (offsetMap hS y)
    (by norm_num : (11/24:ℝ≥0)<1) (offsetMap_displacement_lipschitzOnWith hS y) hz

@[simp] theorem offsetCoordinateHomeomorph_center (hS : 0 < S) (y : Sphere d S) :
    offsetCoordinateHomeomorph hS y 0 = (y : Ambient d) := by
  rw [offsetCoordinateHomeomorph_eq hS y, offsetMap_zero]
  exact ⟨mem_closedBall_self (by positivity), by constructor <;> dsimp <;> linarith⟩

theorem offsetAmbientHomeomorph_symm_lipschitz (hS : 0 < S) (y : Sphere d S) :
    LipschitzWith 2 (offsetAmbientHomeomorph hS y).symm := by
  apply (globalNormalChartHomeomorph_symm_lipschitz (unitNormal hS y) (norm_unitNormal hS y)
    0 (by positivity) (by positivity) (offsetMap hS y)
    (by norm_num : (11/24:ℝ≥0)<1) (offsetMap_displacement_lipschitzOnWith hS y)).weaken
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_inv, NNReal.coe_sub (show (11/24:ℝ≥0) ≤ 1 from le_of_lt (by norm_num))]
  norm_num

theorem offsetCoordinateHomeomorph_symm_lipschitz (hS : 0 < S) (y : Sphere d S) :
    LipschitzWith 2 (offsetCoordinateHomeomorph hS y).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  exact (normalFrame_symm_dist_le (unitNormal hS y) (norm_unitNormal hS y) _ _).trans
    ((offsetAmbientHomeomorph_symm_lipschitz hS y).dist_le_mul x z)

theorem offsetCoordinateHomeomorph_symm_apply (hS : 0 < S) (y : Sphere d S)
    {z : normalHyperplane (unitNormal hS y) × ℝ}
    (hz : z ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128)) :
    (offsetCoordinateHomeomorph hS y).symm (offsetMap hS y z) = z := by
  rw [← offsetCoordinateHomeomorph_eq hS y hz, Homeomorph.symm_apply_apply]

theorem offsetCoordinateHomeomorph_image (hS : 0 < S) (y : Sphere d S)
    {A : Set (normalHyperplane (unitNormal hS y) × ℝ)}
    (hA : A ⊆ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128)) :
    (offsetCoordinateHomeomorph hS y) '' A = offsetMap hS y '' A :=
  Set.image_congr (fun _ hz ↦ offsetCoordinateHomeomorph_eq hS y (hA hz))

/-- In particular the genuine offset formula is injective on the entire controlled box. -/
theorem offsetMap_injOn (hS : 0 < S) (y : Sphere d S) :
    Set.InjOn (offsetMap hS y) (closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128)) := by
  intro x hx z hz heq
  apply (offsetCoordinateHomeomorph hS y).injective
  simpa only [offsetCoordinateHomeomorph_eq hS y hx,
    offsetCoordinateHomeomorph_eq hS y hz] using heq

/-- A quantitative inverse estimate for the actual local offset formula. -/
theorem offsetMap_inverse_dist_le (hS : 0 < S) (y : Sphere d S)
    {x z : normalHyperplane (unitNormal hS y) × ℝ}
    (hx : x ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128))
    (hz : z ∈ closedBall 0 (7*S/40) ×ˢ Icc (-(S/128)) (S/128)) :
    dist x z ≤ 2 * dist (offsetMap hS y x) (offsetMap hS y z) := by
  simpa only [offsetCoordinateHomeomorph_symm_apply hS y hx,
    offsetCoordinateHomeomorph_symm_apply hS y hz, NNReal.coe_ofNat] using
    (offsetCoordinateHomeomorph_symm_lipschitz hS y).dist_le_mul
      (offsetMap hS y x) (offsetMap hS y z)

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_displacement_lipschitzOnWith_sharp,
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph_eq,
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetCoordinateHomeomorph_symm_lipschitz,
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_injOn,
      ``ExtendibilityPaper.Geometry.RoundSphere.offsetMap_inverse_dist_le] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
