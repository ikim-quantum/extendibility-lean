import ExtendibilityPaper.Geometry.TameGrowthPhysicalSheets

/-!
# Small height sheets in a normal-coordinate chart

The displacement estimate for a normal chart gives a sharper estimate for
each small height sheet. The height contributes only its own Lipschitz
constant, and simultaneous disk normalization preserves the result.
-/

noncomputable section
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A sheet with slope at most `1/48` inside an `11/24` normal-coordinate
perturbation has horizontal displacement at most `23/48`. -/
theorem normalChart_sheet_displacement (n : F) (hn : ‖n‖ = 1)
    (G : normalHyperplane n × ℝ → F) {radius depth : ℝ}
    (hG : LipschitzOnWith (11/24 : ℝ≥0) (fun z => G z - normalFrame n hn z)
      (closedBall 0 radius ×ˢ Icc (-depth) depth))
    (w : normalHyperplane n → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall 0 radius))
    (hheight : ∀ v ∈ closedBall 0 radius, |w v| ≤ depth) :
    LipschitzOnWith (23/48 : ℝ≥0)
      (fun v => G (v,w v) - (v : F)) (closedBall 0 radius) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv u hu
  have hpv : (v,w v) ∈ closedBall 0 radius ×ˢ Icc (-depth) depth :=
    ⟨hv, abs_le.mp (hheight v hv)⟩
  have hpu : (u,w u) ∈ closedBall 0 radius ×ˢ Icc (-depth) depth :=
    ⟨hu, abs_le.mp (hheight u hu)⟩
  have hw' : dist (w v) (w u) ≤ (1/48 : ℝ) * dist v u := by
    simpa using hw.dist_le_mul v hv u hu
  have hp : dist (v,w v) (u,w u) ≤ dist v u := by
    rw [Prod.dist_eq]
    exact max_le le_rfl (by nlinarith [dist_nonneg (x := v) (y := u)])
  have hg := (hG.dist_le_mul (v,w v) hpv (u,w u) hpu).trans
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ (11/24 : ℝ≥0)))
  have hdecomp (x : normalHyperplane n) :
      G (x,w x) - (x : F) =
        (G (x,w x) - normalFrame n hn (x,w x)) + w x • n := by
    simp only [normalFrame_apply]
    abel
  rw [hdecomp v, hdecomp u]
  have ht := dist_add_add_le
    (G (v,w v) - normalFrame n hn (v,w v)) (w v • n)
    (G (u,w u) - normalFrame n hn (u,w u)) (w u • n)
  have hn' : dist (w v • n) (w u • n) = dist (w v) (w u) := by
    simp only [dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one]
  rw [hn'] at ht
  simp only [NNReal.coe_div, NNReal.coe_ofNat] at hg ⊢
  linarith

/-- Scaling a proved physical sheet to the unit disk preserves its
half-Lipschitz deviation from the same horizontal isometry. -/
theorem normalChart_normalized_sheet_nearflat (n : F) (hn : ‖n‖ = 1)
    (G : normalHyperplane n × ℝ → F) {radius depth s : ℝ}
    (hG : LipschitzOnWith (11/24 : ℝ≥0) (fun z => G z - normalFrame n hn z)
      (closedBall 0 radius ×ˢ Icc (-depth) depth))
    (hs : 0 < s) (hsr : s ≤ radius) (w : normalHyperplane n → ℝ)
    (hw : LipschitzOnWith (1/48 : ℝ≥0) w (closedBall 0 radius))
    (hheight : ∀ v ∈ closedBall 0 radius, |w v| ≤ depth) :
    LipschitzOnWith (1/2 : ℝ≥0)
      (fun u => s⁻¹ • G (s • u,w (s • u)) - (u : F)) (closedBall 0 1) := by
  have hsheet := (normalChart_sheet_displacement n hn G hG w hw hheight).mono
    (closedBall_subset_closedBall hsr)
  have h := normalizedDiskMap_displacement_lipschitzOnWith
    (fun v => G (v,w v)) (normalHyperplane n).subtypeL 0 0 hs hsheet
  have hhalf := h.weaken (show (23/48 : ℝ≥0) ≤ (1/2 : ℝ≥0) by
    apply NNReal.coe_le_coe.mp
    norm_num)
  simpa only [normalizedDiskMap, zero_add, sub_zero, Submodule.subtypeL_apply] using hhalf

end ExtendibilityPaper.Geometry
