import ExtendibilityPaper.Geometry.RoundSphereGraph
import ExtendibilityPaper.Geometry.RoundSpherePartition
import ExtendibilityPaper.Geometry.TameGrowthLocalSchedule

/-!
# Isolated coordinate layers and scheduled sheets on a round sphere

The full closed coordinate disk has chord radius at most twice its parameter
radius. Separated colors therefore isolate the actual spherical tents, so
each scheduled lens has a strictly positive interior gap and zero boundary
gap. Global normalized-weight estimates also control the sheets throughout
the larger coordinate box.
-/

noncomputable section
open Set Finset Metric
open scoped NNReal

namespace ExtendibilityPaper.Geometry.RoundSphere

variable {d : ℕ} {S a : ℝ} {I : Type*} [Fintype I] {n : ℕ}

theorem capMap_dist_center_le (hS : 0 < S) (y : Sphere d S)
    {v : normalHyperplane (unitNormal hS y)} (hv : ‖v‖ ≤ 7*S/40) :
    dist (capMap hS y v) y ≤ 2*‖v‖ := by
  have h := (capMap_lipschitzOn hS y le_rfl).dist_le_mul v
    (mem_closedBall_zero_iff.mpr hv) 0 (mem_closedBall_zero_iff.mpr (by simp only [norm_zero]; positivity))
  rw [capMap_zero, dist_zero_right] at h
  norm_num at h
  simp only [Submodule.norm_coe] at h
  nlinarith [norm_nonneg v]

variable (hS : 0 < S) (center : I → Sphere d S) (color : I → Fin n)

omit [Fintype I] in
/-- Every other tent of the same color vanishes on the entire closed disk. -/
theorem tentFamily_sameColor_eq_zero_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a ≤ 7*S/40)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j))
    (i : I) {v : normalHyperplane (unitNormal hS (center i))}
    (hv : v ∈ closedBall 0 (2*a)) {j : I} (hji : j ≠ i)
    (hcolor : color j = color i) :
    tentFamily hS center (2*a) j (capMap hS (center i) v) = 0 := by
  by_contra hne
  have hv' := mem_closedBall_zero_iff.mp hv
  have hi := capMap_dist_center_le hS (center i) (hv'.trans hsmall)
  have hpos : 0 < tent hS (center j) (2*a) (capMap hS (center i) v) :=
    lt_of_le_of_ne (tent_nonneg _ _ _ _) (Ne.symm hne)
  have hj := dist_lt_two_mul_of_tent_pos hS (center j) hpos
  have htriangle := dist_triangle (center i) (capMap hS (center i) v) (center j)
  rw [dist_comm (center i) (capMap hS (center i) v)] at htriangle
  have hfar := hsep i j hji.symm hcolor.symm
  linarith

/-- On its closed disk the whole color layer equals its individual weight. -/
theorem tentFamily_layer_eq_single_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a ≤ 7*S/40)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j))
    (i : I) {v : normalHyperplane (unitNormal hS (center i))}
    (hv : v ∈ closedBall 0 (2*a)) :
    TameGrowth.normalizedLayerWeight (tentFamily hS center (2*a)) color
      (color i).val (capMap hS (center i) v) =
      normalizedWeight (tentFamily hS center (2*a)) i (capMap hS (center i) v) := by
  apply TameGrowth.normalizedLayerWeight_eq_of_others_zero _ color _ i _ rfl
  intro j hc hji
  exact tentFamily_sameColor_eq_zero_on_closedDisk hS center color ha hsmall hsep i hv
    hji (Fin.ext hc)

theorem tentFamily_normalized_pos_on_disk (hsmall : 2*a < S)
    (i : I) {v : normalHyperplane (unitNormal hS (center i))}
    (hv : v ∈ ball 0 (2*a)) :
    0 < normalizedWeight (tentFamily hS center (2*a)) i (capMap hS (center i) v) := by
  let q := tentFamily hS center (2*a)
  have hqi : 0 < q i (capMap hS (center i) v) :=
    (tent_pos_iff_mem_capMap_disk hS (center i) hsmall _).mpr ⟨v, hv, rfl⟩
  have htotal : 0 < weightTotal q (capMap hS (center i) v) :=
    hqi.trans_le (Finset.single_le_sum
      (fun j _ ↦ tent_nonneg hS (center j) (2*a) _) (Finset.mem_univ i))
  exact div_pos hqi htotal

omit [Fintype I] in
/-- The positive support is exactly the actual northern graph disk. -/
theorem tentFamily_support_eq_capMap_disk (hsmall : 2*a < S) (i : I) :
    Function.support (tentFamily hS center (2*a) i) =
      capMap hS (center i) '' ball 0 (2*a) := by
  ext x
  change tent hS (center i) (2*a) x ≠ 0 ↔ _
  rw [← tent_pos_iff_mem_capMap_disk hS (center i) hsmall x]
  constructor
  · intro hne
    exact lt_of_le_of_ne (tent_nonneg hS (center i) (2*a) x) (Ne.symm hne)
  · exact ne_of_gt

/-- Normalization preserves the precise open graph disk. -/
theorem tentFamily_normalized_support_eq_capMap_disk (hsmall : 2*a < S)
    (htotal : ∀ x, 0 < weightTotal (tentFamily hS center (2*a)) x) (i : I) :
    Function.support (normalizedWeight (tentFamily hS center (2*a)) i) =
      capMap hS (center i) '' ball 0 (2*a) := by
  rw [support_normalizedWeight _ i htotal, tentFamily_support_eq_capMap_disk hS center hsmall i]

open TameGrowth

theorem tentFamily_schedule_gap_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a ≤ 7*S/40)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j))
    (growth micro : ℝ) (i : I) {v : normalHyperplane (unitNormal hS (center i))}
    (hv : v ∈ closedBall 0 (2*a)) :
    upperSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) -
    lowerSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) =
    (growth + 4*n*micro) * normalizedWeight (tentFamily hS center (2*a)) i
      (capMap hS (center i) v) := by
  rw [upper_sub_lower, tentFamily_layer_eq_single_on_closedDisk hS center color ha hsmall hsep i hv]

theorem tentFamily_schedule_ordered_on_closedDisk
    (ha : 0 < a) (hsmall : 2*a ≤ 7*S/40)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j))
    {growth micro : ℝ} (hamplitude : 0 ≤ growth + 4*n*micro)
    (i : I) {v : normalHyperplane (unitNormal hS (center i))}
    (hv : v ∈ closedBall 0 (2*a)) :
    lowerSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) ≤
    upperSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) := by
  apply sub_nonneg.mp
  rw [tentFamily_schedule_gap_on_closedDisk hS center color ha hsmall hsep growth micro i hv]
  exact mul_nonneg hamplitude (normalizedWeight_nonneg _ (fun j x ↦ tent_nonneg hS (center j) _ x) _ _)

theorem tentFamily_schedule_strict_on_disk
    (ha : 0 < a) (hsmall : 2*a ≤ 7*S/40)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j))
    {growth micro : ℝ} (hamplitude : 0 < growth + 4*n*micro)
    (i : I) {v : normalHyperplane (unitNormal hS (center i))}
    (hv : v ∈ ball 0 (2*a)) :
    lowerSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) <
    upperSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) := by
  apply sub_pos.mp
  rw [tentFamily_schedule_gap_on_closedDisk hS center color ha hsmall hsep growth micro i
    (ball_subset_closedBall hv)]
  exact mul_pos hamplitude (tentFamily_normalized_pos_on_disk hS center (by linarith) i hv)

theorem tentFamily_schedule_eq_on_sphere
    (ha : 0 < a) (hsmall : 2*a ≤ 7*S/40)
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*a ≤ dist (center i) (center j))
    (growth micro : ℝ) (i : I) {v : normalHyperplane (unitNormal hS (center i))}
    (hv : v ∈ sphere 0 (2*a)) :
    upperSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) =
    lowerSurface n growth micro (normalizedLayerWeight (tentFamily hS center (2*a)) color)
      (color i).val (capMap hS (center i) v) := by
  apply surfaces_agree_off_support
  rw [tentFamily_layer_eq_single_on_closedDisk hS center color ha hsmall hsep i
    (sphere_subset_closedBall hv)]
  have hv' : ‖v‖ = 2*a := mem_sphere_zero_iff_norm.mp hv
  unfold normalizedWeight tentFamily
  rw [tent_capMap hS (center i) (2*a) (by linarith), hv', sub_self, max_self, zero_div]

/-- Pullback through the actual spherical chart costs at most a factor two. -/
theorem normalized_height_lipschitzOnWith
    (y : Sphere d S) (q : I → Sphere d S → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (k : ℕ) :
    LipschitzOnWith ⟨(growth + 4*n*micro) * (8*(m:ℝ)/c), by positivity⟩
      (TameGrowth.height n growth micro (normalizedLayerWeight q color) k ∘ capMap hS y)
      (closedBall 0 (7*S/40)) := by
  have h := (TameGrowth.normalized_height_lipschitz q hc hq htotal hLip hoverlap color
    hgrowth hmicro k).comp_lipschitzOnWith (capMap_lipschitzOn hS y le_rfl)
  apply h.weaken
  change ((growth + 4*n*micro) * (4*(m:ℝ)/c)) * (6/5:ℝ) ≤
    (growth + 4*n*micro) * (8*(m:ℝ)/c)
  have hp : 0 ≤ (growth + 4*n*micro) * ((m:ℝ)/c) := by positivity
  calc
    _ = (24/5:ℝ) * ((growth + 4*n*micro) * ((m:ℝ)/c)) := by ring
    _ ≤ 8 * ((growth + 4*n*micro) * ((m:ℝ)/c)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hp
    _ = _ := by ring

/-- Constant shifts and the microscopic sheet buffers do not change slope. -/
theorem normalized_shifted_surfaces_lipschitzOnWith
    (y : Sphere d S) (q : I → Sphere d S → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro)
    (start : ℝ) (k : ℕ) {K : ℝ≥0}
    (hslope : (growth + 4*n*micro) * (8*(m:ℝ)/c) ≤ K) :
    LipschitzOnWith K
      (fun v ↦ start + lowerSurface n growth micro (normalizedLayerWeight q color) k (capMap hS y v))
      (closedBall 0 (7*S/40)) ∧
    LipschitzOnWith K
      (fun v ↦ start + upperSurface n growth micro (normalizedLayerWeight q color) k (capMap hS y v))
      (closedBall 0 (7*S/40)) := by
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    have h := (normalized_height_lipschitzOnWith hS color y q hc hq htotal hLip hoverlap
      hgrowth hmicro k).weaken hslope
    simpa only [dist_add_left, lowerSurface, dist_sub_right, Function.comp_apply] using h.dist_le_mul v hv w hw
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    have h := (normalized_height_lipschitzOnWith hS color y q hc hq htotal hLip hoverlap
      hgrowth hmicro (k+1)).weaken hslope
    simpa only [dist_add_left, upperSurface, dist_add_right, Function.comp_apply] using h.dist_le_mul v hv w hw

/-- Both signed scheduled sheets obey the global height budget. -/
theorem normalized_shifted_surfaces_abs_le
    (q : I → Sphere d S → ℝ) (hq : ∀ i x, 0 ≤ q i x)
    {k : ℕ} (hk : k ≤ n) {growth micro : ℝ}
    (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (start : ℝ)
    (x : Sphere d S) (htotal : 0 < weightTotal q x) :
    |start + lowerSurface n growth micro (normalizedLayerWeight q color) k x| ≤
        |start| + (growth + 4*n*micro) + 2*micro ∧
    |start + upperSurface n growth micro (normalizedLayerWeight q color) k x| ≤
        |start| + (growth + 4*n*micro) + 2*micro := by
  have h := TameGrowth.normalized_surfaces_abs_le q hq color hk hgrowth hmicro x htotal
  constructor
  · exact (abs_add_le _ _).trans (by linarith [h.1])
  · exact (abs_add_le _ _).trans (by linarith [h.2])

/-- The slope budget gives the concrete small-slope bound on the entire
coordinate box, together with the global signed-height bounds. -/
theorem normalized_shifted_surfaces_bounds
    (y : Sphere d S) (q : I → Sphere d S → ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i x, 0 ≤ q i x) (htotal : ∀ x, c ≤ weightTotal q x)
    (hLip : ∀ i, LipschitzWith 1 (q i)) {m k : ℕ}
    (hoverlap : ∀ x, (activeWeights q x).card ≤ m) (hk : k ≤ n)
    {growth micro : ℝ} (hgrowth : 0 ≤ growth) (hmicro : 0 ≤ micro) (start : ℝ)
    (hslope : (growth + 4*n*micro) * (8*(m:ℝ)/c) ≤ 1/48) :
    LipschitzOnWith (1/48 : ℝ≥0)
      (fun v ↦ start + lowerSurface n growth micro (normalizedLayerWeight q color) k (capMap hS y v))
      (closedBall 0 (7*S/40)) ∧
    LipschitzOnWith (1/48 : ℝ≥0)
      (fun v ↦ start + upperSurface n growth micro (normalizedLayerWeight q color) k (capMap hS y v))
      (closedBall 0 (7*S/40)) ∧
    ∀ x : Sphere d S,
      |start + lowerSurface n growth micro (normalizedLayerWeight q color) k x| ≤
          |start| + (growth + 4*n*micro) + 2*micro ∧
      |start + upperSurface n growth micro (normalizedLayerWeight q color) k x| ≤
          |start| + (growth + 4*n*micro) + 2*micro := by
  have hslope' : (growth + 4*n*micro) * (8*(m:ℝ)/c) ≤ ((1/48 : ℝ≥0) : ℝ) := by
    exact_mod_cast hslope
  obtain ⟨hl, hu⟩ := normalized_shifted_surfaces_lipschitzOnWith hS color y q hc hq htotal
    hLip hoverlap hgrowth hmicro start k hslope'
  exact ⟨hl, hu, fun x ↦ normalized_shifted_surfaces_abs_le color q hq hk hgrowth hmicro
    start x (hc.trans_le (htotal x))⟩

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundSphere.tentFamily_layer_eq_single_on_closedDisk,
      ``ExtendibilityPaper.Geometry.RoundSphere.tentFamily_support_eq_capMap_disk,
      ``ExtendibilityPaper.Geometry.RoundSphere.tentFamily_normalized_support_eq_capMap_disk,
      ``ExtendibilityPaper.Geometry.RoundSphere.tentFamily_schedule_ordered_on_closedDisk,
      ``ExtendibilityPaper.Geometry.RoundSphere.tentFamily_schedule_strict_on_disk,
      ``ExtendibilityPaper.Geometry.RoundSphere.tentFamily_schedule_eq_on_sphere,
      ``ExtendibilityPaper.Geometry.RoundSphere.normalized_shifted_surfaces_lipschitzOnWith,
      ``ExtendibilityPaper.Geometry.RoundSphere.normalized_shifted_surfaces_abs_le,
      ``ExtendibilityPaper.Geometry.RoundSphere.normalized_shifted_surfaces_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
