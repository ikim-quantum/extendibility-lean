import ExtendibilityPaper.SectionSeven.EmbeddedReferenceTentPartition

/-!
# Scheduled bump gates on a slice at its tame radius

Manuscript reference: the heights `w_k` of Eq. `wk_r0` and the layer of gates
for the colour `S_k` in the proof of Theorem `thm:geom_circuit`.

For a coloured tent partition on the boundary of a region with two-sided
tangent balls of radius `R`, the scheduled lower and upper sheets of each
center are read in that center's own chart. They have slope at most `1/48`
on the chart disc of radius `7R/40`, height at most `R/128`, agree on the
circle of radius `R/6` and are strictly ordered inside. Each center therefore
has a gate of the fixed standard family at radius `R`, inside a ball of
radius `R` contained in `B_{2R}` of the region. The slope uses only that the
tents are `1`-Lipschitz for the ambient distance and that a chart is
`51/50`-Lipschitz; no chart is compared with a neighbouring one.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe
open EmbeddedReferenceGraph

variable {d : ℕ} {Y : Set (Ambient d)} {ν : Ambient d → Ambient d} {R : ℝ}
variable {I : Type*} [Fintype I] {m : ℕ}

/-- The tents of a family of centers, at spacing `R/12`. -/
abbrev tentFamily (ν : Ambient d → Ambient d) (R : ℝ) (center : I → Bdry Y) :
    I → Bdry Y → ℝ := fun i => sliceTent ν R (R/12) (center i)

open Classical in
/-- The scheduled lower sheet of center `i`, in its own chart. -/
def scheduledLower (h : TwoSidedBalls Y ν R) (center : I → Bdry Y) (color : I → Fin m)
    (growth micro start : ℝ) (i : I) (v : normalHyperplane (ν (center i).val)) : ℝ :=
  if hv : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40) then
    start + lowerSurface m growth micro
      (normalizedLayerWeight (tentFamily ν R center) color) (color i).val
      (chartPoint h (center i) ⟨v, hv⟩)
  else 0

open Classical in
/-- The scheduled upper sheet of center `i`, in its own chart. -/
def scheduledUpper (h : TwoSidedBalls Y ν R) (center : I → Bdry Y) (color : I → Fin m)
    (growth micro start : ℝ) (i : I) (v : normalHyperplane (ν (center i).val)) : ℝ :=
  if hv : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40) then
    start + upperSurface m growth micro
      (normalizedLayerWeight (tentFamily ν R center) color) (color i).val
      (chartPoint h (center i) ⟨v, hv⟩)
  else 0

section Sheets

variable (h : TwoSidedBalls Y ν R) (center : I → Bdry Y) (color : I → Fin m)
  (growth micro start : ℝ)

theorem scheduledLower_eq (i : I) {v : normalHyperplane (ν (center i).val)}
    (hv : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    scheduledLower h center color growth micro start i v =
      start + lowerSurface m growth micro
        (normalizedLayerWeight (tentFamily ν R center) color) (color i).val
        (chartPoint h (center i) ⟨v, hv⟩) := by
  unfold scheduledLower
  rw [dite_eq_left_of_eq_true (eq_true hv)]

theorem scheduledUpper_eq (i : I) {v : normalHyperplane (ν (center i).val)}
    (hv : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    scheduledUpper h center color growth micro start i v =
      start + upperSurface m growth micro
        (normalizedLayerWeight (tentFamily ν R center) color) (color i).val
        (chartPoint h (center i) ⟨v, hv⟩) := by
  unfold scheduledUpper
  rw [dite_eq_left_of_eq_true (eq_true hv)]

omit [Fintype I] in
/-- Another tent of the same colour vanishes on the whole chart disc. -/
theorem sameColor_eq_zero
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*(R/12) ≤ dist (center i) (center j))
    (i : I) (v : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40))
    {j : I} (hji : j ≠ i) (hcolor : color j = color i) :
    tentFamily ν R center j (chartPoint h (center i) v) = 0 := by
  have hR := h.pos
  by_contra hne
  have hpos : 0 < sliceTent ν R (R/12) (center j) (chartPoint h (center i) v) :=
    lt_of_le_of_ne (sliceTent_nonneg _ _) (Ne.symm hne)
  have hj := dist_lt_of_sliceTent_pos hpos
  have hi := chartPoint_dist_center h (center i) v
  have htri := dist_triangle (center i) (chartPoint h (center i) v) (center j)
  rw [dist_comm (center i) (chartPoint h (center i) v)] at htri
  have hfar := hsep i j hji.symm hcolor.symm
  linarith

/-- On the chart disc the colour layer of a center is its own weight. -/
theorem layer_eq_single
    (hsep : ∀ i j, i ≠ j → color i = color j → 16*(R/12) ≤ dist (center i) (center j))
    (i : I) (v : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    normalizedLayerWeight (tentFamily ν R center) color (color i).val
        (chartPoint h (center i) v) =
      normalizedWeight (tentFamily ν R center) i (chartPoint h (center i) v) := by
  apply normalizedLayerWeight_eq_of_others_zero _ color _ i _ rfl
  intro j hc hji
  exact sameColor_eq_zero h center color hsep i v hji (Fin.ext hc)

variable (hsep : ∀ i j, i ≠ j → color i = color j → 16*(R/12) ≤ dist (center i) (center j))
  (htotal : ∀ x, R/12 ≤ weightTotal (tentFamily ν R center) x)
  (hoverlap : ∀ x, (activeWeights (tentFamily ν R center) x).card ≤ m)
  (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
  (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/(R/12)) ≤ 1/48)
  (hdepth : |start| + growth + 4*m*micro + 2*micro ≤ R/128)

include htotal hoverlap hgrowth hmicro hslope in
/-- A scheduled height read in a chart has slope at most `1/48`. -/
theorem chart_height_dist_le (i : I) (k : ℕ)
    (v w : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    dist (height m growth micro (normalizedLayerWeight (tentFamily ν R center) color) k
        (chartPoint h (center i) v))
      (height m growth micro (normalizedLayerWeight (tentFamily ν R center) color) k
        (chartPoint h (center i) w)) ≤ (1/48) * dist v w := by
  have hR := h.pos
  have ha : 0 < R/12 := by positivity
  have hq : ∀ j x, 0 ≤ tentFamily ν R center j x := fun j x => sliceTent_nonneg _ _
  have hLip : ∀ j, LipschitzWith 1 (tentFamily ν R center j) := fun j =>
    sliceTent_lipschitz (h.unit (center j).val (center j).property)
  have hL := (normalized_height_lipschitz (tentFamily ν R center) ha hq htotal hLip hoverlap
    color hgrowth hmicro.le k).dist_le_mul (chartPoint h (center i) v)
    (chartPoint h (center i) w)
  have hc := chartPoint_dist_le h (center i) w v
  have hd0 : 0 ≤ dist v w := dist_nonneg
  have hx0 : 0 ≤ dist (chartPoint h (center i) v) (chartPoint h (center i) w) := dist_nonneg
  have hcoef : 0 ≤ (growth + 4*m*micro) * ((m:ℝ)/(R/12)) := by positivity
  have hLc : (growth + 4*m*micro) * (4 * (m:ℝ)/(R/12)) * (51/50) ≤ 1/48 := by
    have e1 : (growth + 4*m*micro) * (4 * (m:ℝ)/(R/12)) * (51/50) =
        (102/25) * ((growth + 4*m*micro) * ((m:ℝ)/(R/12))) := by ring
    have e2 : (growth + 4*m*micro) * (8*(m:ℝ)/(R/12)) =
        8 * ((growth + 4*m*micro) * ((m:ℝ)/(R/12))) := by ring
    rw [e1]
    rw [e2] at hslope
    linarith
  have hL' : dist (height m growth micro (normalizedLayerWeight (tentFamily ν R center) color) k
        (chartPoint h (center i) v))
      (height m growth micro (normalizedLayerWeight (tentFamily ν R center) color) k
        (chartPoint h (center i) w)) ≤
      (growth + 4*m*micro) * (4 * (m:ℝ)/(R/12)) *
        dist (chartPoint h (center i) v) (chartPoint h (center i) w) := hL
  have hLnn : 0 ≤ (growth + 4*m*micro) * (4 * (m:ℝ)/(R/12)) := by positivity
  calc _ ≤ (growth + 4*m*micro) * (4 * (m:ℝ)/(R/12)) *
        dist (chartPoint h (center i) v) (chartPoint h (center i) w) := hL'
    _ ≤ (growth + 4*m*micro) * (4 * (m:ℝ)/(R/12)) * ((51/50) * dist v w) :=
      mul_le_mul_of_nonneg_left hc hLnn
    _ = ((growth + 4*m*micro) * (4 * (m:ℝ)/(R/12)) * (51/50)) * dist v w := by ring
    _ ≤ (1/48) * dist v w := mul_le_mul_of_nonneg_right hLc hd0

include htotal hoverlap hgrowth hmicro hslope in
theorem scheduledLower_lipschitz (i : I) :
    LipschitzOnWith (1/48 : ℝ≥0) (scheduledLower h center color growth micro start i)
      (closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [scheduledLower_eq h center color growth micro start i hv,
    scheduledLower_eq h center color growth micro start i hw]
  have hk := chart_height_dist_le h center color growth micro htotal hoverlap hgrowth hmicro
    hslope i (color i).val ⟨v, hv⟩ ⟨w, hw⟩
  have hcoe : ((1/48 : ℝ≥0) : ℝ) = 1/48 := by norm_num
  rw [hcoe]
  have hsub : dist (⟨v, hv⟩ : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40))
      ⟨w, hw⟩ = dist v w := rfl
  rw [hsub] at hk
  simpa only [dist_add_left, lowerSurface, dist_sub_right] using hk

include htotal hoverlap hgrowth hmicro hslope in
theorem scheduledUpper_lipschitz (i : I) :
    LipschitzOnWith (1/48 : ℝ≥0) (scheduledUpper h center color growth micro start i)
      (closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [scheduledUpper_eq h center color growth micro start i hv,
    scheduledUpper_eq h center color growth micro start i hw]
  have hk := chart_height_dist_le h center color growth micro htotal hoverlap hgrowth hmicro
    hslope i ((color i).val + 1) ⟨v, hv⟩ ⟨w, hw⟩
  have hcoe : ((1/48 : ℝ≥0) : ℝ) = 1/48 := by norm_num
  rw [hcoe]
  have hsub : dist (⟨v, hv⟩ : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40))
      ⟨w, hw⟩ = dist v w := rfl
  rw [hsub] at hk
  simpa only [dist_add_left, upperSurface, dist_add_right] using hk

include htotal hgrowth hmicro hdepth in
theorem scheduled_abs_le (i : I) {v : normalHyperplane (ν (center i).val)}
    (hv : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    |scheduledLower h center color growth micro start i v| ≤ R/128 ∧
      |scheduledUpper h center color growth micro start i v| ≤ R/128 := by
  have hR := h.pos
  have hq : ∀ j x, 0 ≤ tentFamily ν R center j x := fun j x => sliceTent_nonneg _ _
  have hpos : 0 < weightTotal (tentFamily ν R center) (chartPoint h (center i) ⟨v, hv⟩) :=
    lt_of_lt_of_le (by positivity) (htotal _)
  have hb := normalized_surfaces_abs_le (tentFamily ν R center) hq color (color i).isLt.le
    hgrowth hmicro.le (chartPoint h (center i) ⟨v, hv⟩) hpos
  rw [scheduledLower_eq h center color growth micro start i hv,
    scheduledUpper_eq h center color growth micro start i hv]
  constructor
  · exact (abs_add_le _ _).trans (by linarith [hb.1])
  · exact (abs_add_le _ _).trans (by linarith [hb.2])

include hsep in
/-- The two sheets agree on the circle of radius `R/6`. -/
theorem scheduled_boundary (i : I) (v : normalHyperplane (ν (center i).val))
    (hv : dist v (0 : normalHyperplane (ν (center i).val)) = R/6) :
    scheduledLower h center color growth micro start i v =
      scheduledUpper h center color growth micro start i v := by
  have hR := h.pos
  have hvn : ‖v‖ = R/6 := by rwa [dist_zero_right] at hv
  have hmem : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40) := by
    rw [mem_closedBall, hv]
    linarith
  rw [scheduledLower_eq h center color growth micro start i hmem,
    scheduledUpper_eq h center color growth micro start i hmem]
  congr 1
  symm
  apply surfaces_agree_off_support
  rw [layer_eq_single h center color hsep i ⟨v, hmem⟩]
  unfold normalizedWeight
  have ht : tentFamily ν R center i (chartPoint h (center i) ⟨v, hmem⟩) = 0 := by
    change sliceTent ν R (R/12) (center i) (chartPoint h (center i) ⟨v, hmem⟩) = 0
    rw [sliceTent_chartPoint h (center i) (by linarith) ⟨v, hmem⟩]
    change max 0 (2*(R/12) - ‖v‖) = 0
    rw [hvn]
    exact max_eq_left (by linarith)
  rw [ht, zero_div]

include hsep htotal hgrowth hmicro in
/-- The upper sheet is strictly above the lower one inside the disc. -/
theorem scheduled_interior (i : I) (v : normalHyperplane (ν (center i).val))
    (hv : dist v (0 : normalHyperplane (ν (center i).val)) < R/6) :
    scheduledLower h center color growth micro start i v <
      scheduledUpper h center color growth micro start i v := by
  have hR := h.pos
  have hvn : ‖v‖ < R/6 := by rwa [dist_zero_right] at hv
  have hmem : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40) := by
    rw [mem_closedBall]
    linarith
  rw [scheduledLower_eq h center color growth micro start i hmem,
    scheduledUpper_eq h center color growth micro start i hmem]
  have hgap := upper_sub_lower m growth micro
    (normalizedLayerWeight (tentFamily ν R center) color) (color i).val
    (chartPoint h (center i) ⟨v, hmem⟩)
  rw [layer_eq_single h center color hsep i ⟨v, hmem⟩] at hgap
  have hpos : 0 < weightTotal (tentFamily ν R center) (chartPoint h (center i) ⟨v, hmem⟩) :=
    lt_of_lt_of_le (by positivity) (htotal _)
  have ht : 0 < tentFamily ν R center i (chartPoint h (center i) ⟨v, hmem⟩) := by
    change 0 < sliceTent ν R (R/12) (center i) (chartPoint h (center i) ⟨v, hmem⟩)
    rw [sliceTent_chartPoint h (center i) (by linarith) ⟨v, hmem⟩]
    change 0 < max 0 (2*(R/12) - ‖v‖)
    exact lt_max_of_lt_right (by linarith)
  have hw : 0 < normalizedWeight (tentFamily ν R center) i
      (chartPoint h (center i) ⟨v, hmem⟩) :=
    (normalizedWeight_pos_iff _ i _ hpos).mpr ht
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt (color i).isLt)
  have hamp : 0 < growth + 4*m*micro := by positivity
  have := mul_pos hamp hw
  linarith

include hsep htotal hoverlap hgrowth hmicro hslope hdepth in
/-- **The scheduled bump of a center**, as input for the gate builder. -/
def scheduledBump (hmicroR : micro ≤ R/2) (i : I) :
    BumpData (sliceChart h (center i).property) (R/6) micro where
  s_pos := by have := h.pos; positivity
  s_le := by have := h.pos; linarith
  micro_pos := hmicro
  micro_le := by linarith
  lower := scheduledLower h center color growth micro start i
  upper := scheduledUpper h center color growth micro start i
  lower_lip := scheduledLower_lipschitz h center color growth micro start htotal hoverlap
    hgrowth hmicro hslope i
  upper_lip := scheduledUpper_lipschitz h center color growth micro start htotal hoverlap
    hgrowth hmicro hslope i
  lower_height := fun _ hv =>
    (scheduled_abs_le h center color growth micro start htotal hgrowth hmicro hdepth i hv).1
  upper_height := fun _ hv =>
    (scheduled_abs_le h center color growth micro start htotal hgrowth hmicro hdepth i hv).2
  boundary := scheduled_boundary h center color growth micro start hsep i
  interior := scheduled_interior h center color growth micro start hsep htotal hgrowth hmicro i

include hsep htotal hoverlap hgrowth hmicro hslope hdepth in
/-- **The scheduled gate of a center at the tame radius.** It belongs to the
fixed standard family at radius `R`, is the physical graph gate of the two
scheduled sheets in the center's chart, and lies in a ball of radius `R`
contained in `B_{2R}(Y)`. -/
theorem exists_scheduled_gate [NeZero d] (hd : 2 ≤ d) (hmicroR : micro ≤ R/2) (i : I) :
    ∃ cfg ∈ standardScheduledConfigurations d micro R,
      cfg.toGate = physicalGraphGate (sliceChart h (center i).property).homeo
        (closedBall (0 : normalHyperplane (ν (center i).val)) (R/6))
        (scheduledLower h center color growth micro start i)
        (scheduledUpper h center color growth micro start i) micro ∧
      ∃ x, cfg.support ⊆ ball x R ∧ ball x R ⊆ thickening (2*R) Y :=
  exists_reference_gate hd h (center i).property
    (scheduledBump h center color growth micro start hsep htotal hoverlap hgrowth hmicro
      hslope hdepth hmicroR i)

end Sheets

/-- **Scheduled gates of one pass on a slice, at the constants of the round
construction.** For a bounded region with two-sided tangent balls of radius
`R` in ambient dimension at least two, and `micro` at most the scheduled
microscopic scale of radius `R`, there is a finite coloured net of boundary
points whose tents have total at least `R/12` and bounded overlap, and every
center has a scheduled gate in the fixed standard family at radius `R`,
inside a ball of radius `R` contained in `B_{2R}(Y)`. -/
theorem exists_macro_scheduled_gates [NeZero d] (hd : 2 ≤ d) (h : TwoSidedBalls Y ν R)
    (hY : Bornology.IsBounded Y) {micro start : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale R))
    (hstart : |start| ≤ scheduleGrowth (packingBound d 32) (macroNetScale R)) :
    ∃ centers : Finset (Bdry Y), ∃ color : centers → Fin (packingBound d 32),
      (∀ i j : centers, i ≠ j → color i = color j →
        16*(R/12) ≤ dist (i : Bdry Y) (j : Bdry Y)) ∧
      (∀ x : Bdry Y, R/12 ≤
        weightTotal (tentFamily ν R (fun i : centers => (i : Bdry Y))) x) ∧
      (∀ x : Bdry Y,
        (activeWeights (tentFamily ν R (fun i : centers => (i : Bdry Y))) x).card ≤
          packingBound d 32) ∧
      ∀ i : centers, ∃ cfg ∈ standardScheduledConfigurations d micro R,
        cfg.toGate = physicalGraphGate (sliceChart h (i : Bdry Y).property).homeo
          (closedBall (0 : normalHyperplane (ν (i : Bdry Y).val)) (R/6))
          (scheduledLower h (fun i : centers => (i : Bdry Y)) color
            (scheduleGrowth (packingBound d 32) (macroNetScale R)) micro start i)
          (scheduledUpper h (fun i : centers => (i : Bdry Y)) color
            (scheduleGrowth (packingBound d 32) (macroNetScale R)) micro start i) micro ∧
        ∃ x, cfg.support ⊆ ball x R ∧ ball x R ⊆ thickening (2*R) Y := by
  have hR := h.pos
  obtain ⟨centers, color, hsep, _, htotal, hoverlap, _⟩ := exists_slice_partition h hY
  obtain ⟨_, hg, _, hslope, _, _, hdepth, _, hmicros, _, _⟩ :=
    RoundSphere.round_schedule_budgets (S := R) (one_le_packingBound_thirtyTwo d) hR (le_refl R)
      hmicro.le hmicroMax hstart
  have hslope' : (scheduleGrowth (packingBound d 32) (macroNetScale R) +
      4*(packingBound d 32 : ℕ)*micro) * (8*((packingBound d 32 : ℕ):ℝ)/(R/12)) ≤ 1/48 := hslope
  have hdepth' : |start| + scheduleGrowth (packingBound d 32) (macroNetScale R) +
      4*(packingBound d 32 : ℕ)*micro + 2*micro ≤ R/128 := by linarith
  have hmicroR : micro ≤ R/2 := by
    have : macroNetScale R = R/12 := rfl
    rw [this] at hmicros
    linarith
  refine ⟨centers, color, hsep, htotal, hoverlap, fun i => ?_⟩
  exact exists_scheduled_gate h (fun i : centers => (i : Bdry Y)) color _ micro start hsep
    htotal hoverlap hg.le hmicro hslope' hdepth' hd hmicroR i

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.chart_height_dist_le,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.scheduled_boundary,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.scheduled_interior,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.scheduledBump,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_scheduled_gate,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_macro_scheduled_gates] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
