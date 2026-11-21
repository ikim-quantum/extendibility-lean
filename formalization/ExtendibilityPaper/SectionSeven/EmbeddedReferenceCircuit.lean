import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitChart
import ExtendibilityPaper.SectionSeven.EmbeddedReferenceGateIsotopy
import ExtendibilityPaper.Geometry.TameGrowthLayerAssembly
import ExtendibilityPaper.Geometry.TameGrowthGrowthCoverage

/-!
# The growth circuit of a slice at its tame radius

Manuscript reference: Theorem `thm:geom_circuit`, at the reference radius of
Proposition `prop:ball-unique-0`.

For a closed bounded region `Y` with two-sided tangent balls of radius `R`,
the stage of a height `W` on the boundary consists of the points of `Y`
outside the offset tube of depth `R/128` and of the offsets `q + t • ν q`
with `t ≤ W q`. Global uniqueness of offsets makes the stage a subgraph in
offset coordinates. The scheduled gates of the coloured tent partition
transform the stage of height `w_k` into the stage of height `w_{k+1}`;
gates of one colour have disjoint supports. The first stage is `Y` and the
last contains the open `growth`-neighbourhood of `Y`. Hence `Y` has
reference growth at radius `R` in the fixed standard family.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped NNReal

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe
open EmbeddedReferenceGraph

variable {d : ℕ} {Y : Set (Ambient d)} {ν : Ambient d → Ambient d} {R : ℝ}

/-- The region below the height `W` in offset coordinates: the points of `Y`
outside the offset tube of depth `R/128`, and the offsets of signed size at
most `W`. -/
def stage (Y : Set (Ambient d)) (ν : Ambient d → Ambient d) (R : ℝ) (W : Bdry Y → ℝ) :
    Set (Ambient d) :=
  {z | (z ∈ Y ∧ ∀ q : Bdry Y, ∀ t : ℝ, |t| ≤ R/128 → z ≠ q.val + t • ν q.val) ∨
    ∃ q : Bdry Y, ∃ t : ℝ, |t| ≤ R/128 ∧ t ≤ W q ∧ z = q.val + t • ν q.val}

/-- An offset lies in a stage exactly when it is below the height. -/
theorem offset_mem_stage_iff (h : TwoSidedBalls Y ν R) (W : Bdry Y → ℝ) (q : Bdry Y) {t : ℝ}
    (ht : |t| ≤ R/128) : q.val + t • ν q.val ∈ stage Y ν R W ↔ t ≤ W q := by
  have hR := h.pos
  constructor
  · rintro (⟨_, hno⟩ | ⟨q', t', ht', hle, heq⟩)
    · exact absurd rfl (hno q t ht)
    · obtain ⟨hq, htt⟩ := h.offset_unique q.property q'.property (by linarith) (by linarith) heq
      have hqq : q = q' := Subtype.ext hq
      rw [hqq, htt]
      exact hle
  · intro hle
    exact Or.inr ⟨q, t, ht, hle, rfl⟩

/-- The stage of height zero is the region. -/
theorem stage_zero (h : TwoSidedBalls Y ν R) (hYc : IsClosed Y) :
    stage Y ν R (fun _ => 0) = Y := by
  have hR := h.pos
  ext z
  constructor
  · rintro (⟨hz, _⟩ | ⟨q, t, ht, hle, rfl⟩)
    · exact hz
    · have hle' : t ≤ 0 := hle
      rcases eq_or_lt_of_le hle' with h0 | hneg
      · rw [h0, zero_smul, add_zero]
        exact hYc.frontier_subset q.property
      · exact h.offset_mem_of_neg q.property hneg (by linarith [(abs_le.mp ht).1])
  · intro hz
    by_cases hT : ∃ q : Bdry Y, ∃ t : ℝ, |t| ≤ R/128 ∧ z = q.val + t • ν q.val
    · obtain ⟨q, t, ht, rfl⟩ := hT
      refine Or.inr ⟨q, t, ht, ?_, rfl⟩
      by_contra hpos
      push Not at hpos
      exact h.offset_not_mem_of_pos q.property hpos (by linarith [(abs_le.mp ht).2]) hz
    · exact Or.inl ⟨hz, fun q t ht heq => hT ⟨q, t, ht, heq⟩⟩

/-- **Coverage.** The stage of constant height `η ≤ R/128` contains the open
`η`-neighbourhood of the region. -/
theorem thickening_subset_stage (h : TwoSidedBalls Y ν R) (hYc : IsClosed Y) {η : ℝ}
    (hη : η ≤ R/128) : thickening η Y ⊆ stage Y ν R (fun _ => η) := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz
  have hη0 : 0 < η := dist_nonneg.trans_lt hzy
  by_cases hzY : z ∈ Y
  · have hz0 : z ∈ stage Y ν R (fun _ => 0) := by
      rw [stage_zero h hYc]
      exact hzY
    rcases hz0 with h1 | ⟨q, t, ht, hle, he⟩
    · exact Or.inl h1
    · have hle' : t ≤ 0 := hle
      exact Or.inr ⟨q, t, ht, hle'.trans hη0.le, he⟩
  · obtain ⟨q, hq, s, hs, hsη, rfl⟩ := h.exists_offset_of_near hYc hzY hy hzy
    refine Or.inr ⟨⟨q, hq⟩, s, ?_, hsη.le, rfl⟩
    rw [abs_of_pos hs]
    linarith

section Circuit

variable {I : Type*} [Fintype I] {m : ℕ}

/-- The scheduled height of stage `k` on the boundary. -/
abbrev stageHeight (ν : Ambient d → Ambient d) (R : ℝ) (center : I → Bdry Y)
    (color : I → Fin m) (growth micro : ℝ) (k : ℕ) : Bdry Y → ℝ :=
  height m growth micro (normalizedLayerWeight (tentFamily ν R center) color) k

variable (h : TwoSidedBalls Y ν R) (center : I → Bdry Y) (color : I → Fin m)
  (growth micro : ℝ)

/-- The scheduled gate of a center, starting from the boundary itself. -/
def sliceGate (i : I) : Gate (Ambient d) :=
  physicalGraphGate (sliceChart h (center i).property).homeo
    (closedBall (0 : normalHyperplane (ν (center i).val)) (R/6))
    (scheduledLower h center color growth micro 0 i)
    (scheduledUpper h center color growth micro 0 i) micro

theorem scheduledLower_zero (i : I)
    (v : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    scheduledLower h center color growth micro 0 i v.val =
      stageHeight ν R center color growth micro (color i).val (chartPoint h (center i) v) -
        2*micro := by
  rw [scheduledLower_eq h center color growth micro 0 i v.property, zero_add]
  rfl

theorem scheduledUpper_zero (i : I)
    (v : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    scheduledUpper h center color growth micro 0 i v.val =
      stageHeight ν R center color growth micro ((color i).val + 1)
        (chartPoint h (center i) v) + 2*micro := by
  rw [scheduledUpper_eq h center color growth micro 0 i v.property, zero_add]
  rfl

variable (hsep : ∀ i j, i ≠ j → color i = color j → 16*(R/12) ≤ dist (center i) (center j))
  (htotal : ∀ x, R/12 ≤ weightTotal (tentFamily ν R center) x)
  (hoverlap : ∀ x, (activeWeights (tentFamily ν R center) x).card ≤ m)
  (hgrowth : 0 ≤ growth) (hmicro : 0 < micro)
  (hslope : (growth + 4*m*micro) * (8*(m:ℝ)/(R/12)) ≤ 1/48)
  (hdepth : growth + 4*m*micro + 4*micro ≤ R/128)
  (hsize : R/6 + 2*micro ≤ 7*R/40)

include htotal hgrowth hmicro hdepth in
/-- Both sheets stay `2 micro` inside the chart depth. -/
theorem scheduled_zero_abs_le (i : I) {v : normalHyperplane (ν (center i).val)}
    (hv : v ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40)) :
    |scheduledLower h center color growth micro 0 i v| ≤ R/128 - 2*micro ∧
      |scheduledUpper h center color growth micro 0 i v| ≤ R/128 - 2*micro := by
  have hR := h.pos
  have hq : ∀ j x, 0 ≤ tentFamily ν R center j x := fun j x => sliceTent_nonneg _ _
  have hpos : 0 < weightTotal (tentFamily ν R center) (chartPoint h (center i) ⟨v, hv⟩) :=
    lt_of_lt_of_le (by positivity) (htotal _)
  have hb := normalized_surfaces_abs_le (tentFamily ν R center) hq color (color i).isLt.le
    hgrowth hmicro.le (chartPoint h (center i) ⟨v, hv⟩) hpos
  rw [scheduledLower_eq h center color growth micro 0 i hv,
    scheduledUpper_eq h center color growth micro 0 i hv, zero_add, zero_add]
  constructor
  · linarith [hb.1]
  · linarith [hb.2]

include htotal hoverlap hgrowth hmicro hslope hdepth hsize in
/-- An input point is an offset strictly below the height of its colour. -/
theorem sliceGate_input_offset (i : I) {x : Ambient d}
    (hx : x ∈ (sliceGate h center color growth micro i).input) :
    ∃ v : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40), ∃ t : ℝ,
      |t| ≤ R/128 ∧
      t < stageHeight ν R center color growth micro (color i).val (chartPoint h (center i) v) ∧
      x = (chartPoint h (center i) v).val + t • ν (chartPoint h (center i) v).val := by
  have hR := h.pos
  have hsub : closedBall (0 : normalHyperplane (ν (center i).val)) (R/6) ⊆
      closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40) :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨v, t, ht, hm, hxe⟩ := sheet_margin h (center i)
    (scheduledLower h center color growth micro 0 i)
    (scheduledLower_lipschitz h center color growth micro 0 htotal hoverlap hgrowth hmicro
      hslope i) hmicro hsize
    (fun u hu => (scheduled_zero_abs_le h center color growth micro htotal hgrowth hmicro
      hdepth i (hsub hu)).1) hx
  refine ⟨v, t, ht, ?_, hxe⟩
  rw [scheduledLower_zero h center color growth micro i v] at hm
  linarith [(abs_lt.mp hm).2]

include htotal hoverlap hgrowth hmicro hslope hdepth hsize in
/-- A point of the forbidden upper neighbourhood is an offset strictly above
the next height. -/
theorem sliceGate_forbidden_offset (i : I) {x : Ambient d}
    (hx : x ∈ thickening micro ((sliceChart h (center i).property).homeo ''
      graphSheet (closedBall (0 : normalHyperplane (ν (center i).val)) (R/6))
        (scheduledUpper h center color growth micro 0 i))) :
    ∃ v : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40), ∃ t : ℝ,
      |t| ≤ R/128 ∧
      stageHeight ν R center color growth micro ((color i).val + 1)
        (chartPoint h (center i) v) < t ∧
      x = (chartPoint h (center i) v).val + t • ν (chartPoint h (center i) v).val := by
  have hR := h.pos
  have hsub : closedBall (0 : normalHyperplane (ν (center i).val)) (R/6) ⊆
      closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40) :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨v, t, ht, hm, hxe⟩ := sheet_margin h (center i)
    (scheduledUpper h center color growth micro 0 i)
    (scheduledUpper_lipschitz h center color growth micro 0 htotal hoverlap hgrowth hmicro
      hslope i) hmicro hsize
    (fun u hu => (scheduled_zero_abs_le h center color growth micro htotal hgrowth hmicro
      hdepth i (hsub hu)).2) hx
  refine ⟨v, t, ht, ?_, hxe⟩
  rw [scheduledUpper_zero h center color growth micro i v] at hm
  linarith [(abs_lt.mp hm).1]

include htotal hoverlap hgrowth hmicro hslope hdepth hsize in
/-- Every support point is an offset of size at most `R/128` of a chart
point of its center. -/
theorem sliceGate_support_offset (i : I) {x : Ambient d}
    (hx : x ∈ (sliceGate h center color growth micro i).support) :
    ∃ v : closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40), ∃ t : ℝ,
      |t| ≤ R/128 ∧
      x = (chartPoint h (center i) v).val + t • ν (chartPoint h (center i) v).val := by
  have hR := h.pos
  have hsub : closedBall (0 : normalHyperplane (ν (center i).val)) (R/6) ⊆
      closedBall (0 : normalHyperplane (ν (center i).val)) (7*R/40) :=
    closedBall_subset_closedBall (by linarith)
  exact graphGate_support_offset h (center i) _ _
    (scheduledLower_lipschitz h center color growth micro 0 htotal hoverlap hgrowth hmicro
      hslope i)
    (scheduledUpper_lipschitz h center color growth micro 0 htotal hoverlap hgrowth hmicro
      hslope i) hmicro hsize
    (fun u hu => (scheduled_zero_abs_le h center color growth micro htotal hgrowth hmicro
      hdepth i (hsub hu)).1)
    (fun u hu => (scheduled_zero_abs_le h center color growth micro htotal hgrowth hmicro
      hdepth i (hsub hu)).2) hx

include htotal hoverlap hgrowth hmicro hslope hdepth hsize in
/-- **Input condition.** The input of a gate lies in the stage of its colour. -/
theorem sliceGate_input_subset (i : I) :
    (sliceGate h center color growth micro i).input ⊆
      stage Y ν R (stageHeight ν R center color growth micro (color i).val) := by
  intro x hx
  obtain ⟨v, t, ht, hlt, rfl⟩ := sliceGate_input_offset h center color growth micro htotal
    hoverlap hgrowth hmicro hslope hdepth hsize i hx
  exact Or.inr ⟨chartPoint h (center i) v, t, ht, hlt.le, rfl⟩

include htotal hoverlap hgrowth hmicro hslope hdepth hsize in
/-- **Output condition.** The next stage meets the support inside the output. -/
theorem sliceGate_output (i : I) :
    stage Y ν R (stageHeight ν R center color growth micro ((color i).val + 1)) ∩
        (sliceGate h center color growth micro i).support ⊆
      (sliceGate h center color growth micro i).output := by
  rintro x ⟨hstage, hsupp⟩
  refine ⟨hsupp, fun hforb => ?_⟩
  obtain ⟨v, t, ht, hlt, rfl⟩ := sliceGate_forbidden_offset h center color growth micro htotal
    hoverlap hgrowth hmicro hslope hdepth hsize i hforb
  have hle := (offset_mem_stage_iff h _ (chartPoint h (center i) v) ht).mp hstage
  linarith

include hgrowth hmicro in
/-- **New points.** A point of the next stage outside the current one lies in
the support of a gate of the current colour. -/
theorem stage_diff_subset (k : Fin m) :
    stage Y ν R (stageHeight ν R center color growth micro (k.val + 1)) \
        stage Y ν R (stageHeight ν R center color growth micro k.val) ⊆
      {x | ∃ i, color i = k ∧ x ∈ (sliceGate h center color growth micro i).support} := by
  have hR := h.pos
  rintro x ⟨hnew, hold⟩
  rcases hnew with h1 | ⟨q, t, ht, hle, rfl⟩
  · exact absurd (Or.inl h1) hold
  · have hlt : stageHeight ν R center color growth micro k.val q < t := by
      by_contra hge
      push Not at hge
      exact hold (Or.inr ⟨q, t, ht, hge, rfl⟩)
    have hstep : height m growth micro (normalizedLayerWeight (tentFamily ν R center) color)
        k.val q < height m growth micro (normalizedLayerWeight (tentFamily ν R center) color)
        (k.val + 1) q := lt_of_lt_of_le hlt hle
    obtain ⟨i, hi, hqi⟩ := exists_positive_weight_of_height_step (tentFamily ν R center)
      (fun j x => sliceTent_nonneg _ _) color hgrowth hmicro.le k.val q hstep
    obtain ⟨v, hv, hvq⟩ := exists_chartPoint_of_sliceTent_pos h (center i) q
      (by linarith : 2*(R/12) ≤ R/6) hqi
    refine ⟨i, Fin.ext hi, Or.inl (Or.inl ⟨(v.val, t), ⟨?_, ?_, ?_⟩, ?_⟩)⟩
    · change v.val ∈ closedBall (0 : normalHyperplane (ν (center i).val)) (R/6)
      rw [mem_closedBall, dist_zero_right]
      linarith
    · change scheduledLower h center color growth micro 0 i v.val < t
      rw [scheduledLower_zero h center color growth micro i v, hvq, hi]
      linarith
    · change t ≤ scheduledUpper h center color growth micro 0 i v.val
      rw [scheduledUpper_zero h center color growth micro i v, hvq, hi]
      linarith
    · rw [sliceChart_homeo_box h (center i) v ht, hvq]

include hsep htotal hoverlap hgrowth hmicro hslope hdepth hsize in
/-- **Separation.** Gates of one colour have disjoint supports. -/
theorem sliceGate_disjoint (i j : I) (hij : i ≠ j) (hc : color i = color j) :
    Disjoint (sliceGate h center color growth micro i).support
      (sliceGate h center color growth micro j).support := by
  have hR := h.pos
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨v, t, ht, hx⟩ := sliceGate_support_offset h center color growth micro htotal
    hoverlap hgrowth hmicro hslope hdepth hsize i hxi
  obtain ⟨v', t', ht', hx'⟩ := sliceGate_support_offset h center color growth micro htotal
    hoverlap hgrowth hmicro hslope hdepth hsize j hxj
  have h1 := offset_chartPoint_dist_le h (center i) v t
  have h2 := offset_chartPoint_dist_le h (center j) v' t'
  rw [← hx] at h1
  rw [← hx'] at h2
  have h3 := dist_triangle (center i).val x (center j).val
  have hfar := hsep i j hij hc
  rw [Subtype.dist_eq] at hfar
  rw [dist_comm (center i).val x] at h3
  linarith

include hsep htotal hoverlap hgrowth hmicro hslope hdepth hsize in
/-- **The circuit of one pass.** The scheduled gates of a coloured tent
partition assemble into a circuit of `m` layers that transforms the closed
region into the stage of constant height `growth`. -/
theorem exists_slice_circuit (hYc : IsClosed Y) :
    ∃ C : Circuit (Ambient d), C.length = m ∧
      C.Transforms Y (stage Y ν R (fun _ => growth)) ∧
      ∀ L ∈ C, ∀ j : Fin L.count, ∃ i, L.gate j = sliceGate h center color growth micro i := by
  have hR := h.pos
  have hdisjoint : ∀ i j, i ≠ j → color i = color j →
      Disjoint (sliceGate h center color growth micro i).support
        (sliceGate h center color growth micro j).support :=
    sliceGate_disjoint h center color growth micro hsep htotal hoverlap hgrowth hmicro hslope
      hdepth hsize
  have hrun := GateFamily.coloredCircuit_transforms (sliceGate h center color growth micro)
    color hdisjoint
    (fun k => stage Y ν R (stageHeight ν R center color growth micro k))
    (fun k i hi => by
      subst hi
      exact sliceGate_input_subset h center color growth micro htotal hoverlap hgrowth hmicro
        hslope hdepth hsize i)
    (fun k i hi => by
      subst hi
      exact sliceGate_output h center color growth micro htotal hoverlap hgrowth hmicro
        hslope hdepth hsize i)
    (fun k => stage_diff_subset h center color growth micro hgrowth hmicro k)
  have hzero : stageHeight ν R center color growth micro 0 = fun _ => 0 :=
    funext (fun q => height_zero _ _ _ _ q)
  have hlast : stageHeight ν R center color growth micro m = fun _ => growth :=
    funext (fun q => normalized_height_last _ color growth micro q
      (lt_of_lt_of_le (by positivity) (htotal q)))
  simp only [hzero, hlast] at hrun
  rw [stage_zero h hYc] at hrun
  refine ⟨_, GateFamily.coloredCircuit_length _ color hdisjoint, hrun, ?_⟩
  intro L hL j
  exact GateFamily.coloredCircuit_gate_property (sliceGate h center color growth micro) color
    hdisjoint (P := fun G => ∃ i, G = sliceGate h center color growth micro i)
    (fun i => ⟨i, rfl⟩) hL j

end Circuit

/-- **Reference growth of a slice at its tame radius.** A closed bounded
region of ambient dimension at least two with two-sided tangent balls of
radius `R` has reference growth at radius `R`: a circuit of gates of the
fixed standard family at radius `R`, each inside a ball of radius `R`
contained in `B_{2R}(Y)`, transforms `Y` into a region containing its open
neighbourhood of the scheduled growth. -/
theorem hasReferenceGrowth_of_twoSidedBalls [NeZero d] (hd : 2 ≤ d) (h : TwoSidedBalls Y ν R)
    (hYc : IsClosed Y) (hY : Bornology.IsBounded Y) {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ scheduleMicro (packingBound d 32) (macroNetScale R)) :
    EmbeddedReferenceGate.HasReferenceGrowth (standardScheduledConfigurations d micro R) R
      (scheduleGrowth (packingBound d 32) (macroNetScale R)) Y := by
  have hR := h.pos
  have hm := one_le_packingBound_thirtyTwo d
  have hg0 : 0 < scheduleGrowth (packingBound d 32) (macroNetScale R) :=
    scheduleGrowth_pos hm (macroNetScale_pos hR)
  obtain ⟨centers, color, hsep, _, htotal, hoverlap, _⟩ := exists_slice_partition h hY
  obtain ⟨_, hg, _, hslope, _, hsize, hdepth, _, hmicros, _, _⟩ :=
    RoundSphere.round_schedule_budgets (S := R) (start := 0) hm hR (le_refl R)
      hmicro.le hmicroMax (by simpa using hg0.le)
  have hmacro : macroNetScale R = R/12 := rfl
  rw [hmacro] at hsize hmicros
  rw [abs_zero, zero_add] at hdepth
  have hslope' : (scheduleGrowth (packingBound d 32) (macroNetScale R) +
      4*(packingBound d 32 : ℕ)*micro) * (8*((packingBound d 32 : ℕ):ℝ)/(R/12)) ≤ 1/48 := hslope
  have hdepth' : scheduleGrowth (packingBound d 32) (macroNetScale R) +
      4*(packingBound d 32 : ℕ)*micro + 4*micro ≤ R/128 := hdepth
  have hdepth2 : |(0:ℝ)| + scheduleGrowth (packingBound d 32) (macroNetScale R) +
      4*(packingBound d 32 : ℕ)*micro + 2*micro ≤ R/128 := by
    rw [abs_zero, zero_add]
    linarith
  have hsize' : R/6 + 2*micro ≤ 7*R/40 := by linarith
  have hmicroR : micro ≤ R/2 := by linarith
  have hgR : scheduleGrowth (packingBound d 32) (macroNetScale R) ≤ R/128 := by
    have hnn : 0 ≤ 4*((packingBound d 32 : ℕ):ℝ)*micro := by positivity
    linarith
  obtain ⟨C, hlen, hrun, hgate⟩ := exists_slice_circuit h (fun i : centers => (i : Bdry Y))
    color (scheduleGrowth (packingBound d 32) (macroNetScale R)) micro hsep htotal hoverlap
    hg.le hmicro hslope' hdepth' hsize' hYc
  refine ⟨C, _, ?_, hrun, thickening_subset_stage h hYc hgR, ?_⟩
  · intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  · intro L hL j
    obtain ⟨i, hi⟩ := hgate L hL j
    obtain ⟨cfg, hcfg, hcg, x, hx1, hx2⟩ := exists_scheduled_gate h
      (fun i : centers => (i : Bdry Y)) color
      (scheduleGrowth (packingBound d 32) (macroNetScale R)) micro 0 hsep htotal hoverlap
      hg.le hmicro hslope' hdepth2 hd hmicroR i
    refine ⟨cfg, hcfg, ?_, x, hx1, hx2⟩
    rw [hi, hcg]
    rfl

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.offset_mem_stage_iff,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.stage_zero,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.thickening_subset_stage,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.sliceGate_input_subset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.sliceGate_output,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.stage_diff_subset,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.sliceGate_disjoint,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_slice_circuit,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.hasReferenceGrowth_of_twoSidedBalls] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
