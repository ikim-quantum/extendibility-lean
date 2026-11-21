import ExtendibilityPaper.SectionNine.BridgeReferenceCollarCalibration
import ExtendibilityPaper.SectionNine.BridgeAttachmentLocalRim

/-! The calibrated boundary chart of an attachment at the rim of a face.

The rim chart of an attachment reads a point of either sheet in the normal
coordinates `(s,t)` of that sheet and takes the square root of the slit.
Here the universal calibration is applied to `(s,t)` on both sheets before
the square root.

On a closed sheet the calibration is `calibHalf`, a homeomorphism of the
window `-1 < s`, `t < 1` of the half-plane onto the open unit half disk
which keeps the boundary and both boundary rays. On the square root side
it becomes `rootCalibration`, the map which on each quadrant of the
half-plane folds, calibrates and unfolds again. The two quadrant formulas
agree on the common ray because the calibration keeps the glued ray, so
`rootCalibration` is an open partial homeomorphism of the half-plane. Only
continuity is claimed for it at the tip.

`RimData.calibratedChart` is the rim chart followed by `rootCalibration`
in the normal factor. It has the same source. On the middle sheet and on
the end sheet it is the product of the rim direction with the slit chart
of the calibrated normal coordinates. A map of attachments which turns the
face parameter on both collars acts in two calibrated charts by the turn
of the rim direction alone. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
open ExtendibilityPaper.SectionNine.BridgeSlitRim (Half Glue Slit plus minus foldPoint)
open ExtendibilityPaper.SectionNine.BridgeSlitRim.CollarCalibration

namespace LocalRim

/-! ### The calibration on a closed sheet -/

/-- The calibration of the normal coordinates of a closed sheet. -/
def calibHalf (p : Half) : Half :=
  ((calibrate (p.1,p.2.val)).1,
    ⟨max (calibrate (p.1,p.2.val)).2 0,Set.mem_Ici.mpr (le_max_right _ _)⟩)

/-- The inverse calibration of the normal coordinates of a closed sheet. -/
def calibHalfInv (P : Half) : Half :=
  ((calibrateInv (P.1,P.2.val)).1,
    ⟨max (calibrateInv (P.1,P.2.val)).2 0,Set.mem_Ici.mpr (le_max_right _ _)⟩)

/-- The part of a closed sheet on which the calibration is used. -/
def sheetDomain : Set Half := {p | -1 < p.1 ∧ p.2.val < 1}

/-- The open unit half disk of calibrated normal coordinates. -/
def sheetDisk : Set Half := {P | P.1^2 + P.2.val^2 < 1}

theorem isOpen_sheetDomain : IsOpen sheetDomain :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

theorem isOpen_sheetDisk : IsOpen sheetDisk :=
  isOpen_lt ((continuous_fst.pow 2).add ((continuous_subtype_val.comp continuous_snd).pow 2))
    continuous_const

theorem calibHalf_val {p : Half} (hp : p ∈ sheetDomain) :
    ((calibHalf p).1,(calibHalf p).2.val) = calibrate (p.1,p.2.val) :=
  Prod.ext rfl (max_eq_left (calibrate_snd_nonneg (p:=(p.1,p.2.val)) hp.1.le p.2.property hp.2.le))

theorem calibHalfInv_val {P : Half} (hP : P ∈ sheetDisk) :
    ((calibHalfInv P).1,(calibHalfInv P).2.val) = calibrateInv (P.1,P.2.val) :=
  Prod.ext rfl (max_eq_left (calibrateInv_snd_nonneg (P:=(P.1,P.2.val)) hP P.2.property))

theorem calibHalf_mem {p : Half} (hp : p ∈ sheetDomain) : calibHalf p ∈ sheetDisk := by
  have d := calibrate_mem_disk (p:=(p.1,p.2.val)) hp.1 hp.2
  rw [← calibHalf_val hp] at d
  exact d

theorem calibHalfInv_mem {P : Half} (hP : P ∈ sheetDisk) : calibHalfInv P ∈ sheetDomain := by
  have d := calibrateInv_mem (P:=(P.1,P.2.val)) hP
  rw [← calibHalfInv_val hP] at d
  exact d

theorem calibHalfInv_calibHalf {p : Half} (hp : p ∈ sheetDomain) :
    calibHalfInv (calibHalf p) = p := by
  have w := calibHalfInv_val (calibHalf_mem hp)
  rw [calibHalf_val hp,calibrateInv_calibrate (p:=(p.1,p.2.val)) hp.1 hp.2] at w
  have w1 : (calibHalfInv (calibHalf p)).1 = p.1 := congrArg (fun q : ℝ × ℝ => q.1) w
  have w2 : (calibHalfInv (calibHalf p)).2.val = p.2.val := congrArg (fun q : ℝ × ℝ => q.2) w
  exact Prod.ext w1 (Subtype.ext w2)

theorem calibHalf_calibHalfInv {P : Half} (hP : P ∈ sheetDisk) :
    calibHalf (calibHalfInv P) = P := by
  have w := calibHalf_val (calibHalfInv_mem hP)
  rw [calibHalfInv_val hP,calibrate_calibrateInv (P:=(P.1,P.2.val)) hP] at w
  have w1 : (calibHalf (calibHalfInv P)).1 = P.1 := congrArg (fun q : ℝ × ℝ => q.1) w
  have w2 : (calibHalf (calibHalfInv P)).2.val = P.2.val := congrArg (fun q : ℝ × ℝ => q.2) w
  exact Prod.ext w1 (Subtype.ext w2)

/-- On the boundary of a sheet the calibration is `s ↦ s / (2 + s)`. -/
theorem calibHalf_boundary {p : Half} (hp : p ∈ sheetDomain) (h0 : p.2.val = 0) :
    calibHalf p = (p.1/(2+p.1),⟨0,le_refl (0:ℝ)⟩) := by
  have v := calibHalf_val hp
  rw [h0,calibrate_boundary hp.1] at v
  have v1 : (calibHalf p).1 = p.1/(2+p.1) := congrArg (fun q : ℝ × ℝ => q.1) v
  have v2 : (calibHalf p).2.val = 0 := congrArg (fun q : ℝ × ℝ => q.2) v
  exact Prod.ext v1 (Subtype.ext v2)

/-- The calibration keeps the glued ray. -/
theorem calibHalf_glue {p : Half} (hp : p ∈ sheetDomain) (h0 : p.2.val = 0) (hs : p.1 ≤ 0) :
    plus (calibHalf p) = minus (calibHalf p) := by
  rw [calibHalf_boundary hp h0]
  exact plus_eq_minus_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hs (by linarith [hp.1]))

/-- The calibration keeps the complement of the glued ray. -/
theorem calibHalf_pos {p : Half} (hp : p ∈ sheetDomain) (h : 0 < p.2.val ∨ 0 < p.1) :
    0 < (calibHalf p).2.val ∨ 0 < (calibHalf p).1 := by
  by_cases t : 0 < p.2.val
  · left
    have v := congrArg Prod.snd (calibHalf_val hp)
    change (calibHalf p).2.val = (calibrate (p.1,p.2.val)).2 at v
    rw [v]
    exact calibrate_snd_pos (p:=(p.1,p.2.val)) hp.1.le t hp.2.le
  · right
    have t0 : p.2.val = 0 := le_antisymm (not_lt.mp t) p.2.property
    have s : 0 < p.1 := h.resolve_left t
    rw [calibHalf_boundary hp t0]
    exact div_pos s (by linarith)

theorem calibHalfInv_ray {P : Half} (hP : P ∈ sheetDisk) (h0 : P.2.val = 0) (hs : P.1 ≤ 0) :
    (calibHalfInv P).2.val = 0 ∧ (calibHalfInv P).1 ≤ 0 := by
  have mem := calibHalfInv_mem hP
  by_contra not
  have pos : 0 < (calibHalfInv P).2.val ∨ 0 < (calibHalfInv P).1 := by
    by_cases t : 0 < (calibHalfInv P).2.val
    · exact Or.inl t
    · right
      have t0 : (calibHalfInv P).2.val = 0 := le_antisymm (not_lt.mp t) (calibHalfInv P).2.property
      by_contra s
      exact not ⟨t0,not_lt.mp s⟩
  have img := calibHalf_pos mem pos
  rw [calibHalf_calibHalfInv hP] at img
  rcases img with a|a <;> linarith

theorem calibHalfInv_glue {P : Half} (hP : P ∈ sheetDisk) (h0 : P.2.val = 0) (hs : P.1 ≤ 0) :
    plus (calibHalfInv P) = minus (calibHalfInv P) := by
  obtain ⟨t0,s⟩ := calibHalfInv_ray hP h0 hs
  have e : calibHalfInv P = ((calibHalfInv P).1,⟨0,le_refl (0:ℝ)⟩) :=
    Prod.ext rfl (Subtype.ext t0)
  rw [e]
  exact plus_eq_minus_of_nonpos _ s

theorem calibHalfInv_pos {P : Half} (hP : P ∈ sheetDisk) (h : 0 < P.2.val ∨ 0 < P.1) :
    0 < (calibHalfInv P).2.val ∨ 0 < (calibHalfInv P).1 := by
  have mem := calibHalfInv_mem hP
  by_contra not
  obtain ⟨a,b⟩ := not_or.mp not
  have t0 : (calibHalfInv P).2.val = 0 := le_antisymm (not_lt.mp a) (calibHalfInv P).2.property
  have bd := calibHalf_boundary mem t0
  rw [calibHalf_calibHalfInv hP] at bd
  have P2 : P.2.val = 0 := congrArg (fun q : Half => q.2.val) bd
  have P1 : P.1 = (calibHalfInv P).1/(2+(calibHalfInv P).1) := congrArg Prod.fst bd
  have neg : P.1 ≤ 0 := by
    rw [P1]
    exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp b) (by linarith [mem.1])
  rcases h with h|h <;> linarith

theorem continuousOn_calibHalf : ContinuousOn calibHalf sheetDomain := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have inner : Continuous fun q : Half => ((q.1,q.2.val) : ℝ × ℝ) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have base : ContinuousAt (fun q : Half => calibrate (q.1,q.2.val)) p :=
    ContinuousAt.comp (g:=calibrate) (f:=fun q : Half => ((q.1,q.2.val) : ℝ × ℝ))
      (smooth_calibrate (p:=(p.1,p.2.val)) hp.1.le hp.2.le).continuousAt inner.continuousAt
  have c1 : ContinuousAt (fun q : Half => (calibrate (q.1,q.2.val)).1) p :=
    continuous_fst.continuousAt.comp base
  have c2 : ContinuousAt (fun q : Half => max (calibrate (q.1,q.2.val)).2 0) p :=
    (continuous_snd.continuousAt.comp base).max continuousAt_const
  have c3 : ContinuousAt (fun q : Half => (calibHalf q).2) p :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr c2
  exact c1.prodMk c3

theorem continuousOn_calibHalfInv : ContinuousOn calibHalfInv sheetDisk := by
  intro P hP
  apply ContinuousAt.continuousWithinAt
  have inner : Continuous fun q : Half => ((q.1,q.2.val) : ℝ × ℝ) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have base : ContinuousAt (fun q : Half => calibrateInv (q.1,q.2.val)) P :=
    ContinuousAt.comp (g:=calibrateInv) (f:=fun q : Half => ((q.1,q.2.val) : ℝ × ℝ))
      (smooth_calibrateInv (P:=(P.1,P.2.val)) hP).continuousAt inner.continuousAt
  have c1 : ContinuousAt (fun q : Half => (calibrateInv (q.1,q.2.val)).1) P :=
    continuous_fst.continuousAt.comp base
  have c2 : ContinuousAt (fun q : Half => max (calibrateInv (q.1,q.2.val)).2 0) P :=
    (continuous_snd.continuousAt.comp base).max continuousAt_const
  have c3 : ContinuousAt (fun q : Half => (calibHalfInv q).2) P :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr c2
  exact c1.prodMk c3

/-- The calibration of a closed sheet. -/
def sheetCalibration : OpenPartialHomeomorph Half Half where
  toFun := calibHalf
  invFun := calibHalfInv
  source := sheetDomain
  target := sheetDisk
  map_source' := fun _ => calibHalf_mem
  map_target' := fun _ => calibHalfInv_mem
  left_inv' := fun _ => calibHalfInv_calibHalf
  right_inv' := fun _ => calibHalf_calibHalfInv
  open_source := isOpen_sheetDomain
  open_target := isOpen_sheetDisk
  continuousOn_toFun := continuousOn_calibHalf
  continuousOn_invFun := continuousOn_calibHalfInv

/-! ### A sheet map on the square root side -/

/-- A map of closed sheets read through the square root: fold, apply the
map on the sheet selected by the sign, and unfold on the same sheet. -/
def rootOf (A : Half → Half) (z : Half) : Half :=
  if 0 ≤ z.1 then plus (A (foldPoint z)) else minus (A (foldPoint z))

theorem rootOf_of_nonneg (A : Half → Half) {z : Half} (h : 0 ≤ z.1) :
    rootOf A z = plus (A (foldPoint z)) := by
  simp only [rootOf,h,↓reduceIte]

theorem rootOf_of_neg (A : Half → Half) {z : Half} (h : ¬ 0 ≤ z.1) :
    rootOf A z = minus (A (foldPoint z)) := by
  simp only [rootOf,h,↓reduceIte]

theorem foldPoint_rootOf (A : Half → Half) (z : Half) :
    foldPoint (rootOf A z) = A (foldPoint z) := by
  by_cases h : 0 ≤ z.1
  · rw [rootOf_of_nonneg A h,foldPoint_plus]
  · rw [rootOf_of_neg A h,foldPoint_minus]

/-- The horizontal square root coordinate vanishes only on the glued ray. -/
theorem ray_of_plus_fst_eq_zero {p : Half} (h : (plus p).1 = 0) : p.2.val = 0 ∧ p.1 ≤ 0 := by
  have e := foldPoint_plus p
  have e1 : (plus p).1^2 - (plus p).2.val^2 = p.1 := congrArg Prod.fst e
  have e2 : 2 * |(plus p).1| * (plus p).2.val = p.2.val := congrArg (fun q : Half => q.2.val) e
  rw [h] at e1 e2
  constructor
  · rw [← e2]
    simp
  · nlinarith [sq_nonneg (plus p).2.val]

theorem plus_fst_pos {p : Half} (h : 0 < p.2.val ∨ 0 < p.1) : 0 < (plus p).1 := by
  by_contra not
  have z : (plus p).1 = 0 := le_antisymm (not_lt.mp not) (plus_fst_nonneg p)
  obtain ⟨t0,s⟩ := ray_of_plus_fst_eq_zero z
  rcases h with h|h <;> linarith

theorem rootOf_plus (A : Half → Half) (p : Half) : rootOf A (plus p) = plus (A p) := by
  rw [rootOf_of_nonneg A (plus_fst_nonneg p),foldPoint_plus]

theorem rootOf_minus {A : Half → Half} {U : Set Half}
    (glue : ∀ p ∈ U, p.2.val = 0 → p.1 ≤ 0 → plus (A p) = minus (A p)) {p : Half} (hp : p ∈ U) :
    rootOf A (minus p) = minus (A p) := by
  by_cases h : 0 ≤ (minus p).1
  · have z : (plus p).1 = 0 := by
      have flip : (minus p).1 = -(plus p).1 := rfl
      linarith [plus_fst_nonneg p]
    obtain ⟨t0,s⟩ := ray_of_plus_fst_eq_zero z
    rw [rootOf_of_nonneg A h,foldPoint_minus]
    exact glue p hp t0 s
  · rw [rootOf_of_neg A h,foldPoint_minus]

theorem continuousOn_rootOf {A : Half → Half} {U : Set Half} (cA : ContinuousOn A U)
    (glue : ∀ p ∈ U, p.2.val = 0 → p.1 ≤ 0 → plus (A p) = minus (A p)) :
    ContinuousOn (rootOf A) {z | foldPoint z ∈ U} := by
  have comp : ContinuousOn (fun z : Half => A (foldPoint z)) {z | foldPoint z ∈ U} :=
    cA.comp continuous_foldPoint.continuousOn (fun z hz => hz)
  change ContinuousOn (fun z : Half => if 0 ≤ z.1 then plus (A (foldPoint z))
    else minus (A (foldPoint z))) {z | foldPoint z ∈ U}
  apply ContinuousOn.if
  · rintro z ⟨hz,fr⟩
    have z0 : (0:ℝ) = z.1 := frontier_le_subset_eq continuous_const continuous_fst fr
    obtain ⟨neg,zero⟩ := foldPoint_of_fst_eq_zero z0.symm
    exact glue _ hz zero neg
  · exact (continuous_plus.comp_continuousOn comp).mono inter_subset_left
  · exact (continuous_minus.comp_continuousOn comp).mono inter_subset_left

theorem rootOf_inverse {A B : Half → Half} {U : Set Half} (inv : ∀ p ∈ U, B (A p) = p)
    (pos : ∀ p ∈ U, (0 < p.2.val ∨ 0 < p.1) → (0 < (A p).2.val ∨ 0 < (A p).1)) {z : Half}
    (hz : foldPoint z ∈ U) : rootOf B (rootOf A z) = z := by
  have fa := foldPoint_rootOf A z
  by_cases h : 0 ≤ z.1
  · have s : 0 ≤ (rootOf A z).1 := by
      rw [rootOf_of_nonneg A h]
      exact plus_fst_nonneg _
    rw [rootOf_of_nonneg B s,fa,inv _ hz,plus_foldPoint h]
  · have neg : z.1 < 0 := not_le.mp h
    have off : 0 < (foldPoint z).2.val ∨ 0 < (foldPoint z).1 := by
      by_cases b : 0 < z.2.val
      · left
        change 0 < 2 * |z.1| * z.2.val
        exact mul_pos (mul_pos (by norm_num) (abs_pos.mpr neg.ne)) b
      · right
        have b0 : z.2.val = 0 := le_antisymm (not_lt.mp b) z.2.property
        change 0 < z.1^2 - z.2.val^2
        rw [b0]
        nlinarith
    have s : ¬ 0 ≤ (rootOf A z).1 := by
      rw [rootOf_of_neg A h]
      have flip : (minus (A (foldPoint z))).1 = -(plus (A (foldPoint z))).1 := rfl
      have p := plus_fst_pos (pos _ hz off)
      rw [flip]
      linarith
    rw [rootOf_of_neg B s,fa,inv _ hz,minus_foldPoint h]

/-- The calibration read through the square root of the slit: an open
partial homeomorphism of the half-plane around the tip. On each of the two
quadrants it is the calibration of the corresponding sheet. -/
def rootCalibration : OpenPartialHomeomorph Half Half where
  toFun := rootOf calibHalf
  invFun := rootOf calibHalfInv
  source := {z | foldPoint z ∈ sheetDomain}
  target := {z | foldPoint z ∈ sheetDisk}
  map_source' z hz := by
    change foldPoint (rootOf calibHalf z) ∈ sheetDisk
    rw [foldPoint_rootOf]
    exact calibHalf_mem hz
  map_target' z hz := by
    change foldPoint (rootOf calibHalfInv z) ∈ sheetDomain
    rw [foldPoint_rootOf]
    exact calibHalfInv_mem hz
  left_inv' _ hz := rootOf_inverse (fun _ hp => calibHalfInv_calibHalf hp)
    (fun _ hp => calibHalf_pos hp) hz
  right_inv' _ hz := rootOf_inverse (fun _ hP => calibHalf_calibHalfInv hP)
    (fun _ hP => calibHalfInv_pos hP) hz
  open_source := isOpen_sheetDomain.preimage continuous_foldPoint
  open_target := isOpen_sheetDisk.preimage continuous_foldPoint
  continuousOn_toFun := continuousOn_rootOf continuousOn_calibHalf (fun _ hp => calibHalf_glue hp)
  continuousOn_invFun :=
    continuousOn_rootOf continuousOn_calibHalfInv (fun _ hP => calibHalfInv_glue hP)

/-- On the first sheet the root calibration is the calibration of the sheet. -/
theorem rootCalibration_inl (p : Half) :
    rootCalibration (BridgeSlitRim.chart (Quot.mk Glue (Sum.inl p))) =
      BridgeSlitRim.chart (Quot.mk Glue (Sum.inl (calibHalf p))) :=
  rootOf_plus calibHalf p

/-- On the second sheet the root calibration is the calibration of the sheet. -/
theorem rootCalibration_inr {p : Half} (hp : p ∈ sheetDomain) :
    rootCalibration (BridgeSlitRim.chart (Quot.mk Glue (Sum.inr p))) =
      BridgeSlitRim.chart (Quot.mk Glue (Sum.inr (calibHalf p))) :=
  rootOf_minus (U:=sheetDomain) (fun _ hq => calibHalf_glue hq) hp

/-- The root calibration fixes the tip. -/
theorem rootCalibration_tip :
    rootCalibration (BridgeSlitRim.chart (Quot.mk Glue (Sum.inl (0,⟨0,le_refl (0:ℝ)⟩)))) =
      BridgeSlitRim.chart (Quot.mk Glue (Sum.inl (0,⟨0,le_refl (0:ℝ)⟩))) := by
  have mem : ((0,⟨0,le_refl (0:ℝ)⟩) : Half) ∈ sheetDomain := ⟨by norm_num,by norm_num⟩
  rw [rootCalibration_inl,calibHalf_boundary mem rfl]
  simp

/-- Away from the glued ray the calibrated square root coordinates of a
sheet are a smooth function of its normal coordinates. -/
theorem smooth_calibrated_sheet {p : ℝ × ℝ} (hs : -1 ≤ p.1) (ht : p.2 ≤ 1)
    (h : 0 < BridgeSlitRim.length (calibrate p).1 (calibrate p).2 + (calibrate p).1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => BridgeSlitRim.sheetTransition (calibrate q)) p :=
  ContDiffAt.comp (g:=BridgeSlitRim.sheetTransition) (f:=calibrate) p
    (BridgeSlitRim.smooth_sheetTransition h) (smooth_calibrate hs ht)

/-! ### The calibrated rim chart -/

variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "T" => RoundBall.Boundary m
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

namespace RimData
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)} {i : Bool}
variable (D : RimData f h i)

omit [NeZero m] in
theorem window_subset_sheetDomain : window D.ε D.δ ⊆ sheetDomain := fun p hp =>
  ⟨by linarith [(abs_lt.mp hp.1).1,D.ε_lt],by linarith [hp.2,D.δ_lt]⟩

/-- The boundary chart of the attachment at the rim of face `i` in the
calibrated normal coordinates. -/
def calibratedChart : OpenPartialHomeomorph (Attachment f h) (RoundBall.Boundary m × Half) :=
  D.rimChart.trans ((OpenPartialHomeomorph.refl (RoundBall.Boundary m)).prod rootCalibration)

theorem calibratedChart_apply (q : Attachment f h) :
    D.calibratedChart q = ((D.rimChart q).1,rootCalibration (D.rimChart q).2) := rfl

/-- The calibrated chart has the source of the rim chart. -/
theorem calibratedChart_source : D.calibratedChart.source = D.rimChart.source := by
  change D.rimChart.source ∩ D.rimChart ⁻¹' ((univ : Set T) ×ˢ {z | foldPoint z ∈ sheetDomain}) = _
  apply inter_eq_left.mpr
  intro q hq
  have tgt : foldPoint (D.rimChart q).2 ∈ window D.ε D.δ := D.rimChart.map_source hq
  exact ⟨mem_univ _,D.window_subset_sheetDomain tgt⟩

/-- The calibrated chart on the middle sheet. -/
theorem calibratedChart_middle (θ : T) {p : Half} (hp : p ∈ window D.ε D.δ) :
    Attachment.middle f h (sheetVec D.F θ p) ∈ D.calibratedChart.source ∧
      D.calibratedChart (Attachment.middle f h (sheetVec D.F θ p)) =
        (θ,BridgeSlitRim.chart (Quot.mk Glue (Sum.inl (calibHalf p)))) := by
  obtain ⟨src,val⟩ := D.rimChart_middle θ hp
  refine ⟨by rw [calibratedChart_source]; exact src,?_⟩
  rw [calibratedChart_apply,val]
  exact Prod.ext rfl (rootCalibration_inl p)

/-- The calibrated chart on the end sheet. -/
theorem calibratedChart_tip (θ : T) {p : Half} (hp : p ∈ window D.ε D.δ) :
    Attachment.tip f h i (sheetVec D.H θ p) ∈ D.calibratedChart.source ∧
      D.calibratedChart (Attachment.tip f h i (sheetVec D.H θ p)) =
        (θ,BridgeSlitRim.chart (Quot.mk Glue (Sum.inr (calibHalf p)))) := by
  obtain ⟨src,val⟩ := D.rimChart_tip θ hp
  refine ⟨by rw [calibratedChart_source]; exact src,?_⟩
  rw [calibratedChart_apply,val]
  exact Prod.ext rfl (rootCalibration_inr (D.window_subset_sheetDomain hp))

end RimData

/-- A map of attachments which is the turn of the face parameter on the
collars of both sheets is the turn of the rim direction in the calibrated
charts. Both calibrated normal coordinates are unchanged, at the rim as
well. -/
theorem calibratedChart_turn {f h g k : Bool → RoundBall.Source m → S} {i : Bool}
    (D : RimData f h i) (D' : RimData g k i) (hε : D'.ε = D.ε) (hδ : D'.δ = D.δ)
    (quarter : D.δ ≤ 1/4) (O : E ≃ₗᵢ[ℝ] E) {Φ : Attachment f h → Attachment g k}
    (middle : ∀ p : P, p.2 ∈ ball (0:E) (1+D.ε) → -1/4 ≤ p.1 → p.1 ≤ 0 →
      Φ (Attachment.middle f h (innerCollar D.F p)) =
        Attachment.middle g k (innerCollar D'.F (seamTurn O p)))
    (tip : ∀ p : P, p.2 ∈ ball (0:E) (1+D.ε) → 0 ≤ p.1 → p.1 ≤ 1/4 →
      Φ (Attachment.tip f h i (outerCollar D.H p)) =
        Attachment.tip g k i (outerCollar D'.H (seamTurn O p))) :
    ∀ q ∈ D.calibratedChart.source, Φ q ∈ D'.calibratedChart.source ∧
      D'.calibratedChart (Φ q) = (turn O (D.calibratedChart q).1,(D.calibratedChart q).2) := by
  intro q hq
  rw [RimData.calibratedChart_source] at hq
  obtain ⟨src,val⟩ := (rimChart_turn D D' hε hδ quarter O middle tip).2 q hq
  refine ⟨by rw [RimData.calibratedChart_source]; exact src,?_⟩
  rw [RimData.calibratedChart_apply,RimData.calibratedChart_apply,val]

end LocalRim

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.sheetCalibration,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.rootCalibration,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.rootCalibration_inl,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.rootCalibration_inr,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.smooth_calibrated_sheet,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.calibratedChart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.calibratedChart_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.calibratedChart_middle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.RimData.calibratedChart_tip,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.LocalRim.calibratedChart_turn] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
