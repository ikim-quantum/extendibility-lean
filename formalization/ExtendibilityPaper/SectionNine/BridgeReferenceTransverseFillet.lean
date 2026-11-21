import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChangeUnion
import ExtendibilityPaper.SectionNine.BridgeCapLabeledHoles

/-! The fillet reference body of the capped handle.

The wall function and the cap function are explicit. Near the two rims the
capped handle is the union of their nonpositive sets. The fillet body at
scale `σ` replaces this union, in the seam bands `| |t| - 3 | ≤ 2 σ`, by
the nonpositive set of the smooth union of the two functions.

The body is compact and differs from the capped handle only in the seam
zone `| |t| - 3 | < σ`, `| ‖x‖² - 1 | ≤ 3 σ`. It is the image of the closed
unit ball under a global diffeomorphism, by the radial recognition. At each
of its frontier points near a rim it has a local defining function whose
derivative is positive on every direction which is outward for both the
wall function and the cap function. No smallness of `σ` relative to such a
direction is needed, and the direction need not be radial. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m
local notation "V" => Ambient (m+1)

/-- The wall function. Between the cap centers its nonpositive set is the
handle. -/
def wallFun (q : ℝ × Ambient m) : ℝ := ‖q.2‖ ^ 2 - (2 - (q.1 / 3) ^ 2) ^ 2

/-- The cap function. Its nonpositive set is the union of the two round
caps. -/
def capFun (q : ℝ × Ambient m) : ℝ := (|q.1| - 3) ^ 2 + ‖q.2‖ ^ 2 - 1

/-- The smooth union of the wall and cap functions at scale `σ`. -/
def filletFun (σ : ℝ) : ℝ × Ambient m → ℝ := smoothUnion σ wallFun capFun

/-- The fillet body at scale `σ`. -/
def filletBody (m : ℕ) (σ : ℝ) : Set (ℝ × Ambient m) :=
  (handleBody m ∩ {q | σ ≤ abs (|q.1| - 3)}) ∪
    {q | abs (|q.1| - 3) ≤ 2 * σ ∧ filletFun σ q ≤ 0}

/-- The seam zone at scale `σ`. The fillet body and the capped handle
agree off it. -/
def seamZone (m : ℕ) (σ : ℝ) : Set (ℝ × Ambient m) :=
  {q | abs (|q.1| - 3) < σ ∧ abs (‖q.2‖ ^ 2 - 1) ≤ 3 * σ}

private theorem gap_formula (a : ℝ) :
    1 - (a - 3) ^ 2 - (2 - a ^ 2 / 9) ^ 2 - (a - 3) =
      (a - 3) / 3 - 7 * (a - 3) ^ 2 / 9 - (2 * (a - 3) / 3 + (a - 3) ^ 2 / 9) ^ 2 := by
  ring

private theorem gap_eq (t : ℝ) (x : E) :
    wallFun (t,x) - capFun (t,x) = 1 - (|t| - 3) ^ 2 - (2 - |t| ^ 2 / 9) ^ 2 := by
  have sq : (t / 3) ^ 2 = |t| ^ 2 / 9 := by rw [div_pow,sq_abs]; norm_num
  change ‖x‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 - ((|t| - 3) ^ 2 + ‖x‖ ^ 2 - 1) = _
  rw [sq]
  ring

/-- Beyond a cap center the wall function exceeds the cap function by at
least the axial distance from the center height. -/
theorem gap_ge {t : ℝ} (x : E) (h3 : 3 ≤ |t|) (h : |t| ≤ 3 + 1 / 4) :
    |t| - 3 ≤ wallFun (t,x) - capFun (t,x) := by
  rw [gap_eq]
  have key := gap_formula |t|
  set s := |t| - 3 with hs
  have s0 : 0 ≤ s := by linarith
  have s1 : s ≤ 1 / 4 := by linarith
  have ss : s ^ 2 ≤ s / 4 := by nlinarith
  have q0 : 0 ≤ 2 * s / 3 + s ^ 2 / 9 := by positivity
  have q1 : 2 * s / 3 + s ^ 2 / 9 ≤ 25 * s / 36 := by linarith
  have q2 : (2 * s / 3 + s ^ 2 / 9) ^ 2 ≤ (25 * s / 36) ^ 2 := pow_le_pow_left₀ q0 q1 2
  have q3 : (25 * s / 36) ^ 2 = 625 / 1296 * s ^ 2 := by ring
  nlinarith

/-- Before a cap center the cap function exceeds the wall function by at
least the axial distance from the center height. -/
theorem gap_le {t : ℝ} (x : E) (h3 : |t| ≤ 3) :
    wallFun (t,x) - capFun (t,x) ≤ |t| - 3 := by
  rw [gap_eq]
  have key := gap_formula |t|
  set s := |t| - 3 with hs
  have s0 : s ≤ 0 := by linarith
  nlinarith [sq_nonneg s,sq_nonneg (2 * s / 3 + s ^ 2 / 9)]

/-- The squared wall radius near a center height. -/
theorem wall_radius_bounds {t ρ : ℝ} (near : abs (|t| - 3) ≤ ρ) (small : ρ ≤ 1 / 4) :
    1 - 2 * ρ ≤ (2 - (t / 3) ^ 2) ^ 2 ∧ (2 - (t / 3) ^ 2) ^ 2 ≤ 1 + 2 * ρ := by
  have sq : (t / 3) ^ 2 = |t| ^ 2 / 9 := by rw [div_pow,sq_abs]; norm_num
  have form : 2 - |t| ^ 2 / 9 = 1 - (2 * (|t| - 3) / 3 + (|t| - 3) ^ 2 / 9) := by ring
  rw [sq,form]
  set s := |t| - 3 with hs
  obtain ⟨lo,hi⟩ := abs_le.mp near
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans near
  have ss : s ^ 2 ≤ ρ ^ 2 := sq_le_sq' lo hi
  have ρρ : ρ ^ 2 ≤ ρ / 4 := by nlinarith
  have q1 : 2 * s / 3 + s ^ 2 / 9 ≤ 25 * ρ / 36 := by linarith
  have q0 : -(25 * ρ / 36) ≤ 2 * s / 3 + s ^ 2 / 9 := by nlinarith [sq_nonneg s]
  have q2 : (2 * s / 3 + s ^ 2 / 9) ^ 2 ≤ (25 * ρ / 36) ^ 2 := sq_le_sq' q0 q1
  have q3 : (25 * ρ / 36) ^ 2 = 625 / 1296 * ρ ^ 2 := by ring
  constructor
  · nlinarith [sq_nonneg (2 * s / 3 + s ^ 2 / 9)]
  · nlinarith

/-- Between the center heights the capped handle is the nonpositive set of
the wall function. -/
theorem handleBody_iff_wall {t : ℝ} (x : E) (h3 : |t| ≤ 3) :
    (t,x) ∈ handleBody m ↔ wallFun (t,x) ≤ 0 := by
  have wall : 0 ≤ 2 - (t / 3) ^ 2 := by
    have q := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 3)).mpr h3
    rw [sq_abs] at q
    rw [div_pow]
    linarith
  rw [handleBody_slice]
  simp only [h3,↓reduceIte]
  change _ ↔ ‖x‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 ≤ 0
  rw [sub_nonpos,sq_le_sq₀ (norm_nonneg x) wall]

/-- Beyond the center heights the capped handle is the nonpositive set of
the cap function. -/
theorem handleBody_iff_cap {t : ℝ} (x : E) (h3 : 3 < |t|) :
    (t,x) ∈ handleBody m ↔ capFun (t,x) ≤ 0 := by
  rw [handleBody_slice]
  simp only [not_le.mpr h3,↓reduceIte]
  change _ ↔ (|t| - 3) ^ 2 + ‖x‖ ^ 2 - 1 ≤ 0
  rw [sub_nonpos]

/-- At the two edges of a seam band the smooth union already cuts out the
capped handle. -/
theorem fillet_edge {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) {t : ℝ} (x : E)
    (lo : σ ≤ abs (|t| - 3)) (hi : abs (|t| - 3) ≤ 2 * σ) :
    (t,x) ∈ handleBody m ↔ filletFun σ (t,x) ≤ 0 := by
  rcases le_abs.mp lo with pos|neg
  · have h3 : 3 < |t| := by linarith
    have up : |t| ≤ 3 + 1 / 4 := by linarith [(abs_le.mp hi).2]
    have gap := gap_ge x h3.le up
    rw [handleBody_iff_cap x h3,filletFun,smoothUnion_of_ge hσ (by linarith)]
  · have h3 : |t| ≤ 3 := by linarith
    have gap := gap_le x h3
    rw [handleBody_iff_wall x h3,filletFun,smoothUnion_of_le hσ (by linarith)]

/-- Off the open seam bands the fillet body is the capped handle. -/
theorem fillet_outside {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) (t : ℝ) (x : E)
    (far : σ ≤ abs (|t| - 3)) : (t,x) ∈ filletBody m σ ↔ (t,x) ∈ handleBody m := by
  constructor
  · rintro (h|h)
    · exact h.1
    · exact (fillet_edge hσ small x far h.1).mpr h.2
  · exact fun h => Or.inl ⟨h,far⟩

/-- In the doubled seam bands the fillet body is the nonpositive set of the
smooth union. -/
theorem fillet_band {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) (t : ℝ) (x : E)
    (near : abs (|t| - 3) < 2 * σ) : (t,x) ∈ filletBody m σ ↔ filletFun σ (t,x) ≤ 0 := by
  constructor
  · rintro (h|h)
    · exact (fillet_edge hσ small x h.2 near.le).mp h.1
    · exact h.2
  · exact fun h => Or.inr ⟨near.le,h⟩

/-- The fillet body and the capped handle agree off the seam zone. -/
theorem fillet_agree {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) (q : P) (off : q ∉ seamZone m σ) :
    q ∈ filletBody m σ ↔ q ∈ handleBody m := by
  obtain ⟨t,x⟩ := q
  by_cases far : σ ≤ abs (|t| - 3)
  · exact fillet_outside hσ small t x far
  have near : abs (|t| - 3) < σ := not_le.mp far
  have radius : 3 * σ < abs (‖x‖ ^ 2 - 1) := by
    by_contra h
    exact off ⟨near,not_lt.mp h⟩
  obtain ⟨mlo,mhi⟩ := wall_radius_bounds (t:=t) near.le (by linarith)
  obtain ⟨slo,shi⟩ := abs_lt.mp near
  have ss : (|t| - 3) ^ 2 ≤ σ ^ 2 := sq_le_sq' slo.le shi.le
  have σσ : σ ^ 2 ≤ σ / 8 := by nlinarith
  have wall : wallFun (t,x) = ‖x‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 := rfl
  have cap : capFun (t,x) = (|t| - 3) ^ 2 + ‖x‖ ^ 2 - 1 := rfl
  rw [fillet_band hσ small t x (by linarith)]
  rcases lt_abs.mp radius with big|tiny
  · have wpos : σ < wallFun (t,x) := by rw [wall]; linarith
    have cpos : σ < capFun (t,x) := by rw [cap]; nlinarith [sq_nonneg (|t| - 3)]
    have fpos : 0 < filletFun σ (t,x) :=
      lt_of_lt_of_le (by linarith [lt_min wpos cpos]) (smoothUnion_ge hσ wallFun capFun (t,x))
    refine iff_of_false (not_le.mpr fpos) ?_
    by_cases h3 : |t| ≤ 3
    · rw [handleBody_iff_wall x h3]
      linarith
    · rw [handleBody_iff_cap x (not_le.mp h3)]
      linarith
  · have wneg : wallFun (t,x) < 0 := by rw [wall]; linarith
    have cneg : capFun (t,x) < 0 := by rw [cap]; linarith
    refine iff_of_true ((smoothUnion_le hσ wallFun capFun (t,x)).trans wneg.le) ?_
    by_cases h3 : |t| ≤ 3
    · exact (handleBody_iff_wall x h3).mpr wneg.le
    · exact (handleBody_iff_cap x (not_le.mp h3)).mpr cneg.le

theorem continuous_wallFun : Continuous (wallFun (m:=m)) := by
  unfold wallFun
  fun_prop

theorem continuous_capFun : Continuous (capFun (m:=m)) := by
  unfold capFun
  fun_prop

theorem continuous_filletFun (σ : ℝ) : Continuous (filletFun (m:=m) σ) :=
  continuous_wallFun.sub (continuous_const.mul (contDiff_ramp.continuous.comp
    (continuous_const.mul (continuous_wallFun.sub continuous_capFun))))

/-- The capped handle is compact. -/
theorem isCompact_handleBody : IsCompact (handleBody m) := by
  refine ((isCompact_Icc.prod (isCompact_closedBall (0:E) 1)).image
    smooth_physicalHandle.continuous).union ?_
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a:=(-4:ℝ)) (b:=4)).prod (isCompact_closedBall (0:E) 1)) ?_ ?_
  · exact isClosed_le (((continuous_fst.abs.sub continuous_const).pow 2).add
      (continuous_snd.norm.pow 2)) continuous_const
  · rintro ⟨t,x⟩ h
    have h' : (|t| - 3) ^ 2 + ‖x‖ ^ 2 ≤ 1 := h
    have ht : |t| ≤ 4 := by nlinarith [sq_nonneg ‖x‖,sq_nonneg (|t| - 4)]
    have hx : ‖x‖ ≤ 1 := by nlinarith [sq_nonneg (|t| - 3),norm_nonneg x]
    exact ⟨abs_le.mp ht,mem_closedBall_zero_iff.mpr hx⟩

/-- The fillet body is compact. -/
theorem isCompact_filletBody {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) :
    IsCompact (filletBody m σ) := by
  refine (isCompact_handleBody.inter_right (isClosed_le continuous_const
    (continuous_fst.abs.sub continuous_const).abs)).union ?_
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a:=(-4:ℝ)) (b:=4)).prod (isCompact_closedBall (0:E) 3)) ?_ ?_
  · exact (isClosed_le (continuous_fst.abs.sub continuous_const).abs continuous_const).inter
      (isClosed_le (continuous_filletFun σ) continuous_const)
  · rintro ⟨t,x⟩ ⟨near,neg⟩
    have near' : abs (|t| - 3) ≤ 2 * σ := near
    have neg' : filletFun σ (t,x) ≤ 0 := neg
    have ht : |t| ≤ 4 := by linarith [(abs_le.mp near').2]
    obtain ⟨-,mhi⟩ := wall_radius_bounds (t:=t) near' (by linarith)
    have low := (smoothUnion_ge hσ wallFun capFun (t,x)).trans neg'
    have wall : wallFun (t,x) = ‖x‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 := rfl
    have cap : capFun (t,x) = (|t| - 3) ^ 2 + ‖x‖ ^ 2 - 1 := rfl
    have sq : ‖x‖ ^ 2 ≤ 9 := by
      rcases min_le_iff.mp (show min (wallFun (t,x)) (capFun (t,x)) ≤ σ by linarith) with h|h
      · rw [wall] at h
        linarith
      · rw [cap] at h
        nlinarith [sq_nonneg (|t| - 3)]
    have hx : ‖x‖ ≤ 3 := by nlinarith [norm_nonneg x]
    exact ⟨abs_le.mp ht,mem_closedBall_zero_iff.mpr hx⟩

theorem contDiff_wallFun : ContDiff ℝ ∞ (wallFun (m:=m)) :=
  ((contDiff_norm_sq ℝ).comp contDiff_snd).sub
    ((contDiff_const.sub ((contDiff_fst.div_const 3).pow 2)).pow 2)

theorem contDiffAt_capFun {q : P} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ (capFun (m:=m)) q := by
  have a : ContDiffAt ℝ ∞ (fun p : P => |p.1|) q :=
    (contDiffAt_abs (n:=⊤) hq).comp q contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (fun p : P => ‖p.2‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_snd
  exact (((a.sub contDiffAt_const).pow 2).add b).sub contDiffAt_const

/-- The smooth union is smooth off the middle height. -/
theorem contDiffAt_filletFun (σ : ℝ) {q : P} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (filletFun (m:=m) σ) q := by
  have w : ContDiffAt ℝ ∞ (wallFun (m:=m)) q := contDiff_wallFun.contDiffAt
  have c := contDiffAt_capFun (m:=m) hq
  have inner : ContDiffAt ℝ ∞ (fun p : P => σ⁻¹ * (wallFun p - capFun p)) q :=
    contDiffAt_const.mul (w.sub c)
  exact w.sub (contDiffAt_const.mul (contDiff_ramp.contDiffAt.comp q inner))

set_option synthInstance.maxHeartbeats 400000 in
/-- Transversality of the smooth union to the whole outward cone: its
derivative is positive on every direction which is outward for both the
wall function and the cap function. -/
theorem filletFun_outward {σ : ℝ} (hσ : σ ≠ 0) {q : P} (hq : q.1 ≠ 0) {v : P}
    (hW : 0 < fderiv ℝ wallFun q v) (hC : 0 < fderiv ℝ capFun q v) :
    0 < fderiv ℝ (filletFun σ) q v := by
  have dW := (contDiff_wallFun (m:=m)).contDiffAt.differentiableAt (x:=q) (by simp)
  have dC := (contDiffAt_capFun (m:=m) hq).differentiableAt (by simp)
  have d := hasFDerivAt_smoothUnion hσ dW.hasFDerivAt dC.hasFDerivAt
  rw [filletFun,d.fderiv]
  exact smoothUnion_outward wallFun capFun q hW hC

private theorem vertical_fderiv {φ : P → ℝ} {t : ℝ} {x : E}
    (dφ : DifferentiableAt ℝ φ (t,x)) (w : E) :
    fderiv ℝ φ (t,x) (0,w) = fderiv ℝ (fun y => φ (t,y)) x w := by
  have h := (dφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)).fderiv
  change _ = fderiv ℝ (φ ∘ fun y => (t,y)) x w
  rw [h]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- The radial derivative of the wall function. -/
theorem wallFun_radial (t : ℝ) (x : E) : fderiv ℝ wallFun (t,x) (0,x) = 2 * ‖x‖ ^ 2 := by
  have d := (contDiff_wallFun (m:=m)).contDiffAt.differentiableAt (x:=(t,x)) (by simp)
  have base : HasFDerivAt (fun y : E => ‖y‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2) (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const _
  rw [vertical_fderiv d]
  change fderiv ℝ (fun y : E => ‖y‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2) x x = _
  rw [base.fderiv]
  simp only [smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  ring

set_option synthInstance.maxHeartbeats 400000 in
/-- The radial derivative of the cap function. -/
theorem capFun_radial {t : ℝ} (ht : t ≠ 0) (x : E) :
    fderiv ℝ capFun (t,x) (0,x) = 2 * ‖x‖ ^ 2 := by
  have d := (contDiffAt_capFun (m:=m) (q:=(t,x)) ht).differentiableAt (by simp)
  have base : HasFDerivAt (fun y : E => (|t| - 3) ^ 2 + ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add ((|t| - 3) ^ 2)).sub_const 1
  rw [vertical_fderiv d]
  change fderiv ℝ (fun y : E => (|t| - 3) ^ 2 + ‖y‖ ^ 2 - 1) x x = _
  rw [base.fderiv]
  simp only [smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  ring

/-- The radial direction is outward for the smooth union off the axis. -/
theorem filletFun_radial {σ : ℝ} (hσ : σ ≠ 0) {t : ℝ} (ht : t ≠ 0) {x : E} (hx : x ≠ 0) :
    0 < fderiv ℝ (fun y => filletFun σ (t,y)) x x := by
  have pos : 0 < 2 * ‖x‖ ^ 2 := by
    have := norm_pos_iff.mpr hx
    positivity
  have d := (contDiffAt_filletFun (m:=m) σ (q:=(t,x)) ht).differentiableAt (by simp)
  rw [←vertical_fderiv d]
  exact filletFun_outward hσ (q:=(t,x)) ht (by rw [wallFun_radial]; exact pos)
    (by rw [capFun_radial ht]; exact pos)

variable [NeZero m]

/-- The fillet body is a disk. It is the image of the closed unit ball
under the capped handle chart followed by a correction supported in the two
seam bands and away from the axis. The proof is the radial recognition, and
the smooth union supplies the radial sign. -/
theorem filletBody_disk {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) :
    ∃ (D : V ≃ₘ[ℝ] P) (H : P ≃ₘ[ℝ] P),
      (D.trans H) '' closedBall 0 1 = filletBody m σ ∧
      (∀ t x, σ ≤ abs (|t| - 3) → H (t,x) = (t,x)) ∧
      (∃ η : ℝ, 0 < η ∧ ∀ t x, ‖x‖ ≤ η → H (t,x) = (t,x)) ∧
      ∀ t x, σ ≤ abs (|t| - 3) → ((t,x) ∈ D '' closedBall 0 1 ↔ (t,x) ∈ handleBody m) := by
  have compact := isCompact_filletBody (m:=m) hσ small
  have height {t : ℝ} (band : abs (|t| - 3) < 2 * σ) : t ≠ 0 := by
    intro h
    rw [h,abs_zero] at band
    have := (abs_lt.mp band).1
    linarith
  have axis {t : ℝ} (band : abs (|t| - 3) < 2 * σ) : filletFun σ (t,(0:E)) < 0 := by
    obtain ⟨mlo,-⟩ := wall_radius_bounds (t:=t) band.le (by linarith)
    have wall : wallFun (t,(0:E)) = ‖(0:E)‖ ^ 2 - (2 - (t / 3) ^ 2) ^ 2 := rfl
    rw [norm_zero] at wall
    exact lt_of_le_of_lt (smoothUnion_le hσ wallFun capFun (t,(0:E))) (by rw [wall]; linarith)
  obtain ⟨center,boundary⟩ := boundary_local_of_transverse_seam_rounding (filletBody m σ)
    compact (δ:=σ) (filletFun σ)
    (fun t x band => contDiffAt_filletFun σ (q:=(t,x)) (height band))
    (fun t x band => fillet_band hσ small t x band)
    (fun t band => axis band)
    (fun t x band zero => filletFun_radial hσ.ne' (height band) (by
      rintro rfl
      exact (axis band).ne zero))
  exact disk_of_boundary_local_rounding (filletBody m σ) compact hσ (by linarith)
    (fun t x far => fillet_outside hσ small t x far) center boundary

/-- The fillet body as the image of a smooth disk in every global chart. -/
theorem filletBody_diskEmbedding {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) :
    ∃ Z : V ≃ₘ[ℝ] P, Z '' closedBall 0 1 = filletBody m σ := by
  obtain ⟨D,H,body,-⟩ := filletBody_disk (m:=m) hσ small
  exact ⟨D.trans H,body⟩

omit [NeZero m] in
/-- Both distal cap patches, which contain the two labeled holes of every
standard attachment, lie in the interior of the fillet body. -/
theorem distalCapPatch_subset_fillet {σ : ℝ} (hσ : 0 < σ) (small : σ ≤ 1 / 8) (i : Bool) :
    distalCapPatch (m:=m) (portSign i) ⊆ interior (filletBody m σ) :=
  distalCapPatch_inside (filletBody m σ)
    (fun t x far => fillet_outside hσ small t x (by linarith)) i

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.fillet_agree,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.isCompact_filletBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.filletFun_outward,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.filletFun_radial,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.filletBody_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.filletBody_diskEmbedding,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.distalCapPatch_subset_fillet] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ReferenceFillet.filletBody_disk
