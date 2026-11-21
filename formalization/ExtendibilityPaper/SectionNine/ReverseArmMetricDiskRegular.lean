import ExtendibilityPaper.SectionNine.ReverseArmMetricDiskInterface
import ExtendibilityPaper.SectionNine.ReverseArmClipNormal
import ExtendibilityPaper.SectionNine.ReverseArmWallAscentCriterion
import ExtendibilityPaper.Geometry.SmoothDistanceRegularLevel
import ExtendibilityPaper.Geometry.RegularLevelNormalSides
import ExtendibilityPaper.Geometry.NearestPointLevel

/-! # Every clipped cap tube has a regular boundary

For a disk of tame radius `R ≥ 12a` whose near patch has reach `R`, the
clipping family of `ReverseArmMetricDiskInterface` is `C∞` in the point and
the slab parameter, and for every `τ ≥ 0` its zero level is regular with
gradient at least `1/8`.

At a point of the zero level the cap functional and the lowered slab
functional are nonpositive and the larger one is at least `-a/16`. Let `h` be
the signed normal height of the point. If `|h| < 3a/4` the slab functional is
at most `-a/4`, so it is inactive, and the cap functional has gradient at
least `1/2`. If `|h| ≥ 3a/4` the unit normal at the foot, taken with the sign
of `h`, increases the slab functional at rate one, and by the tangent ball of
radius `6a` it increases the distance to the near patch at rate at least
`4/25`; mollification changes that rate by at most `1/192`. The same
direction is stated in the form required by the local reach theorem for a
smooth-maximum rounding. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricDisk
open ExtendibilityPaper.Geometry RoundBall ReverseCompletedArm ReverseCompletedArmTameness
  ReverseArmPhysicalDefiners

section Profile
variable {a : ℝ}

/-- The smooth absolute value of width `η` is at most `η` on `[-η,η]`. -/
theorem smoothAbs_le_of_abs_le {η y : ℝ} (hη : 0 < η) (hy : |y| ≤ η) : smoothAbs η y ≤ η := by
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  set l := (η + y)/(2*η) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by positivity)
  have hl1 : 0 ≤ 1 - l := by
    rw [hl, sub_nonneg, div_le_one (by positivity)]
    linarith
  have h := (smoothAbs_convexOn hη).2 (mem_univ η) (mem_univ (-η)) hl0 hl1 (by ring)
  have e : l • η + (1 - l) • (-η) = y := by
    simp only [smul_eq_mul]
    rw [hl]
    field_simp
    ring
  rw [e, smoothAbs_even hη, smoothAbs_eq_of_nonneg hη le_rfl] at h
  simp only [smul_eq_mul] at h
  have e2 : l * η + (1 - l) * η = η := by ring
  linarith

theorem slabBase_one (t : ℝ) : slabBase a a 1 t = smoothMaximum a (-a - t) (-a + t) := by
  unfold slabBase
  congr 1 <;> ring

theorem slabBase_eq_abs (ha : 0 < a) {t : ℝ} (ht : a/2 ≤ |t|) : slabBase a a 1 t = |t| - a := by
  rw [slabBase_one, smoothMaximum_eq_max ha (by
    rw [show -a - t - (-a + t) = -(2*t) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith)]
  rcases abs_cases t with ⟨h,h0⟩ | ⟨h,h0⟩ <;> rw [h]
  · rw [max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith)]
    ring

theorem slabBase_le_of_small (ha : 0 < a) {t : ℝ} (ht : |t| ≤ a/2) :
    slabBase a a 1 t ≤ -(a/2) := by
  rw [slabBase_one]
  unfold smoothMaximum
  have h := smoothAbs_le_of_abs_le ha (y := -a - t - (-a + t)) (by
    rw [show -a - t - (-a + t) = -(2*t) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith)
  linarith

/-- In the band `a/2 ≤ |t| ≤ 2a` the slab profile is `|t| - a`. -/
theorem slabProfile_eq_abs (ha : 0 < a) {t : ℝ} (h1 : a/2 ≤ |t|) (h2 : |t| ≤ 2*a) :
    slabProfile a a 1 t = |t| - a := by
  rw [slabProfile_eq ha (by rw [slabBase_eq_abs ha h1]; linarith), slabBase_eq_abs ha h1]

theorem slabProfile_le_of_small (ha : 0 < a) {t : ℝ} (ht : |t| ≤ a/2) :
    slabProfile a a 1 t ≤ -(a/2) := by
  have h := slabBase_le_of_small ha ht
  rw [slabProfile_eq ha (by linarith)]
  exact h

/-- Below `3a/4` the slab profile is at most `-a/4`. -/
theorem slabProfile_le_quarter (ha : 0 < a) {t : ℝ} (ht : |t| ≤ 3*a/4) :
    slabProfile a a 1 t ≤ -(a/4) := by
  rcases le_total |t| (a/2) with h | h
  · linarith [slabProfile_le_of_small ha h]
  · rw [slabProfile_eq_abs ha h (by linarith)]
    linarith

theorem slabProfile_deriv_of_pos (ha : 0 < a) {t : ℝ} (h1 : a/2 < t) (h2 : t < 2*a) :
    deriv (slabProfile a a 1) t = 1 := by
  have he : slabProfile a a 1 =ᶠ[𝓝 t] fun s => s - a := by
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    have hs0 : 0 < s := by linarith [hs.1]
    rw [slabProfile_eq_abs ha (by rw [abs_of_pos hs0]; exact hs.1.le)
      (by rw [abs_of_pos hs0]; exact hs.2.le), abs_of_pos hs0]
  rw [he.deriv_eq]
  exact ((hasDerivAt_id t).sub_const a).deriv

theorem slabProfile_deriv_of_neg (ha : 0 < a) {t : ℝ} (h1 : t < -(a/2)) (h2 : -(2*a) < t) :
    deriv (slabProfile a a 1) t = -1 := by
  have he : slabProfile a a 1 =ᶠ[𝓝 t] fun s => -s - a := by
    filter_upwards [Ioo_mem_nhds h2 h1] with s hs
    have hs0 : s < 0 := by linarith [hs.2]
    rw [slabProfile_eq_abs ha (by rw [abs_of_neg hs0]; linarith [hs.2])
      (by rw [abs_of_neg hs0]; linarith [hs.1]), abs_of_neg hs0]
  rw [he.deriv_eq]
  exact ((hasDerivAt_id t).neg.sub_const a).deriv

end Profile

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (n : Ambient d) (hn : ‖n‖ = 1)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ}
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hreach : HasReach (nearPatch F n) R)
variable {a : ℝ} (ha : 0 < a)

local notation "ht" => F.signedNormalHeight normal hTube

section Smooth

theorem contDiff_capFunctional : ContDiff ℝ ∞ (capFunctional F n a ha) :=
  (contDiff_smoothDistance _ _ _).sub contDiff_const

include hTube hc ha in
theorem contDiff_slabFunctional (hR : 12*a ≤ R) : ContDiff ℝ ∞ (slabFunctional F a) :=
  contDiff_slabDefiner F normal hTube hc (slabProfile_isSlabProfile (b₀ := a) ha one_pos)
    (by linarith) (by linarith)

include hTube hc in
/-- The clipping family is smooth in the slab parameter and the point. -/
theorem contDiff_clipFamily (hR : 12*a ≤ R) :
    ContDiff ℝ ∞ (fun p : ℝ × Ambient d => clipFunctional F n a ha p.1 p.2) := by
  have h := (smoothMaximum_contDiff (clipWidth a)).comp
    (((contDiff_capFunctional F n ha).comp contDiff_snd).prodMk
      (((contDiff_slabFunctional F normal hTube hc ha hR).comp contDiff_snd).sub contDiff_fst))
  exact h

theorem fderiv_capFunctional (x : Ambient d) :
    fderiv ℝ (capFunctional F n a ha) x =
      fderiv ℝ (smoothDistance (nearPatch F n) (capKernel a) (capKernel_pos ha)) x :=
  fderiv_sub_const (capRadius a)

end Smooth

section Direction

set_option synthInstance.maxHeartbeats 400000 in
include hn hTube hc hreach in
/-- **The ascent direction on every clipped level.** At a zero of the
clipping family with `τ ≥ 0` some direction of norm at most one increases
each active branch at rate at least `1/8`. -/
theorem clip_direction (hR : 12*a ≤ R) {τ : ℝ} (hτ : 0 ≤ τ) {x : Ambient d}
    (hx : clipFunctional F n a ha τ x = 0) :
    ∃ u : Ambient d, ‖u‖ ≤ 1 ∧
      ((slabFunctional F a x - τ) - capFunctional F n a ha x < clipWidth a →
        1/8 ≤ fderiv ℝ (capFunctional F n a ha) x u) ∧
      (capFunctional F n a ha x - (slabFunctional F a x - τ) < clipWidth a →
        1/8 ≤ fderiv ℝ (fun y => slabFunctional F a y - τ) x u) := by
  have hη := clipWidth_pos ha
  have hσ := capKernel_pos ha
  have hS := isCompact_nearPatch F n
  have hne := nearPatch_nonempty F n hn
  have P := slabProfile_isSlabProfile (η := a) (b₀ := a) (ℓ := 1) ha one_pos
  have hx' : smoothMaximum (clipWidth a) (capFunctional F n a ha x) (slabFunctional F a x - τ) = 0 :=
    hx
  have hmax := max_le_smoothMaximum hη (capFunctional F n a ha x) (slabFunctional F a x - τ)
  have hupper := smoothMaximum_le_max_add hη (capFunctional F n a ha x) (slabFunctional F a x - τ)
  rw [hx'] at hmax hupper
  have hU0 : capFunctional F n a ha x ≤ 0 := (le_max_left _ _).trans hmax
  have hV0 : slabFunctional F a x - τ ≤ 0 := (le_max_right _ _).trans hmax
  have hUeq : capFunctional F n a ha x =
      smoothDistance (nearPatch F n) (capKernel a) hσ x - 3*a/2 := rfl
  have hηeq : clipWidth a = a/8 := rfl
  have hσeq : capKernel a = a/1024 := rfl
  obtain ⟨herr1,herr2⟩ := abs_le.mp (smoothDistance_error_le (nearPatch F n) (capKernel a) hσ x)
  have hD : infDist x (nearPatch F n) ≤ 25*a/16 := by linarith
  have hxS : x ∈ thickening R (nearPatch F n) :=
    (mem_thickening_iff_infDist_lt hne).mpr (by linarith)
  have hbd : infDist x (range F.boundaryMap) ≤ infDist x (nearPatch F n) :=
    infDist_le_infDist_of_subset (nearPatch_subset F n) hne
  have hz : x ∈ thickening R (range F.boundaryMap) :=
    (mem_thickening_iff_infDist_lt (boundary_nonempty F)).mpr (by linarith)
  have hht : |ht x| = infDist x (range F.boundaryMap) := F.abs_signedNormalHeight normal hTube hz
  have hsval : slabFunctional F a x = slabProfile a a 1 (ht x) :=
    slabDefiner_eq_height F normal hTube P hz
  have hw : (0:ℝ) < 3*a/2 := by positivity
  have hwR : 3*a/2 ≤ R/8 := by linarith
  have hσw : capKernel a ≤ 3*a/2/64 := by rw [hσeq]; linarith
  by_cases hsmall : |ht x| < 3*a/4
  · -- the slab is inactive
    have hs : slabFunctional F a x ≤ -(a/4) := by
      rw [hsval]
      exact slabProfile_le_quarter ha hsmall.le
    have hUlow : -(a/16) ≤ capFunctional F n a ha x := by
      rcases le_max_iff.mp (by linarith : -(clipWidth a/2) ≤
        max (capFunctional F n a ha x) (slabFunctional F a x - τ)) with h | h
      · linarith
      · linarith
    have hband : x ∈ distanceLevelBand (nearPatch F n) (3*a/2) := ⟨by linarith,by linarith⟩
    have hgrad := half_le_norm_fderiv_smoothDistance_on_band hS R hreach hw hwR (capKernel a) hσ
      hσw hband
    have hpos : 0 < ‖fderiv ℝ (smoothDistance (nearPatch F n) (capKernel a) hσ) x‖ := by linarith
    refine ⟨SmoothLevel.normal (smoothDistance (nearPatch F n) (capKernel a) hσ) x,
      (SmoothLevel.norm_normal _ hpos).le,fun _ => ?_,fun h => ?_⟩
    · rw [fderiv_capFunctional, SmoothLevel.fderiv_normal hpos]
      linarith
    · exfalso
      linarith
  · -- the foot normal, with the sign of the height, is a common ascent direction
    have hbig : 3*a/4 ≤ |ht x| := not_lt.mp hsmall
    set pc := F.toImmersedRegion.normalTubeCoordinates normal hTube ⟨x,hz⟩ with hpc
    have hpx : WorkingCollar.normalTube F.toImmersedRegion normal (pc.val.1,pc.val.2) = x :=
      F.toImmersedRegion.normalTubeCoordinates_right normal hTube ⟨x,hz⟩
    have hh : ht x = pc.val.2 := F.signedNormalHeight_eq_coordinate normal hTube hz
    set q := (NearestPoint.map hS R ⟨x,hxS⟩).val with hq
    have hqS : q ∈ nearPatch F n := (NearestPoint.map hS R ⟨x,hxS⟩).property
    have hxq : dist x q = infDist x (nearPatch F n) := NearestPoint.map_dist hS R ⟨x,hxS⟩
    set u : Ambient d := if 0 ≤ pc.val.2 then normal.map pc.val.1 else -normal.map pc.val.1 with hu
    have hunorm : ‖u‖ = 1 := by
      rw [hu]
      split_ifs
      · exact normal.norm_one _
      · rw [norm_neg]
        exact normal.norm_one _
    have hcomp : a/4 ≤ ⟪x - q,u⟫_ℝ := by
      have key := ReverseArmClip.cap_clip_normal_component F normal hTube pc.val.1
        (nearPatch_subset F n hqS) ha (by linarith : 8*a ≤ R) (n := pc.val.2)
        (by rw [← hh]; exact hbig) (by rw [← hh, hht]; linarith)
        (by rw [hpx, hxq]; linarith)
      rw [hpx] at key
      exact key
    have hd : 0 < infDist x (nearPatch F n) := by linarith
    have hband : x ∈ distanceLevelBand (nearPatch F n) (3*a/2) := ⟨by linarith,by linarith⟩
    refine ⟨u,hunorm.le,fun _ => ?_,fun _ => ?_⟩
    · have hder := NearestPoint.hasFDerivAt_infDist hS R hreach hxS hd
      have herrD := fderiv_smoothDistance_error_le_on_band hS R hreach hw hwR (capKernel a) hσ
        hσw hband
      have hop := (fderiv ℝ (smoothDistance (nearPatch F n) (capKernel a) hσ) x -
        fderiv ℝ (fun y : Ambient d => infDist y (nearPatch F n)) x).le_opNorm u
      rw [hunorm, mul_one, Real.norm_eq_abs, sub_apply] at hop
      have herrval : 8*capKernel a/(3*a/2) = 1/192 := by
        rw [hσeq]
        field_simp
        ring
      rw [herrval] at herrD
      have hlow := (abs_le.mp (hop.trans herrD)).1
      have hmain : 4/25 ≤ fderiv ℝ (fun y : Ambient d => infDist y (nearPatch F n)) x u := by
        rw [hder.fderiv]
        change 4/25 ≤ (infDist x (nearPatch F n))⁻¹ * ⟪x - q,u⟫_ℝ
        have h1 : (infDist x (nearPatch F n))⁻¹ * (a/4) ≤
            (infDist x (nearPatch F n))⁻¹ * ⟪x - q,u⟫_ℝ :=
          mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hd.le)
        have h2 : 4/25 ≤ (infDist x (nearPatch F n))⁻¹ * (a/4) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hd]
          linarith
        linarith
      rw [fderiv_capFunctional]
      linarith
    · have hfd : fderiv ℝ (fun y => slabFunctional F a y - τ) x = fderiv ℝ (slabFunctional F a) x :=
        fderiv_sub_const τ
      rw [hfd]
      have happ := fderiv_slabDefiner_apply F normal hTube hc P hz u
      change fderiv ℝ (slabFunctional F a) x u = _ at happ
      rw [happ, ← hpc, hh]
      have hnn : ⟪normal.map pc.val.1,normal.map pc.val.1⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, normal.norm_one]
        norm_num
      have hupper : |pc.val.2| < 2*a := by
        rw [← hh, hht]
        linarith
      have hlower : a/2 < |pc.val.2| := by
        rw [← hh]
        linarith
      by_cases hsign : 0 ≤ pc.val.2
      · rw [hu]
        simp only [hsign, ↓reduceIte]
        rw [hnn]
        rw [abs_of_nonneg hsign] at hupper hlower
        rw [slabProfile_deriv_of_pos ha hlower hupper]
        norm_num
      · rw [hu]
        simp only [hsign, ↓reduceIte]
        rw [inner_neg_right, hnn]
        have hneg : pc.val.2 < 0 := not_le.mp hsign
        rw [abs_of_neg hneg] at hupper hlower
        rw [slabProfile_deriv_of_neg ha (by linarith) (by linarith)]
        norm_num

include hn hTube hc hreach in
/-- The gradient of every clipped member is at least `1/8` on its zero
level. -/
theorem clip_gradient (hR : 12*a ≤ R) {τ : ℝ} (hτ : 0 ≤ τ) {x : Ambient d}
    (hx : clipFunctional F n a ha τ x = 0) :
    1/8 ≤ ‖fderiv ℝ (clipFunctional F n a ha τ) x‖ := by
  obtain ⟨u,hu,h1,h2⟩ := clip_direction F n hn normal hTube hc hreach ha hR hτ hx
  exact ReverseArmWallAscent.roundedMax_gradient_lower_active (clipWidth_pos ha)
    ((contDiff_capFunctional F n ha).differentiable (by simp))
    (((contDiff_slabFunctional F normal hTube hc ha hR).differentiable (by simp)).sub_const τ)
    hu h1 h2

include hn hTube hc hreach in
/-- The ascent direction on the level of the default hole, in the form of
the hypothesis of the local reach theorem for a rounding. -/
theorem default_direction (hR : 12*a ≤ R) {x : Ambient d}
    (hx : defaultFunctional F n a ha x = 0) :
    ∃ u : Ambient d, ‖u‖ ≤ 1 ∧
      (slabFunctional F a x - capFunctional F n a ha x < clipWidth a →
        1/8 ≤ fderiv ℝ (capFunctional F n a ha) x u) ∧
      (capFunctional F n a ha x - slabFunctional F a x < clipWidth a →
        1/8 ≤ fderiv ℝ (slabFunctional F a) x u) := by
  have hx0 : clipFunctional F n a ha 0 x = 0 := by rw [clipFunctional_zero]; exact hx
  obtain ⟨u,hu,h1,h2⟩ := clip_direction F n hn normal hTube hc hreach ha hR le_rfl hx0
  refine ⟨u,hu,fun h => h1 (by rw [sub_zero]; exact h),fun h => ?_⟩
  have h3 := h2 (by rw [sub_zero]; exact h)
  have e : (fun y => slabFunctional F a y - 0) = slabFunctional F a := by
    funext y
    rw [sub_zero]
  rw [e] at h3
  exact h3

end Direction

end ExtendibilityPaper.SectionNine.ReverseArmMetricDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.slabProfile_eq_abs,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.slabProfile_le_quarter,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.contDiff_clipFamily,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.clip_direction,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.clip_gradient,
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.default_direction] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricDisk.clip_gradient
