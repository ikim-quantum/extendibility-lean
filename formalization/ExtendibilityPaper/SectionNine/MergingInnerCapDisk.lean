import ExtendibilityPaper.SectionNine.MergingInnerCapBlend
import ExtendibilityPaper.SectionNine.MergingCapDisks
import ExtendibilityPaper.SectionNine.MergingInnerCapProfile
import ExtendibilityPaper.Geometry.SmoothDistanceGlobalDerivative
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity

/-!
# The inner cap disk with exact parallel faces

For a cap `S = f(S_i)` of the tame physical sphere and a half-thickness `w`
(the trench parameter is `b = 2w`), the inner hole `I_i` of the bridge annulus
is the closed `w`-sublevel of

  `innerCapFunction = smoothDistance S ρ + χ * (infDist · S - smoothDistance S ρ)`.

The cutoff `χ` is a product of two explicit smooth profiles. It is supported
where the smoothed distance to the *rest of the sphere* is at least `7w/4`
and the smoothed distance to the cap lies in `[w/2, 3w/2]`; it equals one
where these are at least `2w` and in `[3w/4, 5w/4]`. On its support the
nearest point of the sphere is a foot inside the cap, so the exact distance
is the absolute signed normal height and is smooth there.

Consequences proved here, for a sphere tame at `s`, rim reach `s`,
`0 < w ≤ s/8` and `0 < ρ ≤ w/16384`:

* `exists_innerCapDisk`: the body is the image of a literal smooth embedded
  closed disk (an ambient diffeomorphic image of the mollified cap body);
* `normalTube_mem_innerCapBody_iff`: over every cap point whose distance to
  the rest of the sphere is at least `7w/2`, the body is *exactly* the normal
  slab `|height| ≤ w`. Both faces are parallel to the physical sphere; no
  mollification error is present there;
* the body lies between the closed `w-ρ` and `w+ρ` neighbourhoods of the cap.

The rounding of the vertical side takes place only in the collar of the rim.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) (u : Bool)

/-- The part of the physical sphere outside the cap. -/
def coCapImage : Set (Ambient d) := F.boundaryMap '' (cap i u)ᶜ

theorem isCompact_capImage : IsCompact (capImage F i u) := by
  rw [← cap_stereographic F i u]
  exact (isCompact_closedBall _ _).image (F.contDiff_stereographicBoundaryParam _ _).continuous

theorem capImage_nonempty : (capImage F i u).Nonempty := by
  rw [← cap_stereographic F i u]
  exact ⟨_, 0, mem_closedBall_self capRadius_pos.le, rfl⟩

theorem capImage_subset_range : capImage F i u ⊆ range F.boundaryMap := image_subset_range _ _

/-! ### The exact distance to the cap in normal coordinates -/

section Height
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- A tube point closer to the cap than to the rest of the sphere has its foot in the cap;
its distance to the cap is its absolute signed height. -/
theorem infDist_capImage_eq_abs_height {z : Ambient d}
    (hz : z ∈ thickening s (range F.boundaryMap))
    (hlt : infDist z (capImage F i u) < infDist z (coCapImage F i u)) :
    infDist z (capImage F i u) = |F.signedNormalHeight ν tube z| := by
  let p := F.toImmersedRegion.normalTubeCoordinates ν tube ⟨z, hz⟩
  have hpz : WorkingCollar.normalTube F.toImmersedRegion ν p.val = z :=
    F.toImmersedRegion.normalTubeCoordinates_right ν tube ⟨z, hz⟩
  have hdist : dist z (F.boundaryMap p.val.1) = |p.val.2| := by
    have h := F.toImmersedRegion.normalTube_dist ν p.val.1 p.val.2
    rwa [hpz] at h
  have hM : infDist z (range F.boundaryMap) = |p.val.2| := by
    have h := F.toImmersedRegion.normalTube_infDist ν tube p.val.1 p.val.2
      (abs_lt.mpr p.property.2)
    rwa [hpz] at h
  have hh : |F.signedNormalHeight ν tube z| = infDist z (range F.boundaryMap) :=
    F.abs_signedNormalHeight ν tube hz
  have hle : infDist z (range F.boundaryMap) ≤ infDist z (capImage F i u) :=
    infDist_le_infDist_of_subset (capImage_subset_range F i u) (capImage_nonempty F i u)
  by_cases hq : p.val.1 ∈ cap i u
  · have hup : infDist z (capImage F i u) ≤ dist z (F.boundaryMap p.val.1) :=
      infDist_le_dist_of_mem ⟨_, hq, rfl⟩
    linarith
  · have hup : infDist z (coCapImage F i u) ≤ dist z (F.boundaryMap p.val.1) :=
      infDist_le_dist_of_mem ⟨_, hq, rfl⟩
    linarith

include tube in
/-- On a normal segment over a cap point the distance to the cap is the absolute height. -/
theorem infDist_normalTube_capImage {q : Boundary d} (hq : q ∈ cap i u) {t : ℝ} (ht : |t| < s) :
    infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (capImage F i u) = |t| := by
  have hM := F.toImmersedRegion.normalTube_infDist ν tube q t ht
  have hdist := F.toImmersedRegion.normalTube_dist ν q t
  have hle : infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (range F.boundaryMap) ≤
      infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (capImage F i u) :=
    infDist_le_infDist_of_subset (capImage_subset_range F i u) (capImage_nonempty F i u)
  have hup : infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (capImage F i u) ≤
      dist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (F.boundaryMap q) :=
    infDist_le_dist_of_mem ⟨q, hq, rfl⟩
  have hM' : infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (range F.boundaryMap) = |t| := hM
  have hdist' : dist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (F.boundaryMap q) = |t| := hdist
  linarith

/-- The distance to the rest of the sphere decreases at most by the height. -/
theorem infDist_coCap_le_normalTube (q : Boundary d) (t : ℝ) :
    infDist (F.boundaryMap q) (coCapImage F i u) ≤
      infDist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (coCapImage F i u) + |t| := by
  have h := infDist_le_infDist_add_dist (s := coCapImage F i u) (x := F.boundaryMap q)
    (y := WorkingCollar.normalTube F.toImmersedRegion ν (q, t))
  have hdist : dist (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (F.boundaryMap q) = |t| :=
    F.toImmersedRegion.normalTube_dist ν q t
  rw [dist_comm] at h
  linarith

end Height

/-- The open region in which the exact distance to the cap is a smooth signed height. -/
def exactRegion (s : ℝ) : Set (Ambient d) :=
  {z | infDist z (capImage F i u) < infDist z (coCapImage F i u) ∧
    0 < infDist z (capImage F i u) ∧ infDist z (capImage F i u) < s}

theorem isOpen_exactRegion (s : ℝ) : IsOpen (exactRegion F i u s) :=
  (isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)).inter
    ((isOpen_lt continuous_const (continuous_infDist_pt _)).inter
      (isOpen_lt (continuous_infDist_pt _) continuous_const))

theorem exactRegion_subset_tube (s : ℝ) :
    exactRegion F i u s ⊆ thickening s (range F.boundaryMap) := by
  intro z hz
  rw [mem_thickening_iff_infDist_lt ((capImage_nonempty F i u).mono (capImage_subset_range F i u))]
  exact lt_of_le_of_lt
    (infDist_le_infDist_of_subset (capImage_subset_range F i u) (capImage_nonempty F i u)) hz.2.2

/-- The exact distance to the cap is smooth on the exact region. Curvature of the
sphere enters only through smoothness of the signed height on its tube. -/
theorem contDiffOn_infDist_capImage (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
    (curv : F.toImmersedRegion.CurvatureBound ν s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s)) :
    ContDiffOn ℝ ∞ (fun z : Ambient d => infDist z (capImage F i u)) (exactRegion F i u s) := by
  intro z hz
  have hzT := exactRegion_subset_tube F i u s hz
  have hh := F.contDiffAt_signedNormalHeight ν tube curv hzT
  have habs := infDist_capImage_eq_abs_height F i u ν tube hzT hz.1
  have hne : F.signedNormalHeight ν tube z ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    linarith [hz.2.1]
  have hOn : exactRegion F i u s ∈ 𝓝 z := (isOpen_exactRegion F i u s).mem_nhds hz
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply hh.neg.congr_of_eventuallyEq
    filter_upwards [hOn, hh.continuousAt.eventually (gt_mem_nhds hneg)] with y hy hyneg
    have hy' := infDist_capImage_eq_abs_height F i u ν tube
      (exactRegion_subset_tube F i u s hy) hy.1
    change infDist y (capImage F i u) = -F.signedNormalHeight ν tube y
    rw [hy', abs_of_neg hyneg]
  · apply hh.congr_of_eventuallyEq
    filter_upwards [hOn, hh.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hypos
    have hy' := infDist_capImage_eq_abs_height F i u ν tube
      (exactRegion_subset_tube F i u s hy) hy.1
    change infDist y (capImage F i u) = F.signedNormalHeight ν tube y
    rw [hy', abs_of_pos hypos]

/-! ### The cutoff -/

private theorem two_le_scaled {w x : ℝ} (hw : 0 < w) (h : w/8 ≤ x) : 2 ≤ x * (16/w) := by
  have he : x * (16/w) = x * 16 / w := by ring
  rw [he, le_div_iff₀ hw]
  linarith

private theorem scaled_le_neg_two {w x : ℝ} (hw : 0 < w) (h : x ≤ -(w/8)) : x * (16/w) ≤ -2 := by
  have he : x * (16/w) = x * 16 / w := by ring
  rw [he, div_le_iff₀ hw]
  linarith

private theorem window_eq_one {w v : ℝ} (hw : 0 < w) (hlo : 3*w/4 ≤ v) (hhi : v ≤ 5*w/4) :
    windowProfile (5*w/8) (11*w/8) (16/w) v = 1 := by
  rw [windowProfile, ramp_of_ge (two_le_scaled hw (x := v - 5*w/8) (by linarith)),
    ramp_of_ge (two_le_scaled hw (x := 11*w/8 - v) (by linarith))]
  norm_num

private theorem window_of_le {w v : ℝ} (hw : 0 < w) (h : v ≤ w) :
    windowProfile (5*w/8) (11*w/8) (16/w) v = ramp ((v - 5*w/8) * (16/w)) := by
  rw [windowProfile, ramp_of_ge (two_le_scaled hw (x := 11*w/8 - v) (by linarith))]
  ring

private theorem window_of_ge {w v : ℝ} (hw : 0 < w) (h : w ≤ v) :
    windowProfile (5*w/8) (11*w/8) (16/w) v = ramp ((11*w/8 - v) * (16/w)) := by
  rw [windowProfile, ramp_of_ge (two_le_scaled hw (x := v - 5*w/8) (by linarith))]
  ring

private theorem window_nonneg {w : ℝ} (hw : 0 < w) (v : ℝ) :
    0 ≤ windowProfile (5*w/8) (11*w/8) (16/w) v := by
  rcases le_total v w with h | h
  · rw [window_of_le hw h]; exact ramp_nonneg _
  · rw [window_of_ge hw h]; exact ramp_nonneg _

private theorem window_le_one {w : ℝ} (hw : 0 < w) (v : ℝ) :
    windowProfile (5*w/8) (11*w/8) (16/w) v ≤ 1 := by
  rcases le_total v w with h | h
  · rw [window_of_le hw h]; exact ramp_le_one _
  · rw [window_of_ge hw h]; exact ramp_le_one _

private theorem window_eq_zero_of_le {w v : ℝ} (hw : 0 < w) (h : v ≤ w/2) :
    windowProfile (5*w/8) (11*w/8) (16/w) v = 0 := by
  rw [window_of_le hw (by linarith),
    ramp_of_le (scaled_le_neg_two hw (x := v - 5*w/8) (by linarith))]

private theorem window_eq_zero_of_ge {w v : ℝ} (hw : 0 < w) (h : 3*w/2 ≤ v) :
    windowProfile (5*w/8) (11*w/8) (16/w) v = 0 := by
  rw [window_of_ge hw (by linarith),
    ramp_of_le (scaled_le_neg_two hw (x := 11*w/8 - v) (by linarith))]

private theorem abs_le_one_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg h0]; exact h1

variable (w ρ : ℝ) (hw : 0 < w) (hρ : 0 < ρ)

/-- The smoothed distance to the rest of the sphere, at the fixed kernel `w/16`. -/
def coCapDistance : Ambient d → ℝ := smoothDistance (coCapImage F i u) (w/16) (by positivity)

theorem coCapDistance_error (z : Ambient d) :
    |coCapDistance F i u w hw z - infDist z (coCapImage F i u)| ≤ w/16 :=
  smoothDistance_error_le _ _ _ z

/-- The cutoff selecting the two parallel sheets over the cap, away from its rim. -/
def innerCapCutoff (z : Ambient d) : ℝ :=
  upProfile (15*w/8) (16/w) (coCapDistance F i u w hw z) *
    windowProfile (5*w/8) (11*w/8) (16/w) (smoothDistance (capImage F i u) ρ hρ z)

theorem contDiff_innerCapCutoff : ContDiff ℝ ∞ (innerCapCutoff F i u w ρ hw hρ) := by
  unfold innerCapCutoff
  exact ((contDiff_upProfile _ _).comp (contDiff_smoothDistance _ _ _)).mul
    ((contDiff_windowProfile _ _ _).comp (contDiff_smoothDistance _ _ _))

theorem innerCapCutoff_nonneg (z : Ambient d) : 0 ≤ innerCapCutoff F i u w ρ hw hρ z :=
  mul_nonneg (ramp_nonneg _) (window_nonneg hw _)

theorem innerCapCutoff_le_one (z : Ambient d) : innerCapCutoff F i u w ρ hw hρ z ≤ 1 := by
  unfold innerCapCutoff
  calc
    _ ≤ 1 * 1 := mul_le_mul (ramp_le_one _) (window_le_one hw _) (window_nonneg hw _) zero_le_one
    _ = 1 := one_mul 1

/-- The cutoff is one on the two sheets. -/
theorem innerCapCutoff_eq_one {z : Ambient d} (hN : 2*w ≤ coCapDistance F i u w hw z)
    (hlo : 3*w/4 ≤ smoothDistance (capImage F i u) ρ hρ z)
    (hhi : smoothDistance (capImage F i u) ρ hρ z ≤ 5*w/4) :
    innerCapCutoff F i u w ρ hw hρ z = 1 := by
  rw [innerCapCutoff, upProfile,
    ramp_of_ge (two_le_scaled hw (x := coCapDistance F i u w hw z - 15*w/8) (by linarith)),
    window_eq_one hw hlo hhi, one_mul]

/-- Where the cutoff does not vanish, both profiles are active. -/
theorem innerCapCutoff_ne_zero {z : Ambient d} (hz : innerCapCutoff F i u w ρ hw hρ z ≠ 0) :
    7*w/4 ≤ coCapDistance F i u w hw z ∧
    w/2 ≤ smoothDistance (capImage F i u) ρ hρ z ∧
    smoothDistance (capImage F i u) ρ hρ z ≤ 3*w/2 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    apply hz
    rw [innerCapCutoff, upProfile,
      ramp_of_le (scaled_le_neg_two hw (x := coCapDistance F i u w hw z - 15*w/8) (by linarith)),
      zero_mul]
  · by_contra hlt
    apply hz
    rw [innerCapCutoff, window_eq_zero_of_le hw (by linarith), mul_zero]
  · by_contra hlt
    apply hz
    rw [innerCapCutoff, window_eq_zero_of_ge hw (by linarith), mul_zero]

/-- The coarse distance to the rest of the sphere has a globally Lipschitz gradient. Its
constant involves the dimensional mollifier constant, which is multiplied by `ρ` later. -/
theorem c11_coCapDistance (A : Set (Ambient d)) :
    C11 (coCapDistance F i u w hw) A 1 ((mollifierSecondDerivativeConstant d : ℝ)/(w/16)) := by
  refine ⟨contDiff_smoothDistance _ _ _, zero_le_one, fun z z' => ?_, fun z _ z' _ => ?_⟩
  · have h := (lipschitz_smoothDistance (coCapImage F i u) (w/16) (by positivity)).dist_le_mul z z'
    rwa [Real.dist_eq, NNReal.coe_one] at h
  · have h := (lipschitz_fderiv_smoothDistance_global (coCapImage F i u) (w/16)
      (by positivity)).dist_le_mul z z'
    rw [dist_eq_norm] at h
    have hc : ((mollifierSecondDerivativeConstant d / NNReal.mk (w/16) (by positivity) : ℝ≥0) : ℝ) =
        (mollifierSecondDerivativeConstant d : ℝ)/(w/16) :=
      NNReal.coe_div (mollifierSecondDerivativeConstant d) (NNReal.mk (w/16) (by positivity))
    exact h.trans (le_of_eq (congrArg (fun x : ℝ => x * dist z z') hc))

theorem c11_capDistance_empty : C11 (smoothDistance (capImage F i u) ρ hρ) ∅ 1 0 :=
  ⟨contDiff_smoothDistance _ _ _, zero_le_one, fun z z' => by
    have h := (lipschitz_smoothDistance (capImage F i u) ρ hρ).dist_le_mul z z'
    rwa [Real.dist_eq, NNReal.coe_one] at h, fun z hz => absurd hz (notMem_empty z)⟩

/-- Explicit first and second order constants of the cutoff, on any set on which the
gradient of the mollified cap distance is `Γ`-Lipschitz. -/
theorem c11_innerCapCutoff {A : Set (Ambient d)} {Γ : ℝ}
    (hf : C11 (smoothDistance (capImage F i u) ρ hρ) A 1 Γ) :
    C11 (innerCapCutoff F i u w ρ hw hρ) A (32/w)
      (14*(16/w)^2 + 16/w*((mollifierSecondDerivativeConstant d : ℝ)/(w/16)) + 16/w*Γ) := by
  have hk : (0:ℝ) ≤ 16/w := by positivity
  have h1 := (c11_coCapDistance F i u w hw A).comp_profile (contDiff_upProfile (15*w/8) (16/w))
    (hasDerivAt_upProfile (15*w/8) (16/w)) (abs_upSlope_le hk _) (abs_upSlope_sub_le hk _)
    (abs_upProfile_sub_le hk _)
  have h2 := hf.comp_profile (contDiff_windowProfile (5*w/8) (11*w/8) (16/w))
    (hasDerivAt_windowProfile (5*w/8) (11*w/8) (16/w)) (abs_windowSlope_le hk _ _)
    (abs_windowSlope_sub_le hk _ _) (abs_windowProfile_sub_le hk _ _)
  have h := h1.mul h2 (fun z => abs_le_one_of_mem (ramp_nonneg _) (ramp_le_one _))
    (fun z => abs_le_one_of_mem (window_nonneg hw _) (window_le_one hw _))
  exact h.weaken (le_of_eq (by ring)) (le_of_eq (by ring))

theorem norm_fderiv_innerCapCutoff_le (z : Ambient d) :
    ‖fderiv ℝ (innerCapCutoff F i u w ρ hw hρ) z‖ ≤ 32/w :=
  (c11_innerCapCutoff F i u w ρ hw hρ (c11_capDistance_empty F i u ρ hρ)).norm_fderiv_le z

/-- The support of the cutoff lies in the region where the exact distance is smooth. -/
theorem tsupport_innerCapCutoff_subset {s : ℝ} (hws : w ≤ s/8) (hρw : ρ ≤ w/16384) :
    tsupport (innerCapCutoff F i u w ρ hw hρ) ⊆ exactRegion F i u s := by
  let C : Set (Ambient d) :=
    {z | 7*w/4 ≤ coCapDistance F i u w hw z} ∩
      ({z | w/2 ≤ smoothDistance (capImage F i u) ρ hρ z} ∩
        {z | smoothDistance (capImage F i u) ρ hρ z ≤ 3*w/2})
  have hC : IsClosed C :=
    (isClosed_le continuous_const (contDiff_smoothDistance _ _ _).continuous).inter
      ((isClosed_le continuous_const (contDiff_smoothDistance _ _ _).continuous).inter
        (isClosed_le (contDiff_smoothDistance _ _ _).continuous continuous_const))
  have hsub : Function.support (innerCapCutoff F i u w ρ hw hρ) ⊆ C := fun z hz =>
    innerCapCutoff_ne_zero F i u w ρ hw hρ hz
  intro z hz
  obtain ⟨hN, hlo, hhi⟩ := closure_minimal hsub hC hz
  change 7*w/4 ≤ coCapDistance F i u w hw z at hN
  change w/2 ≤ smoothDistance (capImage F i u) ρ hρ z at hlo
  change smoothDistance (capImage F i u) ρ hρ z ≤ 3*w/2 at hhi
  have eN := abs_le.mp (coCapDistance_error F i u w hw z)
  have eS := abs_le.mp (smoothDistance_error_le (capImage F i u) ρ hρ z)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### The body -/

/-- The defining function of the inner cap disk. -/
def innerCapFunction : Ambient d → ℝ :=
  blend (capImage F i u) ρ hρ (innerCapCutoff F i u w ρ hw hρ)

/-- The inner cap body `I_i`: the closed `w`-sublevel of the blended distance. -/
def innerCapBody : Set (Ambient d) := {z | innerCapFunction F i u w ρ hw hρ z ≤ w}

theorem innerCapBody_subset_cthickening :
    innerCapBody F i u w ρ hw hρ ⊆ cthickening (w + ρ) (capImage F i u) :=
  blend_sublevel_subset_cthickening hρ (innerCapCutoff_nonneg F i u w ρ hw hρ)
    (innerCapCutoff_le_one F i u w ρ hw hρ) (isCompact_capImage F i u) (capImage_nonempty F i u)

theorem cthickening_subset_innerCapBody (hρw : ρ ≤ w) :
    cthickening (w - ρ) (capImage F i u) ⊆ innerCapBody F i u w ρ hw hρ :=
  cthickening_subset_blend_sublevel hρ (innerCapCutoff_nonneg F i u w ρ hw hρ)
    (innerCapCutoff_le_one F i u w ρ hw hρ) (isCompact_capImage F i u) hρw

/-- The buffer: a body of half-thickness `w` stays `r` inside every set containing the
closed `w + ρ + r` neighbourhood of the cap. -/
theorem thickening_innerCapBody_subset (r : ℝ) :
    thickening r (innerCapBody F i u w ρ hw hρ) ⊆ cthickening (w + ρ + r) (capImage F i u) := by
  apply (thickening_subset_of_subset r (innerCapBody_subset_cthickening F i u w ρ hw hρ)).trans
  apply (thickening_cthickening_subset r (by linarith : 0 ≤ w + ρ) (capImage F i u)).trans
  exact thickening_subset_cthickening_of_le (by linarith) _

section Tame
variable {w ρ} {s : ℝ}

include hw in
/-- The defining function is smooth on the whole ambient space. -/
theorem contDiff_innerCapFunction (ht : F.IsTameBoundary s) (hws : w ≤ s/8)
    (hρw : ρ ≤ w/16384) : ContDiff ℝ ∞ (innerCapFunction F i u w ρ hw hρ) := by
  obtain ⟨_, ν, curv, tube⟩ := ht
  exact contDiff_blend _ ρ hρ (contDiff_innerCapCutoff F i u w ρ hw hρ)
    (isOpen_exactRegion F i u s) (tsupport_innerCapCutoff_subset F i u w ρ hw hρ hws hρw)
    (contDiffOn_infDist_capImage F i u ν curv tube)

include hw in
private theorem budget (hρw : ρ ≤ w/16384) : ρ * (32/w) ≤ 1/4 := by
  rw [← mul_div_assoc, div_le_iff₀ hw]
  linarith

include hw in
/-- The boundary of the body is the regular `w`-level of the defining function. -/
theorem frontier_innerCapBody (ht : F.IsTameBoundary s)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (hws : w ≤ s/8) (hρw : ρ ≤ w/16384) :
    frontier (innerCapBody F i u w ρ hw hρ) = {z | innerCapFunction F i u w ρ hw hρ z = w} := by
  have hreach := cap_reach F i ht u hΓ
  obtain ⟨_, ν, curv, tube⟩ := ht
  exact frontier_blend_sublevel (isCompact_capImage F i u) s hreach hw hws hρ hρw
    (contDiff_innerCapCutoff F i u w ρ hw hρ) (innerCapCutoff_nonneg F i u w ρ hw hρ)
    (innerCapCutoff_le_one F i u w ρ hw hρ) (norm_fderiv_innerCapCutoff_le F i u w ρ hw hρ)
    (budget hw hρw) (isOpen_exactRegion F i u s)
    (tsupport_innerCapCutoff_subset F i u w ρ hw hρ hws hρw)
    (contDiffOn_infDist_capImage F i u ν curv tube)

include hw in
/-- The gradient of the defining function on the boundary of the body. -/
theorem norm_fderiv_innerCapFunction_ge (ht : F.IsTameBoundary s)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (hws : w ≤ s/8) (hρw : ρ ≤ w/16384)
    {z : Ambient d} (hz : innerCapFunction F i u w ρ hw hρ z = w) :
    (3/16 : ℝ) ≤ ‖fderiv ℝ (innerCapFunction F i u w ρ hw hρ) z‖ := by
  have hreach := cap_reach F i ht u hΓ
  obtain ⟨_, ν, curv, tube⟩ := ht
  exact norm_fderiv_blend_ge (isCompact_capImage F i u) s hreach hw hws hρ hρw
    (contDiff_innerCapCutoff F i u w ρ hw hρ) (innerCapCutoff_nonneg F i u w ρ hw hρ)
    (innerCapCutoff_le_one F i u w ρ hw hρ) (norm_fderiv_innerCapCutoff_le F i u w ρ hw hρ)
    (budget hw hρw) (isOpen_exactRegion F i u s)
    (tsupport_innerCapCutoff_subset F i u w ρ hw hρ hws hρw)
    (contDiffOn_infDist_capImage F i u ν curv tube) hz

include hw in
/-- **The inner cap body is a literal smooth embedded closed disk.** It is the image of
the mollified cap body, itself a smooth disk, under an actual ambient diffeomorphism. -/
theorem exists_innerCapDisk (ht : F.IsTameBoundary s)
    (hΓ : HasReach (F.boundaryMap '' rim i u) s) (hws : w ≤ s/8) (hρw : ρ ≤ w/16384) :
    ∃ D : SmoothDiskEmbedding d, D.image = innerCapBody F i u w ρ hw hρ ∧
      interior D.image = {z | innerCapFunction F i u w ρ hw hρ z < w} ∧
      range D.boundaryMap = {z | innerCapFunction F i u w ρ hw hρ z = w} := by
  have hreach := cap_reach F i ht u hΓ
  obtain ⟨D₀, hD₀⟩ := cap_sublevel_disk F i ht u hΓ hw hws hρ (by linarith : ρ ≤ w/1024)
  have hfront := frontier_innerCapBody F i u hw hρ ht hΓ hws hρw
  have hsmooth := contDiff_innerCapFunction F i u hw hρ ht hws hρw
  have hgrad := fun z hz => norm_fderiv_innerCapFunction_ge F i u hw hρ ht hΓ hws hρw (z := z) hz
  obtain ⟨_, ν, curv, tube⟩ := ht
  obtain ⟨H, hH, _⟩ := exists_diffeomorph_blend_sublevel (isCompact_capImage F i u) s hreach
    hw hws hρ hρw (contDiff_innerCapCutoff F i u w ρ hw hρ) (innerCapCutoff_nonneg F i u w ρ hw hρ)
    (innerCapCutoff_le_one F i u w ρ hw hρ) (norm_fderiv_innerCapCutoff_le F i u w ρ hw hρ)
    (budget hw hρw) (isOpen_exactRegion F i u s)
    (tsupport_innerCapCutoff_subset F i u w ρ hw hρ hws hρw)
    (contDiffOn_infDist_capImage F i u ν curv tube) (capImage_nonempty F i u)
  have himage : (D₀.postcompose H).image = innerCapBody F i u w ρ hw hρ := by
    rw [SmoothDiskEmbedding.postcompose_image, hD₀]
    exact hH
  refine ⟨D₀.postcompose H, himage, ?_, ?_⟩
  · rw [himage]
    exact SmoothLevel.interior_closedSublevel hsmooth.continuous (fun z hz hzero => by
      have h := hgrad z hz
      rw [hzero, norm_zero] at h
      norm_num at h)
  · rw [SmoothDiskEmbedding.boundaryMap_range_eq_frontier, himage]
    exact hfront

end Tame

/-! ### The exact parallel faces -/

section Faces
variable {w ρ} {s : ℝ} (ν : F.toImmersedRegion.UnitNormal)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

include tube in
/-- On both parallel sheets over the trimmed cap the defining function is exactly the
absolute normal height. -/
theorem innerCapFunction_normalTube (hρw : ρ ≤ w/16384) {q : Boundary d} (hq : q ∈ cap i u)
    (hdeep : 7*w/2 ≤ infDist (F.boundaryMap q) (coCapImage F i u)) {t : ℝ} (ht : |t| < s)
    (hlo : 3*w/4 + ρ ≤ |t|) (hhi : |t| ≤ 5*w/4 - ρ) :
    innerCapFunction F i u w ρ hw hρ (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) = |t| := by
  have hS := infDist_normalTube_capImage F i u ν tube hq ht
  have hN := infDist_coCap_le_normalTube F i u ν q t
  have eN := abs_le.mp (coCapDistance_error F i u w hw
    (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)))
  have eS := abs_le.mp (smoothDistance_error_le (capImage F i u) ρ hρ
    (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)))
  have hone := innerCapCutoff_eq_one F i u w ρ hw hρ
    (z := WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) (by linarith) (by linarith)
    (by linarith)
  rw [innerCapFunction, blend_of_one _ ρ hρ hone, hS]

include tube in
/-- **Exact slab over the trimmed cap.** A point of a normal segment of the physical
sphere, over a cap point at distance at least `7w/2` from the rest of the sphere, lies
in the inner cap body exactly when its absolute height is at most `w`. -/
theorem normalTube_mem_innerCapBody_iff (hρw : ρ ≤ w/16384) {q : Boundary d} (hq : q ∈ cap i u)
    (hdeep : 7*w/2 ≤ infDist (F.boundaryMap q) (coCapImage F i u)) {t : ℝ} (ht : |t| < s) :
    WorkingCollar.normalTube F.toImmersedRegion ν (q, t) ∈ innerCapBody F i u w ρ hw hρ ↔ |t| ≤ w := by
  have hS := infDist_normalTube_capImage F i u ν tube hq ht
  have herr := abs_le.mp (abs_blend_sub_le (capImage F i u) ρ hρ
    (innerCapCutoff_nonneg F i u w ρ hw hρ (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)))
    (innerCapCutoff_le_one F i u w ρ hw hρ (WorkingCollar.normalTube F.toImmersedRegion ν (q, t))))
  rw [hS] at herr
  change innerCapFunction F i u w ρ hw hρ _ ≤ w ↔ _
  by_cases hmid : 3*w/4 + ρ ≤ |t| ∧ |t| ≤ 5*w/4 - ρ
  · rw [innerCapFunction_normalTube F i u hw hρ ν tube hρw hq hdeep ht hmid.1 hmid.2]
  · change blend (capImage F i u) ρ hρ (innerCapCutoff F i u w ρ hw hρ) _ ≤ w ↔ _
    rcases not_and_or.mp hmid with hsmall | hlarge
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro _ <;> linarith

include tube in
/-- Both parallel faces over the trimmed cap lie in the level of the defining function. -/
theorem innerCapFunction_face (hρw : ρ ≤ w/16384) {q : Boundary d} (hq : q ∈ cap i u)
    (hdeep : 7*w/2 ≤ infDist (F.boundaryMap q) (coCapImage F i u)) (hws : w < s) {t : ℝ}
    (ht : |t| = w) :
    innerCapFunction F i u w ρ hw hρ (WorkingCollar.normalTube F.toImmersedRegion ν (q, t)) = w := by
  rw [innerCapFunction_normalTube F i u hw hρ ν tube hρw hq hdeep (by linarith) (by linarith)
    (by linarith), ht]

end Faces

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.infDist_capImage_eq_abs_height,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiffOn_infDist_capImage,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.c11_innerCapCutoff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.tsupport_innerCapCutoff_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.innerCapBody_subset_cthickening,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cthickening_subset_innerCapBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.thickening_innerCapBody_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_innerCapFunction,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.frontier_innerCapBody,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.norm_fderiv_innerCapFunction_ge,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_innerCapDisk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.innerCapFunction_normalTube,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.normalTube_mem_innerCapBody_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.innerCapFunction_face] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
