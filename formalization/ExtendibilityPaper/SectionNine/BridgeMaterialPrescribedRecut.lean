import ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A cut with a prescribed rim at a tangential contact.

The base carries a height `h ≤ 0`, the inner sphere of the annulus over the
boundary of the bridge, and a radial parameter `ρ`: the old rim is where
`ρ = 0`, and `ρ` increases into the attaching face. Fix an inset radius
`ρ₀` and a width `w > 0`. The cut is

  `k = (1 - a) * (-c * rise x) + a * h`,  `x = (ρ - ρ₀)/w`,

where `rise x = x/(1 + x²)` and the blend `a` is `0` for `x ≤ 1` and `1` for
`2 ≤ x`. So

* for `ρ ≤ ρ₀ + w` the cut is `-c * rise x`, a function of `ρ` alone. It is
  positive for `ρ < ρ₀` and vanishes exactly at `ρ = ρ₀`, with slope `-c/w`
  in `ρ`. The height does not enter there, so it may be flat to any order
  and need not be monotone;
* for `ρ₀ + 2w ≤ ρ` the cut is the height: beyond the collar the new face is
  the old one;
* in between it is a convex combination of the two.

The only quantitative input is a margin: `h ≤ -c` on the strip
`ρ₀ ≤ ρ ≤ ρ₀ + 2w`. With it `h ≤ k` everywhere, strictly for `ρ < ρ₀ + 2w`,
and `k < 0` exactly where `ρ₀ < ρ`. On a compact strip where `h < 0` a margin
exists.

Consequently the new rim is the level set `ρ = ρ₀`, the new face is the
graph of `k` over the inset region `ρ₀ ≤ ρ`, and both are homeomorphic to
their base sets by the projection. At a rim point where `ρ` is smooth with
nonzero differential the cut has nonzero differential, and the wedge chart
of `exists_wedge_chart` applies. Nothing about a generic level of `h` is
used. -/

noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff

namespace ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

/-! ### The two profiles -/

/-- An odd profile with a simple zero and values in `[-1/2,1/2]`. -/
def rise (x : ℝ) : ℝ := x/(1+x^2)

theorem rise_zero : rise 0 = 0 := by simp [rise]

theorem rise_pos {x : ℝ} (h : 0 < x) : 0 < rise x := div_pos h (by positivity)

theorem rise_neg {x : ℝ} (h : x < 0) : rise x < 0 := div_neg_of_neg_of_pos h (by positivity)

theorem rise_le_half (x : ℝ) : rise x ≤ 1/2 := by
  rw [rise,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x-1)]

theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) (fun x => by positivity)

theorem hasDerivAt_rise_zero : HasDerivAt rise 1 0 := by
  have smoothInv : ContDiff ℝ ∞ (fun x : ℝ => (1+x^2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv (fun x => by positivity)
  have dInv := ((smoothInv.differentiable (by simp)) 0).hasDerivAt
  have prod := (hasDerivAt_id (0:ℝ)).mul dInv
  have e : rise = fun y => id y * (1+y^2)⁻¹ := by
    funext y
    simp [rise,div_eq_mul_inv]
  rw [e]
  convert prod using 1
  simp

/-- The blend: `0` up to `1` and `1` from `2` on. -/
def blend (x : ℝ) : ℝ := Real.smoothTransition (x-1)

theorem blend_of_le {x : ℝ} (h : x ≤ 1) : blend x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem blend_of_ge {x : ℝ} (h : 2 ≤ x) : blend x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem blend_nonneg (x : ℝ) : 0 ≤ blend x := Real.smoothTransition.nonneg _

theorem blend_le_one (x : ℝ) : blend x ≤ 1 := Real.smoothTransition.le_one _

theorem blend_lt_one {x : ℝ} (h : x < 2) : blend x < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The cut as a function of the normalized radius `x` and the height `y`. -/
def cutValue (c x y : ℝ) : ℝ := (1 - blend x) * (-c * rise x) + blend x * y

theorem cutValue_of_le (c : ℝ) {x : ℝ} (h : x ≤ 1) (y : ℝ) : cutValue c x y = -c * rise x := by
  rw [cutValue,blend_of_le h]
  ring

theorem cutValue_of_ge (c : ℝ) {x : ℝ} (h : 2 ≤ x) (y : ℝ) : cutValue c x y = y := by
  rw [cutValue,blend_of_ge h]
  ring

theorem cutValue_zero (c y : ℝ) : cutValue c 0 y = 0 := by
  rw [cutValue_of_le c (by norm_num),rise_zero,mul_zero]

theorem cutValue_pos {c x : ℝ} (hc : 0 < c) (hx : x < 0) (y : ℝ) : 0 < cutValue c x y := by
  rw [cutValue_of_le c (by linarith)]
  nlinarith [rise_neg hx]

theorem cutValue_neg {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 1 ≤ x → y < 0) :
    cutValue c x y < 0 := by
  have low : -c * rise x < 0 := by nlinarith [rise_pos hx]
  rcases le_total x 1 with le | ge
  · rwa [cutValue_of_le c le]
  · have neg := hy ge
    rcases (blend_le_one x).lt_or_eq with lt | eq
    · have first : (1 - blend x) * (-c * rise x) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) low
      have second : blend x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (blend_nonneg x) neg.le
      change (1 - blend x) * (-c * rise x) + blend x * y < 0
      linarith
    · change (1 - blend x) * (-c * rise x) + blend x * y < 0
      rw [eq]
      linarith

theorem cutValue_sub (c x y : ℝ) :
    cutValue c x y - y = (1 - blend x) * (-c * rise x - y) := by
  unfold cutValue
  ring

/-- With the margin `y ≤ -c` the cut lies above the height, strictly before
the blend is complete. -/
theorem cutValue_ge {c x y : ℝ} (hc : 0 < c) (margin : y ≤ -c) :
    y ≤ cutValue c x y ∧ (x < 2 → y < cutValue c x y) := by
  have gap : 0 < -c * rise x - y := by nlinarith [rise_le_half x]
  have eq := cutValue_sub c x y
  constructor
  · have : 0 ≤ (1 - blend x) * (-c * rise x - y) :=
      mul_nonneg (by linarith [blend_le_one x]) gap.le
    linarith
  · intro hx
    have : 0 < (1 - blend x) * (-c * rise x - y) :=
      mul_pos (by linarith [blend_lt_one hx]) gap
    linarith

theorem contDiff_cutValue (c : ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => cutValue c q.1 q.2) := by
  have b : ContDiff ℝ ∞ (fun q : ℝ × ℝ => blend q.1) := contDiff_blend.comp contDiff_fst
  have r : ContDiff ℝ ∞ (fun q : ℝ × ℝ => rise q.1) := contDiff_rise.comp contDiff_fst
  exact ((contDiff_const.sub b).mul (contDiff_const.mul r)).add (b.mul contDiff_snd)

/-! ### The cut on a base -/

section Base
variable {B : Type*} {ρ h : B → ℝ} {ρ₀ w c : ℝ}

/-- The cut with rim at `ρ = ρ₀`, transition width `w` and depth scale `c`. -/
def prescribedCut (ρ₀ w c : ℝ) (ρ h : B → ℝ) (n : B) : ℝ :=
  cutValue c ((ρ n - ρ₀)/w) (h n)

theorem scaled_le_one (hw : 0 < w) {r : ℝ} (h : r ≤ ρ₀ + w) : (r - ρ₀)/w ≤ 1 := by
  rw [div_le_one hw]
  linarith

theorem two_le_scaled (hw : 0 < w) {r : ℝ} (h : ρ₀ + 2*w ≤ r) : 2 ≤ (r - ρ₀)/w := by
  rw [le_div_iff₀ hw]
  linarith

theorem scaled_lt_two (hw : 0 < w) {r : ℝ} (h : r < ρ₀ + 2*w) : (r - ρ₀)/w < 2 := by
  rw [div_lt_iff₀ hw]
  linarith

theorem one_le_scaled (hw : 0 < w) {r : ℝ} (h : 1 ≤ (r - ρ₀)/w) : ρ₀ + w ≤ r := by
  rw [le_div_iff₀ hw] at h
  linarith

/-- Near the new rim and toward the old one the cut is a function of the
radial parameter alone. -/
theorem prescribedCut_of_le (hw : 0 < w) {n : B} (hn : ρ n ≤ ρ₀ + w) :
    prescribedCut ρ₀ w c ρ h n = -c * rise ((ρ n - ρ₀)/w) :=
  cutValue_of_le c (scaled_le_one hw hn) _

/-- Beyond the collar the cut is the height. -/
theorem prescribedCut_of_ge (hw : 0 < w) {n : B} (hn : ρ₀ + 2*w ≤ ρ n) :
    prescribedCut ρ₀ w c ρ h n = h n :=
  cutValue_of_ge c (two_le_scaled hw hn) _

/-- The sign of the cut is the side of the prescribed rim. -/
theorem prescribedCut_sign (hw : 0 < w) (hc : 0 < c) (n : B) (neg : ρ₀ + w ≤ ρ n → h n < 0) :
    (prescribedCut ρ₀ w c ρ h n = 0 ↔ ρ n = ρ₀) ∧
    (prescribedCut ρ₀ w c ρ h n < 0 ↔ ρ₀ < ρ n) ∧
    (0 < prescribedCut ρ₀ w c ρ h n ↔ ρ n < ρ₀) := by
  have below : ρ n < ρ₀ → 0 < prescribedCut ρ₀ w c ρ h n := fun lt =>
    cutValue_pos hc (div_neg_of_neg_of_pos (by linarith) hw) _
  have at_rim : ρ n = ρ₀ → prescribedCut ρ₀ w c ρ h n = 0 := fun eq => by
    change cutValue c ((ρ n - ρ₀)/w) (h n) = 0
    rw [eq,sub_self,zero_div]
    exact cutValue_zero c _
  have above : ρ₀ < ρ n → prescribedCut ρ₀ w c ρ h n < 0 := fun lt =>
    cutValue_neg hc (div_pos (by linarith) hw) fun big => neg (one_le_scaled hw big)
  refine ⟨⟨fun zero => ?_,at_rim⟩,⟨fun lt => ?_,above⟩,⟨fun pos => ?_,below⟩⟩
  · rcases lt_trichotomy (ρ n) ρ₀ with lt | eq | gt
    · exact absurd zero (below lt).ne'
    · exact eq
    · exact absurd zero (above gt).ne
  · rcases lt_trichotomy (ρ n) ρ₀ with lt' | eq | gt
    · exact absurd lt (not_lt.mpr (below lt').le)
    · exact absurd lt (by rw [at_rim eq]; exact lt_irrefl 0)
    · exact gt
  · rcases lt_trichotomy (ρ n) ρ₀ with lt | eq | gt
    · exact lt
    · exact absurd pos (by rw [at_rim eq]; exact lt_irrefl 0)
    · exact absurd pos (not_lt.mpr (above gt).le)

/-- With a margin on the strip the cut lies above the height, strictly
before the end of the collar. -/
theorem prescribedCut_ge (hw : 0 < w) (hc : 0 < c) (n : B) (nonpos : h n ≤ 0)
    (margin : ρ₀ ≤ ρ n → ρ n ≤ ρ₀ + 2*w → h n ≤ -c) :
    h n ≤ prescribedCut ρ₀ w c ρ h n ∧
      (ρ n < ρ₀ + 2*w → h n < prescribedCut ρ₀ w c ρ h n) := by
  rcases lt_or_ge (ρ n) ρ₀ with lt | ge
  · have pos : 0 < prescribedCut ρ₀ w c ρ h n :=
      cutValue_pos hc (div_neg_of_neg_of_pos (by linarith) hw) _
    exact ⟨by linarith,fun _ => by linarith⟩
  · rcases le_or_gt (ρ n) (ρ₀ + 2*w) with le | gt
    · obtain ⟨weak,strict⟩ := cutValue_ge (x := (ρ n - ρ₀)/w) hc (margin ge le)
      exact ⟨weak,fun lt => strict (scaled_lt_two hw lt)⟩
    · refine ⟨(prescribedCut_of_ge hw gt.le).ge,fun lt => absurd lt (not_lt.mpr gt.le)⟩

/-- A negative continuous height has a margin on a compact strip. -/
theorem exists_margin [TopologicalSpace B] {K : Set B} (compact : IsCompact K)
    (ch : ContinuousOn h K) (neg : ∀ n ∈ K, h n < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ∈ K, h n ≤ -c := by
  rcases K.eq_empty_or_nonempty with empty | ne
  · exact ⟨1,one_pos,fun n hn => by rw [empty] at hn; exact absurd hn (notMem_empty n)⟩
  · obtain ⟨n₀,hn₀,top⟩ := compact.exists_isMaxOn ne ch
    exact ⟨-h n₀,by linarith [neg n₀ hn₀],fun n hn => by rw [neg_neg]; exact top hn⟩

theorem continuous_prescribedCut [TopologicalSpace B] (cρ : Continuous ρ) (ch : Continuous h) :
    Continuous (prescribedCut ρ₀ w c ρ h) :=
  (contDiff_cutValue c).continuous.comp (((cρ.sub continuous_const).div_const w).prodMk ch)

/-! ### The new face and the new rim -/

/-- The graph of a continuous function over a set is homeomorphic to the set. -/
def graphHomeomorph [TopologicalSpace B] {k : B → ℝ} (ck : Continuous k) (S : Set B) :
    ↥{z : B × ℝ | z.1 ∈ S ∧ z.2 = k z.1} ≃ₜ ↥S where
  toFun z := ⟨z.val.1,z.property.1⟩
  invFun n := ⟨(n.val,k n.val),⟨n.property,rfl⟩⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property.2.symm)
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.prodMk (ck.comp continuous_subtype_val)).subtype_mk _

/-- The new attaching face is the graph of the cut over the inset region. -/
theorem recutFace_prescribedCut (hw : 0 < w) (hc : 0 < c) (neg : ∀ n, ρ₀ + w ≤ ρ n → h n < 0) :
    recutFace (prescribedCut ρ₀ w c ρ h) =
      {z : B × ℝ | z.1 ∈ {n | ρ₀ ≤ ρ n} ∧ z.2 = prescribedCut ρ₀ w c ρ h z.1} := by
  ext z
  obtain ⟨zero,negative,-⟩ := prescribedCut_sign (c := c) hw hc z.1 (neg z.1)
  constructor
  · rintro ⟨eq,le⟩
    rw [eq] at le
    rcases le.lt_or_eq with lt | e
    · exact ⟨(negative.mp lt).le,eq⟩
    · exact ⟨(zero.mp e).ge,eq⟩
  · rintro ⟨ge,eq⟩
    refine ⟨eq,?_⟩
    rw [eq]
    have ge' : ρ₀ ≤ ρ z.1 := ge
    rcases ge'.lt_or_eq with lt | e
    · exact (negative.mpr lt).le
    · exact (zero.mpr e.symm).le

/-- The new rim, the part of the new face in the free boundary, is the graph
of zero over the level set of the radial parameter. -/
theorem recutRim_prescribedCut (hw : 0 < w) (hc : 0 < c) (neg : ∀ n, ρ₀ + w ≤ ρ n → h n < 0) :
    {z : B × ℝ | z ∈ recutFace (prescribedCut ρ₀ w c ρ h) ∧ z.2 = 0} =
      {z : B × ℝ | z.1 ∈ {n | ρ n = ρ₀} ∧ z.2 = prescribedCut ρ₀ w c ρ h z.1} := by
  ext z
  obtain ⟨zero,-,-⟩ := prescribedCut_sign (c := c) hw hc z.1 (neg z.1)
  constructor
  · rintro ⟨⟨eq,-⟩,flat⟩
    exact ⟨zero.mp (eq ▸ flat),eq⟩
  · rintro ⟨level,eq⟩
    have flat : z.2 = 0 := eq.trans (zero.mpr level)
    exact ⟨⟨eq,flat.le⟩,flat⟩

end Base

/-! ### Transversality at the new rim -/

section Smooth
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ρ h : H → ℝ} {ρ₀ w c : ℝ}

omit [NormedSpace ℝ H] in
/-- Near a point of the level `ρ = ρ₀` the cut is the profile of `ρ`. -/
theorem prescribedCut_eventuallyEq (hw : 0 < w) {v : H} (cρ : ContinuousAt ρ v)
    (level : ρ v = ρ₀) :
    prescribedCut ρ₀ w c ρ h =ᶠ[𝓝 v] fun y => -c * rise (w⁻¹ * (ρ y - ρ₀)) := by
  have near : ∀ᶠ y in 𝓝 v, ρ y < ρ₀ + w :=
    cρ.eventually (Iio_mem_nhds (by linarith : ρ v < ρ₀ + w))
  filter_upwards [near] with y hy
  rw [prescribedCut_of_le hw hy.le,div_eq_inv_mul]

/-- The differential of the cut at a point of the new rim is `-c/w` times the
differential of the radial parameter. The height does not enter. -/
theorem prescribedCut_hasFDerivAt_rim (hw : 0 < w) {v : H} {L : H →L[ℝ] ℝ}
    (dρ : HasFDerivAt ρ L v) (level : ρ v = ρ₀) :
    HasFDerivAt (prescribedCut ρ₀ w c ρ h) ((-(c/w)) • L) v := by
  have inner : HasFDerivAt (fun y => w⁻¹ * (ρ y - ρ₀)) (w⁻¹ • L) v :=
    (dρ.sub_const ρ₀).const_mul w⁻¹
  have base : w⁻¹ * (ρ v - ρ₀) = 0 := by rw [level,sub_self,mul_zero]
  have profile : HasDerivAt rise 1 (w⁻¹ * (ρ v - ρ₀)) := by
    rw [base]
    exact hasDerivAt_rise_zero
  have comp : HasFDerivAt (rise ∘ fun y => w⁻¹ * (ρ y - ρ₀)) ((1:ℝ) • (w⁻¹ • L)) v :=
    profile.comp_hasFDerivAt v inner
  have model : HasFDerivAt (fun y => -c * rise (w⁻¹ * (ρ y - ρ₀)))
      ((-c) • ((1:ℝ) • (w⁻¹ • L))) v := comp.const_mul (-c)
  have same : (-c) • ((1:ℝ) • (w⁻¹ • L)) = (-(c/w)) • L := by
    rw [one_smul,smul_smul]
    congr 1
    rw [div_eq_mul_inv,neg_mul]
  rw [←same]
  exact model.congr_of_eventuallyEq (prescribedCut_eventuallyEq hw dρ.continuousAt level)

/-- The cut is smooth where the radial parameter and the height are. -/
theorem contDiffAt_prescribedCut {v : H} (sρ : ContDiffAt ℝ ∞ ρ v) (sh : ContDiffAt ℝ ∞ h v) :
    ContDiffAt ℝ ∞ (prescribedCut ρ₀ w c ρ h) v :=
  ContDiffAt.comp (g := fun q : ℝ × ℝ => cutValue c q.1 q.2)
    (f := fun y => ((ρ y - ρ₀)/w,h y)) v (contDiff_cutValue c).contDiffAt
    (((sρ.sub contDiffAt_const).div_const w).prodMk sh)

/-- At a point of the new rim the cut is smooth as soon as the radial
parameter is. The height may be arbitrary there. -/
theorem contDiffAt_prescribedCut_rim (hw : 0 < w) {v : H} (sρ : ContDiffAt ℝ ∞ ρ v)
    (level : ρ v = ρ₀) : ContDiffAt ℝ ∞ (prescribedCut ρ₀ w c ρ h) v := by
  have model : ContDiffAt ℝ ∞ (fun y => -c * rise (w⁻¹ * (ρ y - ρ₀))) v :=
    contDiffAt_const.mul (ContDiffAt.comp (g := rise) (f := fun y => w⁻¹ * (ρ y - ρ₀)) v
      contDiff_rise.contDiffAt (contDiffAt_const.mul (sρ.sub contDiffAt_const)))
  exact model.congr_of_eventuallyEq (prescribedCut_eventuallyEq hw sρ.continuousAt level)

/-- At every point of the prescribed rim where the radial parameter is smooth
with nonzero differential, the cut vanishes with nonzero differential, and a
local diffeomorphism which fixes the depth maps the material, the new end
and the new tube onto a half space and its two wedges. -/
theorem prescribedCut_wedge_chart [CompleteSpace H] (hw : 0 < w) (hc : 0 < c) {v : H}
    (sρ : ContDiffAt ℝ ∞ ρ v) (level : ρ v = ρ₀) (regular : fderiv ℝ ρ v ≠ 0) :
    prescribedCut ρ₀ w c ρ h v = 0 ∧
    fderiv ℝ (prescribedCut ρ₀ w c ρ h) v = (-(c/w)) • fderiv ℝ ρ v ∧
    fderiv ℝ (prescribedCut ρ₀ w c ρ h) v ≠ 0 ∧
    ∃ Ψ : OpenPartialHomeomorph (H × ℝ) (H × ℝ),
      (v,(0:ℝ)) ∈ Ψ.source ∧ Ψ (v,0) = (v,0) ∧
      ContDiffAt ℝ ∞ Ψ (v,0) ∧ ContDiffAt ℝ ∞ Ψ.symm (v,0) ∧
      (∀ z, (Ψ z).2 = z.2) ∧
      (∀ z, fderiv ℝ (prescribedCut ρ₀ w c ρ h) v ((Ψ z).1 - v) =
        prescribedCut ρ₀ w c ρ h z.1) ∧
      (∀ z, z ∈ recutEnd (prescribedCut ρ₀ w c ρ h) ↔
        Ψ z ∈ recutEnd fun y => fderiv ℝ (prescribedCut ρ₀ w c ρ h) v (y - v)) ∧
      (∀ z, z ∈ recutTube (prescribedCut ρ₀ w c ρ h) ↔
        Ψ z ∈ recutTube fun y => fderiv ℝ (prescribedCut ρ₀ w c ρ h) v (y - v)) := by
  have zero : prescribedCut ρ₀ w c ρ h v = 0 := by
    change cutValue c ((ρ v - ρ₀)/w) (h v) = 0
    rw [level,sub_self,zero_div]
    exact cutValue_zero c _
  have dρ : HasFDerivAt ρ (fderiv ℝ ρ v) v := (sρ.differentiableAt (by simp)).hasFDerivAt
  have deriv : fderiv ℝ (prescribedCut ρ₀ w c ρ h) v = (-(c/w)) • fderiv ℝ ρ v :=
    (prescribedCut_hasFDerivAt_rim hw dρ level).fderiv
  have ne : fderiv ℝ (prescribedCut ρ₀ w c ρ h) v ≠ 0 := by
    rw [deriv]
    exact smul_ne_zero (neg_ne_zero.mpr (div_pos hc hw).ne') regular
  obtain ⟨Ψ,src,fix,sΨ,sInv,depth,linear,-,ends,tubes,-⟩ :=
    exists_wedge_chart (contDiffAt_prescribedCut_rim hw sρ level) zero ne
  exact ⟨zero,deriv,ne,Ψ,src,fix,sΨ,sInv,depth,linear,ends,tubes⟩

end Smooth

end ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.prescribedCut_sign,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.prescribedCut_ge,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.exists_margin,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.graphHomeomorph,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.recutFace_prescribedCut,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.recutRim_prescribedCut,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.prescribedCut_hasFDerivAt_rim,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.contDiffAt_prescribedCut,
      ``ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.prescribedCut_wedge_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut.prescribedCut_wedge_chart
