import ExtendibilityPaper.SectionNine.BridgeSlitRim

/-! The square-root coordinate of the slit against the ordinary coordinates
of its sheets and of its seam, off the branch point.

Signed slit coordinates are `(s,σ)`: the offset `s` from the rim in the
face, negative inside the face, and the height `σ`, which is the depth `t` on
the middle sheet and `-t` on the end sheet. The square-root coordinate of
the point is a root `(u,v)` of `(u + i v)² = s + i σ` with `v ≥ 0`. The
middle sheet has `u ≥ 0` and the end sheet has `u ≤ 0`.

`BridgeSlitRim.sheetTransition` is the root with `u > 0`. It is defined on
the complement `slitDomain` of the closed negative ray, which is the glued
ray. `BridgeSlitRim.seamTransition` is the root with `v > 0`. It is defined
on the complement `seamDomain` of the closed positive ray, which is the two
free boundary rays. Each is a diffeomorphism of its domain onto an open half
plane, with inverse the polynomial `squareCoordinates`, and the two agree
where `σ > 0`. So

* in the depth coordinates `(s,t)` of the middle sheet the square-root
  coordinate is `sheetTransition (s,t)`, also through the free boundary;
* in the depth coordinates of the end sheet it is the mirror image of
  `sheetTransition (s,t)`;
* in the signed coordinates it is `seamTransition (s,σ)` on both sheets,
  also across the glued ray.

The three domains cover the half plane except for the branch point.

A calibration replaces the depth coordinates of a sheet by other
coordinates before the root is taken. Nothing is assumed about it beyond
what each statement lists: smoothness at the point, and that the calibrated
point stays in the domain of the root used. For the seam the two sheet
calibrations have to be the two halves of one map of the signed
coordinates, and that map has to be smooth across the glued ray. This is a
condition on the pair of calibrations and is not derived here. -/

noncomputable section
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeRimCompatibility
open ExtendibilityPaper.SectionNine.BridgeSlitRim

/-! ### The modulus -/

theorem length_sq (s t : ℝ) : length s t ^ 2 = s^2 + t^2 := Real.sq_sqrt (by positivity)

theorem length_nonneg (s t : ℝ) : 0 ≤ length s t := Real.sqrt_nonneg _

theorem abs_le_length (s t : ℝ) : |s| ≤ length s t :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg t])

theorem length_add_nonneg (s t : ℝ) : 0 ≤ length s t + s := by
  linarith [(abs_le.mp (abs_le_length s t)).1]

theorem length_sub_nonneg (s t : ℝ) : 0 ≤ length s t - s := by
  linarith [(abs_le.mp (abs_le_length s t)).2]

theorem length_add_mul_sub (s t : ℝ) : (length s t + s) * (length s t - s) = t^2 := by
  have h := length_sq s t
  nlinarith

theorem length_neg (s t : ℝ) : length s (-t) = length s t := by
  unfold length
  rw [neg_sq]

theorem across_neg (s t : ℝ) : across s (-t) = across s t := by
  unfold across
  rw [length_neg]

theorem inward_neg (s t : ℝ) : inward s (-t) = inward s t := by
  unfold inward
  rw [length_neg]

theorem across_sq (s t : ℝ) : across s t ^ 2 = (length s t + s)/2 :=
  Real.sq_sqrt (by linarith [length_add_nonneg s t])

theorem inward_sq (s t : ℝ) : inward s t ^ 2 = (length s t - s)/2 :=
  Real.sq_sqrt (by linarith [length_sub_nonneg s t])

/-! ### The two domains -/

/-- The complement of the glued ray `s ≤ 0`, `σ = 0`. -/
def slitDomain : Set (ℝ × ℝ) := {p | 0 < length p.1 p.2 + p.1}

/-- The complement of the free boundary rays `0 ≤ s`, `σ = 0`. -/
def seamDomain : Set (ℝ × ℝ) := {p | 0 < length p.1 p.2 - p.1}

theorem mem_slitDomain_iff {p : ℝ × ℝ} : p ∈ slitDomain ↔ 0 < p.1 ∨ p.2 ≠ 0 := by
  constructor
  · intro h
    by_contra no
    have hs : p.1 ≤ 0 := not_lt.mp fun c => no (Or.inl c)
    have ht : p.2 = 0 := by
      by_contra c
      exact no (Or.inr c)
    have prod := length_add_mul_sub p.1 p.2
    have pos : 0 < length p.1 p.2 - p.1 := by
      change 0 < length p.1 p.2 + p.1 at h
      linarith
    rw [ht] at prod
    change 0 < length p.1 p.2 + p.1 at h
    rw [ht] at h pos
    nlinarith [mul_pos h pos]
  · rintro (hs | ht)
    · change 0 < length p.1 p.2 + p.1
      linarith [length_nonneg p.1 p.2]
    · have prod := length_add_mul_sub p.1 p.2
      have sq : 0 < p.2^2 := by positivity
      rcases (length_add_nonneg p.1 p.2).lt_or_eq with pos | zero
      · exact pos
      · rw [←zero,zero_mul] at prod
        linarith

theorem mem_seamDomain_iff {p : ℝ × ℝ} : p ∈ seamDomain ↔ p.1 < 0 ∨ p.2 ≠ 0 := by
  constructor
  · intro h
    by_contra no
    have hs : 0 ≤ p.1 := not_lt.mp fun c => no (Or.inl c)
    have ht : p.2 = 0 := by
      by_contra c
      exact no (Or.inr c)
    have prod := length_add_mul_sub p.1 p.2
    change 0 < length p.1 p.2 - p.1 at h
    have pos : 0 < length p.1 p.2 + p.1 := by linarith
    rw [ht] at prod h pos
    nlinarith [mul_pos pos h]
  · rintro (hs | ht)
    · change 0 < length p.1 p.2 - p.1
      linarith [length_nonneg p.1 p.2]
    · have prod := length_add_mul_sub p.1 p.2
      have sq : 0 < p.2^2 := by positivity
      rcases (length_sub_nonneg p.1 p.2).lt_or_eq with pos | zero
      · exact pos
      · rw [←zero,mul_zero] at prod
        linarith

/-- Off the branch point, one of the two roots is available. -/
theorem mem_slitDomain_or_mem_seamDomain {p : ℝ × ℝ} (h : p ≠ (0,0)) :
    p ∈ slitDomain ∨ p ∈ seamDomain := by
  by_cases ht : p.2 = 0
  · have hs : p.1 ≠ 0 := fun c => h (Prod.ext c ht)
    rcases lt_or_gt_of_ne hs with neg | pos
    · exact Or.inr (mem_seamDomain_iff.mpr (Or.inl neg))
    · exact Or.inl (mem_slitDomain_iff.mpr (Or.inl pos))
  · exact Or.inl (mem_slitDomain_iff.mpr (Or.inr ht))

theorem continuous_length : Continuous fun p : ℝ × ℝ => length p.1 p.2 := by
  unfold length
  fun_prop

theorem isOpen_slitDomain : IsOpen slitDomain :=
  isOpen_lt continuous_const (continuous_length.add continuous_fst)

theorem isOpen_seamDomain : IsOpen seamDomain :=
  isOpen_lt continuous_const (continuous_length.sub continuous_fst)

theorem across_pos {p : ℝ × ℝ} (h : p ∈ slitDomain) : 0 < across p.1 p.2 :=
  Real.sqrt_pos.mpr (half_pos h)

theorem inward_pos {p : ℝ × ℝ} (h : p ∈ seamDomain) : 0 < inward p.1 p.2 :=
  Real.sqrt_pos.mpr (half_pos h)

/-! ### The two roots and the square -/

/-- Reflection of the height. -/
def reflect (p : ℝ × ℝ) : ℝ × ℝ := (p.1,-p.2)

/-- Exchange of the two sheets in the square-root coordinate. -/
def mirror (q : ℝ × ℝ) : ℝ × ℝ := (-q.1,q.2)

theorem contDiff_reflect : ContDiff ℝ ∞ reflect := contDiff_fst.prodMk contDiff_snd.neg

theorem contDiff_mirror : ContDiff ℝ ∞ mirror := contDiff_fst.neg.prodMk contDiff_snd

theorem reflect_reflect (p : ℝ × ℝ) : reflect (reflect p) = p := Prod.ext rfl (neg_neg p.2)

theorem mirror_mirror (q : ℝ × ℝ) : mirror (mirror q) = q := Prod.ext (neg_neg q.1) rfl

theorem reflect_mem_slitDomain {p : ℝ × ℝ} : reflect p ∈ slitDomain ↔ p ∈ slitDomain := by
  change 0 < length p.1 (-p.2) + p.1 ↔ _
  rw [length_neg]
  rfl

theorem reflect_mem_seamDomain {p : ℝ × ℝ} : reflect p ∈ seamDomain ↔ p ∈ seamDomain := by
  change 0 < length p.1 (-p.2) - p.1 ↔ _
  rw [length_neg]
  rfl

theorem squareCoordinates_mirror (q : ℝ × ℝ) :
    squareCoordinates (mirror q) = reflect (squareCoordinates q) :=
  Prod.ext (by change (-q.1)^2 - q.2^2 = q.1^2 - q.2^2; ring)
    (by change 2*(-q.1)*q.2 = -(2*q.1*q.2); ring)

theorem squareCoordinates_reflect (q : ℝ × ℝ) :
    squareCoordinates (reflect q) = reflect (squareCoordinates q) :=
  Prod.ext (by change q.1^2 - (-q.2)^2 = q.1^2 - q.2^2; ring)
    (by change 2*q.1*(-q.2) = -(2*q.1*q.2); ring)

theorem sheetTransition_reflect (p : ℝ × ℝ) :
    sheetTransition (reflect p) = reflect (sheetTransition p) :=
  Prod.ext (across_neg p.1 p.2) (by
    change (-p.2)/(2 * across p.1 (-p.2)) = -(p.2/(2 * across p.1 p.2))
    rw [across_neg,neg_div])

theorem seamTransition_reflect (p : ℝ × ℝ) :
    seamTransition (reflect p) = mirror (seamTransition p) :=
  Prod.ext (by
    change (-p.2)/(2 * inward p.1 (-p.2)) = -(p.2/(2 * inward p.1 p.2))
    rw [inward_neg,neg_div]) (inward_neg p.1 p.2)

/-- The square of the root with positive first coordinate. -/
theorem square_sheetTransition {p : ℝ × ℝ} (h : p ∈ slitDomain) :
    squareCoordinates (sheetTransition p) = p := by
  have pos := across_pos h
  have sq := across_sq p.1 p.2
  have prod := length_add_mul_sub p.1 p.2
  have h' : 0 < length p.1 p.2 + p.1 := h
  have two : 2 * across p.1 p.2 * (p.2/(2 * across p.1 p.2)) = p.2 := by
    field_simp
  have other : (p.2/(2 * across p.1 p.2))^2 = (length p.1 p.2 - p.1)/2 := by
    have e : (p.2/(2 * across p.1 p.2))^2 = p.2^2/(4 * across p.1 p.2 ^ 2) := by
      rw [div_pow]
      ring
    rw [e,sq,←prod,div_eq_div_iff (by intro c; linarith) (by norm_num)]
    ring
  refine Prod.ext ?_ two
  change across p.1 p.2 ^ 2 - (p.2/(2 * across p.1 p.2))^2 = p.1
  rw [sq,other]
  ring

/-- The square of the root with positive second coordinate. -/
theorem square_seamTransition {p : ℝ × ℝ} (h : p ∈ seamDomain) :
    squareCoordinates (seamTransition p) = p := by
  have pos := inward_pos h
  have sq := inward_sq p.1 p.2
  have prod := length_add_mul_sub p.1 p.2
  have h' : 0 < length p.1 p.2 - p.1 := h
  have two : 2 * (p.2/(2 * inward p.1 p.2)) * inward p.1 p.2 = p.2 := by
    field_simp
  have other : (p.2/(2 * inward p.1 p.2))^2 = (length p.1 p.2 + p.1)/2 := by
    have e : (p.2/(2 * inward p.1 p.2))^2 = p.2^2/(4 * inward p.1 p.2 ^ 2) := by
      rw [div_pow]
      ring
    rw [e,sq,←prod,div_eq_div_iff (by intro c; linarith) (by norm_num)]
    ring
  refine Prod.ext ?_ two
  change (p.2/(2 * inward p.1 p.2))^2 - inward p.1 p.2 ^ 2 = p.1
  rw [sq,other]
  ring

theorem length_square (q : ℝ × ℝ) :
    length (q.1^2 - q.2^2) (2*q.1*q.2) = q.1^2 + q.2^2 := by
  unfold length
  rw [show (q.1^2 - q.2^2)^2 + (2*q.1*q.2)^2 = (q.1^2 + q.2^2)^2 by ring,
    Real.sqrt_sq (by positivity)]

theorem square_mem_slitDomain {q : ℝ × ℝ} (h : 0 < q.1) : squareCoordinates q ∈ slitDomain := by
  change 0 < length (q.1^2 - q.2^2) (2*q.1*q.2) + (q.1^2 - q.2^2)
  rw [length_square]
  nlinarith [sq_pos_of_pos h]

theorem square_mem_seamDomain {q : ℝ × ℝ} (h : 0 < q.2) : squareCoordinates q ∈ seamDomain := by
  change 0 < length (q.1^2 - q.2^2) (2*q.1*q.2) - (q.1^2 - q.2^2)
  rw [length_square]
  nlinarith [sq_pos_of_pos h]

/-- The root with positive first coordinate of a square. -/
theorem sheetTransition_square {q : ℝ × ℝ} (h : 0 < q.1) :
    sheetTransition (squareCoordinates q) = q := by
  have a : across (q.1^2 - q.2^2) (2*q.1*q.2) = q.1 := by
    unfold across
    rw [length_square,show (q.1^2 + q.2^2 + (q.1^2 - q.2^2))/2 = q.1^2 by ring,Real.sqrt_sq h.le]
  refine Prod.ext a ?_
  change 2*q.1*q.2/(2 * across (q.1^2 - q.2^2) (2*q.1*q.2)) = q.2
  rw [a]
  field_simp

/-- The root with positive second coordinate of a square. -/
theorem seamTransition_square {q : ℝ × ℝ} (h : 0 < q.2) :
    seamTransition (squareCoordinates q) = q := by
  have b : inward (q.1^2 - q.2^2) (2*q.1*q.2) = q.2 := by
    unfold inward
    rw [length_square,show (q.1^2 + q.2^2 - (q.1^2 - q.2^2))/2 = q.2^2 by ring,Real.sqrt_sq h.le]
  refine Prod.ext ?_ b
  change 2*q.1*q.2/(2 * inward (q.1^2 - q.2^2) (2*q.1*q.2)) = q.1
  rw [b]
  field_simp

/-- The root of the slit plane onto the right half plane, with inverse the
square. -/
def sheetRoot : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun := sheetTransition
  invFun := squareCoordinates
  source := slitDomain
  target := {q | 0 < q.1}
  map_source' _ hp := across_pos hp
  map_target' _ hq := square_mem_slitDomain hq
  left_inv' _ hp := square_sheetTransition hp
  right_inv' _ hq := sheetTransition_square hq
  open_source := isOpen_slitDomain
  open_target := isOpen_lt continuous_const continuous_fst
  continuousOn_toFun := fun _ hp => (smooth_sheetTransition hp).continuousAt.continuousWithinAt
  continuousOn_invFun := smooth_squareCoordinates.continuous.continuousOn

/-- The root of the plane cut along the positive ray onto the upper half
plane, with inverse the square. -/
def seamRoot : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun := seamTransition
  invFun := squareCoordinates
  source := seamDomain
  target := {q | 0 < q.2}
  map_source' _ hp := inward_pos hp
  map_target' _ hq := square_mem_seamDomain hq
  left_inv' _ hp := square_seamTransition hp
  right_inv' _ hq := seamTransition_square hq
  open_source := isOpen_seamDomain
  open_target := isOpen_lt continuous_const continuous_snd
  continuousOn_toFun := fun _ hp => (smooth_seamTransition hp).continuousAt.continuousWithinAt
  continuousOn_invFun := smooth_squareCoordinates.continuous.continuousOn

theorem contDiffOn_sheetRoot : ContDiffOn ℝ ∞ sheetRoot sheetRoot.source :=
  fun _ hp => (smooth_sheetTransition hp).contDiffWithinAt

theorem contDiffOn_seamRoot : ContDiffOn ℝ ∞ seamRoot seamRoot.source :=
  fun _ hp => (smooth_seamTransition hp).contDiffWithinAt

theorem contDiff_sheetRoot_symm : ContDiff ℝ ∞ sheetRoot.symm := smooth_squareCoordinates

theorem contDiff_seamRoot_symm : ContDiff ℝ ∞ seamRoot.symm := smooth_squareCoordinates

/-- Above the real axis the two roots agree. -/
theorem sheetTransition_eq_seamTransition {p : ℝ × ℝ} (h : 0 < p.2) :
    sheetTransition p = seamTransition p := by
  have dom : p ∈ seamDomain := mem_seamDomain_iff.mpr (Or.inr h.ne')
  have pos := inward_pos dom
  have first : 0 < (seamTransition p).1 := div_pos h (by positivity)
  have eq := sheetTransition_square first
  rwa [square_seamTransition dom] at eq

/-- Below the real axis the root with positive second coordinate is the
mirror image of the other root of the reflected point. -/
theorem mirror_sheetTransition_eq_seamTransition {p : ℝ × ℝ} (h : 0 < p.2) :
    mirror (sheetTransition p) = seamTransition (reflect p) := by
  rw [seamTransition_reflect,sheetTransition_eq_seamTransition h]

/-! ### The two sheets of the slit -/

/-- The real coordinates of a point of the closed half plane. -/
def halfVal (z : Half) : ℝ × ℝ := (z.1,z.2.val)

theorem halfVal_injective : Function.Injective halfVal := by
  intro a b h
  have h₁ : (halfVal a).1 = (halfVal b).1 := congrArg Prod.fst h
  have h₂ : (halfVal a).2 = (halfVal b).2 := congrArg Prod.snd h
  exact Prod.ext h₁ (Subtype.ext h₂)

/-- The middle sheet off the glued ray, in its depth coordinates. -/
theorem plus_val {p : Half} (h : halfVal p ∈ slitDomain) :
    halfVal (plus p) = sheetTransition (halfVal p) :=
  (sheetTransition_agrees p (across_pos h)).symm

/-- The end sheet off the glued ray, in its depth coordinates. -/
theorem minus_val {p : Half} (h : halfVal p ∈ slitDomain) :
    halfVal (minus p) = mirror (sheetTransition (halfVal p)) := by
  rw [←plus_val h]
  rfl

/-- The middle sheet off its free boundary ray, in the signed coordinates. -/
theorem plus_val_seam {p : Half} (h : halfVal p ∈ seamDomain) :
    halfVal (plus p) = seamTransition (halfVal p) :=
  (seamTransition_agrees p (inward_pos h)).1.symm

/-- The end sheet off its free boundary ray, in the signed coordinates. -/
theorem minus_val_seam {p : Half} (h : halfVal p ∈ seamDomain) :
    halfVal (minus p) = seamTransition (reflect (halfVal p)) :=
  (seamTransition_agrees p (inward_pos h)).2.symm

/-- The depth coordinates of the point of the middle sheet with a given
square-root coordinate. -/
theorem foldPoint_val_of_nonneg {z : Half} (h : 0 ≤ z.1) :
    halfVal (foldPoint z) = squareCoordinates (halfVal z) :=
  Prod.ext rfl (by
    change 2*|z.1| * z.2.val = 2*z.1*z.2.val
    rw [abs_of_nonneg h])

/-- The depth coordinates of the point of the end sheet with a given
square-root coordinate. -/
theorem foldPoint_val_of_nonpos {z : Half} (h : z.1 ≤ 0) :
    halfVal (foldPoint z) = reflect (squareCoordinates (halfVal z)) :=
  Prod.ext rfl (by
    change 2*|z.1| * z.2.val = -(2*z.1*z.2.val)
    rw [abs_of_nonpos h]
    ring)

/-! ### Calibrated sheet coordinates -/

/-- A calibration of the depth coordinates of a sheet, smooth at a point
whose calibrated value is off the glued ray: the calibrated square-root
coordinate is smooth there in the depth coordinates. -/
theorem contDiffAt_sheet_calibration {κ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (smooth : ContDiffAt ℝ ∞ κ p) (off : κ p ∈ slitDomain) :
    ContDiffAt ℝ ∞ (fun x => sheetTransition (κ x)) p :=
  (smooth_sheetTransition off).comp p smooth

/-- A calibration of the signed coordinates, smooth at a point whose
calibrated value is off the free boundary rays: the calibrated square-root
coordinate is smooth there in the signed coordinates. -/
theorem contDiffAt_seam_calibration {K : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (smooth : ContDiffAt ℝ ∞ K p) (off : K p ∈ seamDomain) :
    ContDiffAt ℝ ∞ (fun x => seamTransition (K x)) p :=
  (smooth_seamTransition off).comp p smooth

/-- The calibrated square-root coordinate as a function of the uncalibrated
one, on the open side of the middle sheet. -/
theorem contDiffAt_sheet_calibration_change {κ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (smooth : ContDiffAt ℝ ∞ κ (squareCoordinates q))
    (off : κ (squareCoordinates q) ∈ slitDomain) :
    ContDiffAt ℝ ∞ (fun x => sheetTransition (κ (squareCoordinates x))) q :=
  (contDiffAt_sheet_calibration smooth off).comp q smooth_squareCoordinates.contDiffAt

/-- The calibrated square-root coordinate as a function of the uncalibrated
one, on the open side of the end sheet. -/
theorem contDiffAt_end_calibration_change {κ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (smooth : ContDiffAt ℝ ∞ κ (reflect (squareCoordinates q)))
    (off : κ (reflect (squareCoordinates q)) ∈ slitDomain) :
    ContDiffAt ℝ ∞ (fun x => mirror (sheetTransition (κ (reflect (squareCoordinates x))))) q := by
  have inner : ContDiffAt ℝ ∞ (fun x => reflect (squareCoordinates x)) q :=
    contDiff_reflect.contDiffAt.comp q smooth_squareCoordinates.contDiffAt
  have root : ContDiffAt ℝ ∞ (fun x => sheetTransition (κ (reflect (squareCoordinates x)))) q :=
    ContDiffAt.comp (g := fun y => sheetTransition (κ y))
      (f := fun x => reflect (squareCoordinates x)) q
      (contDiffAt_sheet_calibration smooth off) inner
  exact contDiff_mirror.contDiffAt.comp q root

/-- The calibrated square-root coordinate as a function of the uncalibrated
one, across the glued ray. -/
theorem contDiffAt_seam_calibration_change {K : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (smooth : ContDiffAt ℝ ∞ K (squareCoordinates q))
    (off : K (squareCoordinates q) ∈ seamDomain) :
    ContDiffAt ℝ ∞ (fun x => seamTransition (K (squareCoordinates x))) q :=
  (contDiffAt_seam_calibration smooth off).comp q smooth_squareCoordinates.contDiffAt

/-- The calibrated square-root coordinate of a point of the middle sheet, in
terms of its uncalibrated square-root coordinate `z`. Here `Z` is the
calibrated depth coordinate of the point. -/
theorem plus_calibrated {κ : ℝ × ℝ → ℝ × ℝ} {z Z : Half} (hz : 0 ≤ z.1)
    (hZ : halfVal Z = κ (halfVal (foldPoint z))) (off : halfVal Z ∈ slitDomain) :
    halfVal (plus Z) = sheetTransition (κ (squareCoordinates (halfVal z))) := by
  rw [plus_val off,hZ,foldPoint_val_of_nonneg hz]

/-- The calibrated square-root coordinate of a point of the end sheet, in
terms of its uncalibrated square-root coordinate `z`. -/
theorem minus_calibrated {κ : ℝ × ℝ → ℝ × ℝ} {z Z : Half} (hz : z.1 ≤ 0)
    (hZ : halfVal Z = κ (halfVal (foldPoint z))) (off : halfVal Z ∈ slitDomain) :
    halfVal (minus Z) = mirror (sheetTransition (κ (reflect (squareCoordinates (halfVal z))))) := by
  rw [minus_val off,hZ,foldPoint_val_of_nonpos hz]

/-- Two sheet calibrations `κ₀`, `κ₁` which are the two halves of one map
`K` of the signed coordinates. The calibrated square-root coordinate of a
point of either sheet is the root of `K` at its signed coordinates. Here
`p` holds the depth coordinates of the point and `Z₀`, `Z₁` are its
calibrated depth coordinates on the middle sheet and on the end sheet. -/
theorem seam_calibration_two_sheets {κ₀ κ₁ K : ℝ × ℝ → ℝ × ℝ}
    (middle : ∀ s t : ℝ, 0 ≤ t → K (s,t) = κ₀ (s,t))
    (tip : ∀ s t : ℝ, 0 ≤ t → K (s,-t) = reflect (κ₁ (s,t))) (p : Half) {Z₀ Z₁ : Half}
    (h₀ : halfVal Z₀ = κ₀ (halfVal p)) (h₁ : halfVal Z₁ = κ₁ (halfVal p)) :
    (halfVal Z₀ ∈ seamDomain → halfVal (plus Z₀) = seamTransition (K (halfVal p))) ∧
    (halfVal Z₁ ∈ seamDomain →
      halfVal (minus Z₁) = seamTransition (K (reflect (halfVal p)))) := by
  constructor
  · intro off
    rw [plus_val_seam off,h₀]
    exact congrArg seamTransition (middle p.1 p.2.val p.2.property).symm
  · intro off
    rw [minus_val_seam off,h₁]
    exact congrArg seamTransition (tip p.1 p.2.val p.2.property).symm

/-- The same in terms of the uncalibrated square-root coordinate `z` of the
point: on both sheets the calibrated coordinate is the root of `K` at the
square of `z`. -/
theorem seam_calibrated_change {κ₀ κ₁ K : ℝ × ℝ → ℝ × ℝ}
    (middle : ∀ s t : ℝ, 0 ≤ t → K (s,t) = κ₀ (s,t))
    (tip : ∀ s t : ℝ, 0 ≤ t → K (s,-t) = reflect (κ₁ (s,t))) {z Z₀ Z₁ : Half}
    (h₀ : halfVal Z₀ = κ₀ (halfVal (foldPoint z)))
    (h₁ : halfVal Z₁ = κ₁ (halfVal (foldPoint z))) :
    (0 ≤ z.1 → halfVal Z₀ ∈ seamDomain →
      halfVal (plus Z₀) = seamTransition (K (squareCoordinates (halfVal z)))) ∧
    (z.1 ≤ 0 → halfVal Z₁ ∈ seamDomain →
      halfVal (minus Z₁) = seamTransition (K (squareCoordinates (halfVal z)))) := by
  obtain ⟨m₀,m₁⟩ := seam_calibration_two_sheets middle tip (foldPoint z) h₀ h₁
  constructor
  · intro hz off
    rw [m₀ off,foldPoint_val_of_nonneg hz]
  · intro hz off
    rw [m₁ off,foldPoint_val_of_nonpos hz,reflect_reflect]

end ExtendibilityPaper.SectionNine.BridgeRimCompatibility

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.mem_slitDomain_iff,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.mem_seamDomain_iff,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.sheetRoot,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.seamRoot,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.contDiffOn_sheetRoot,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.contDiffOn_seamRoot,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.sheetTransition_eq_seamTransition,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.mirror_sheetTransition_eq_seamTransition,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.plus_val,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.minus_val,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.plus_val_seam,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.minus_val_seam,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.contDiffAt_sheet_calibration_change,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.contDiffAt_end_calibration_change,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.contDiffAt_seam_calibration_change,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.plus_calibrated,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.minus_calibrated,
      ``ExtendibilityPaper.SectionNine.BridgeRimCompatibility.seam_calibrated_change] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeRimCompatibility.seam_calibrated_change
