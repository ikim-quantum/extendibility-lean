import ExtendibilityPaper.Geometry.CappedDiskModel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# The flat cap push used for the readout regions of Proposition `prop:smooth-replacement`

The capped neighbourhood of a disk patch has flat coordinates `(w,τ)`: a
horizontal vector `w` and a height `τ`, with the patch at `‖w‖ ≤ 1`, `τ = 0`
and the rounded rim at `‖w‖ > 1`. For a thickness `a` and an auxiliary radius
`b` this file fixes three sets in these coordinates.

* `known a b` is the slab `‖w‖ ≤ 1`, `-(a+2b) ≤ τ ≤ a` together with the part
  of the rim region inside the disk of radius `a+b` about the point at depth
  `b` below the rim.
* `carved a b` is `known a b` with the open `a`-neighbourhood of the patch
  and the open top face removed.
* `carvedInterior a b` is the part of `carved a b` strictly below the top
  level and strictly outside the closed `a`-neighbourhood of the patch.

The map `capPush a b` is a continuous bijection of the whole coordinate
space. It sends `known a b` onto `carved a b`, the part of `known a b` below
the top level onto `carvedInterior a b`, and it fixes every point below the
depth `a+2b` and every point outside the rim disk. It is the composition of a
vertical compression of the slab and a radial expansion in each level. The
two tangent circles of radii `a` and `a+b` meet at the top of the rim, where
the expansion degenerates; continuity there is a squeeze estimate.
-/

noncomputable section
open Set Metric Topology Filter

namespace ExtendibilityPaper.SectionSeven.ReadoutCapModel

/-! ### Piecewise linear interpolation in one real variable -/

/-- The increasing piecewise linear map with nodes `0 ↦ 0`, `k ↦ A`, `B ↦ B`
and slope one beyond `B`. -/
def pl (k A B m : ℝ) : ℝ := max (min (A*m/k) (A+(m-k)*((B-A)/(B-k)))) m

section PL
variable {k A B m : ℝ}

private theorem ratio_nonneg (hkA : k ≤ A) (hAB : A ≤ B) : 0 ≤ (B-A)/(B-k) :=
  div_nonneg (by linarith) (by linarith)

private theorem ratio_le_one (hkA : k ≤ A) (hAB : A ≤ B) : (B-A)/(B-k) ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by linarith)

private theorem ratio_mul (hkA : k ≤ A) (hAB : A ≤ B) : (B-k)*((B-A)/(B-k)) = B-A := by
  by_cases h : B-k = 0
  · have : A = B := by linarith
    rw [h, this]
    simp
  · field_simp

theorem pl_of_le (hk : 0 < k) (hkA : k ≤ A) (hAB : A ≤ B) (hm : 0 ≤ m) (hmk : m ≤ k) :
    pl k A B m = A*m/k := by
  have hr0 := ratio_nonneg hkA hAB
  have hr1 := ratio_le_one hkA hAB
  have hA : 0 < A := hk.trans_le hkA
  have hdiv : A*m/k = A*(m/k) := by ring
  have hmk' : m/k ≤ 1 := (div_le_one hk).mpr hmk
  have hmk0 : 0 ≤ m/k := div_nonneg hm hk.le
  have hm' : m = k*(m/k) := by field_simp
  have h1 : A*m/k ≤ A+(m-k)*((B-A)/(B-k)) := by
    rw [hdiv]
    have hx : (k-m)*((B-A)/(B-k)) ≤ (k-m)*1 :=
      mul_le_mul_of_nonneg_left hr1 (by linarith)
    have hy : k-m = k*(1-m/k) := by field_simp
    have hz : k*(1-m/k) ≤ A*(1-m/k) :=
      mul_le_mul_of_nonneg_right hkA (by linarith)
    nlinarith
  have h2 : m ≤ A*m/k := by
    rw [hdiv]
    have : k*(m/k) ≤ A*(m/k) := mul_le_mul_of_nonneg_right hkA hmk0
    linarith
  unfold pl
  rw [min_eq_left h1, max_eq_left h2]

theorem pl_of_mem (hk : 0 < k) (hkA : k ≤ A) (hAB : A ≤ B) (hkm : k ≤ m) (hmB : m ≤ B) :
    pl k A B m = A+(m-k)*((B-A)/(B-k)) := by
  have hr0 := ratio_nonneg hkA hAB
  have hr1 := ratio_le_one hkA hAB
  have hrm := ratio_mul hkA hAB
  have hdiv : A*m/k = A*(m/k) := by ring
  have hmk0 : 1 ≤ m/k := (one_le_div hk).mpr hkm
  have h1 : A+(m-k)*((B-A)/(B-k)) ≤ A*m/k := by
    rw [hdiv]
    have hx : (m-k)*((B-A)/(B-k)) ≤ (m-k)*1 :=
      mul_le_mul_of_nonneg_left hr1 (by linarith)
    have hy : m-k = k*(m/k-1) := by field_simp
    have hz : k*(m/k-1) ≤ A*(m/k-1) :=
      mul_le_mul_of_nonneg_right hkA (by linarith)
    nlinarith
  have h2 : m ≤ A+(m-k)*((B-A)/(B-k)) := by
    have hx : (m-k)*(1-(B-A)/(B-k)) ≤ (B-k)*(1-(B-A)/(B-k)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  unfold pl
  rw [min_eq_right h1, max_eq_left h2]

theorem pl_of_ge (hkA : k ≤ A) (hAB : A ≤ B) (hBm : B ≤ m) : pl k A B m = m := by
  have hr1 := ratio_le_one hkA hAB
  have hrm := ratio_mul hkA hAB
  have h2 : A+(m-k)*((B-A)/(B-k)) ≤ m := by
    have hx : (B-k)*(1-(B-A)/(B-k)) ≤ (m-k)*(1-(B-A)/(B-k)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  unfold pl
  exact max_eq_right ((min_le_right _ _).trans h2)

theorem le_pl : m ≤ pl k A B m := le_max_right _ _

theorem pl_le_add (hkA : k ≤ A) (hAB : A ≤ B) (hkm : k ≤ m) : pl k A B m ≤ m+(A-k) := by
  have hr1 := ratio_le_one hkA hAB
  have hx : (m-k)*((B-A)/(B-k)) ≤ (m-k)*1 :=
    mul_le_mul_of_nonneg_left hr1 (by linarith)
  unfold pl
  exact max_le ((min_le_right _ _).trans (by linarith)) (by linarith)

theorem pl_zero (hk : 0 < k) (hkA : k ≤ A) (hAB : A ≤ B) : pl k A B 0 = 0 := by
  rw [pl_of_le hk hkA hAB le_rfl hk.le]
  simp

theorem pl_node (hk : 0 < k) (hkA : k ≤ A) (hAB : A ≤ B) : pl k A B k = A := by
  rw [pl_of_le hk hkA hAB hk.le le_rfl]
  field_simp

theorem pl_top (hkA : k ≤ A) (hAB : A ≤ B) : pl k A B B = B := pl_of_ge hkA hAB le_rfl

theorem continuous_pl (k A B : ℝ) : Continuous (pl k A B) := by
  unfold pl
  fun_prop

/-- The interpolation is strictly increasing as soon as its middle piece is
not degenerate, or else its first node is on the diagonal. -/
theorem strictMono_pl (hk : 0 < k) (hkA : k ≤ A) (hAB : A ≤ B) (hdeg : A < B ∨ A = k) :
    StrictMono (pl k A B) := by
  have hA : 0 < A := hk.trans_le hkA
  by_cases hlt : A < B
  · have hr : 0 < (B-A)/(B-k) := div_pos (by linarith) (by linarith)
    intro m₁ m₂ h
    unfold pl
    apply max_lt_max _ h
    apply min_lt_min
    · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hA) hk
    · have := mul_lt_mul_of_pos_right (sub_lt_sub_right h k) hr
      linarith
  · have hAk : A = k := hdeg.resolve_left hlt
    have hBA : B = A := le_antisymm (not_lt.mp hlt) hAB
    have he : pl k A B = id := by
      funext m
      unfold pl
      rw [hBA, hAk]
      have : k*m/k = m := by field_simp
      rw [this]
      simp
    rw [he]
    exact strictMono_id

end PL

/-! ### The three radial profiles -/

/-- Horizontal radius at height `τ` of the tube of radius `a` about the rim. -/
def tubeRad (a τ : ℝ) : ℝ := 1+Real.sqrt (a^2-τ^2)

/-- Horizontal radius at height `τ` of the disk of radius `a+b` centred at
depth `b` below the rim. -/
def ballRad (a b τ : ℝ) : ℝ := 1+Real.sqrt ((a+b)^2-(τ+b)^2)

/-- Horizontal radius to which the level `τ` of the tube is contracted. -/
def cliffRad (a b τ : ℝ) : ℝ :=
  max (min (3/4+τ/(4*a)) 1) (min 1 (1/2+(-a-τ)/(2*b)))

/-- Height of the contracted slab over horizontal radius `m`. -/
def profile (a m : ℝ) : ℝ := min a (max (-a) (a*(4*m-3)))

section Profiles
variable {a b τ m : ℝ}

theorem continuous_tubeRad (a : ℝ) : Continuous (tubeRad a) := by
  unfold tubeRad
  fun_prop

theorem continuous_ballRad (a b : ℝ) : Continuous (ballRad a b) := by
  unfold ballRad
  fun_prop

theorem continuous_cliffRad (a b : ℝ) : Continuous (cliffRad a b) := by
  unfold cliffRad
  fun_prop

theorem continuous_profile (a : ℝ) : Continuous (profile a) := by
  unfold profile
  fun_prop

theorem one_le_tubeRad : 1 ≤ tubeRad a τ := by
  unfold tubeRad
  linarith [Real.sqrt_nonneg (a^2-τ^2)]

theorem one_le_ballRad : 1 ≤ ballRad a b τ := by
  unfold ballRad
  linarith [Real.sqrt_nonneg ((a+b)^2-(τ+b)^2)]

theorem tubeRad_of_sq_le (h : a^2 ≤ τ^2) : tubeRad a τ = 1 := by
  unfold tubeRad
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
  ring

theorem tubeRad_le_ballRad (ha : 0 < a) (hb : 0 < b) : tubeRad a τ ≤ ballRad a b τ := by
  by_cases h : τ ≤ a
  · unfold tubeRad ballRad
    have : a^2-τ^2 ≤ (a+b)^2-(τ+b)^2 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h)]
    linarith [Real.sqrt_le_sqrt this]
  · rw [tubeRad_of_sq_le (by nlinarith)]
    exact one_le_ballRad

theorem ballRad_of_ge (ha : 0 < a) (hb : 0 < b) (h : a ≤ τ) : ballRad a b τ = 1 := by
  unfold ballRad
  rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
  ring

theorem ballRad_of_le (ha : 0 < a) (hb : 0 < b) (h : τ ≤ -(a+2*b)) : ballRad a b τ = 1 := by
  unfold ballRad
  rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
  ring

theorem half_le_cliffRad (ha : 0 < a) (hb : 0 < b) : 1/2 ≤ cliffRad a b τ := by
  unfold cliffRad
  by_cases h : -a ≤ τ
  · apply le_max_of_le_left
    apply le_min _ (by norm_num)
    have : -(1/4) ≤ τ/(4*a) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  · apply le_max_of_le_right
    apply le_min (by norm_num)
    have : 0 ≤ (-a-τ)/(2*b) := div_nonneg (by linarith) (by positivity)
    linarith

theorem cliffRad_pos (ha : 0 < a) (hb : 0 < b) : 0 < cliffRad a b τ :=
  lt_of_lt_of_le (by norm_num) (half_le_cliffRad ha hb)

theorem cliffRad_le_one : cliffRad a b τ ≤ 1 :=
  max_le (min_le_right _ _) (min_le_left _ _)

theorem cliffRad_le_tubeRad : cliffRad a b τ ≤ tubeRad a τ :=
  cliffRad_le_one.trans one_le_tubeRad

theorem cliffRad_of_mem (ha : 0 < a) (hb : 0 < b) (h₁ : -a ≤ τ) (h₂ : τ ≤ a) :
    cliffRad a b τ = 3/4+τ/(4*a) := by
  have hq : τ/(4*a) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hq' : -(1/4) ≤ τ/(4*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs : (-a-τ)/(2*b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  unfold cliffRad
  rw [min_eq_left (by linarith), max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem cliffRad_of_ge (ha : 0 < a) (h : a ≤ τ) : cliffRad a b τ = 1 := by
  have hq : 1/4 ≤ τ/(4*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold cliffRad
  rw [min_eq_right (by linarith), max_eq_left (min_le_left _ _)]

theorem cliffRad_of_le (hb : 0 < b) (h : τ ≤ -(a+b)) : cliffRad a b τ = 1 := by
  have hs : 1/2 ≤ (-a-τ)/(2*b) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold cliffRad
  rw [min_eq_left (by linarith : (1:ℝ) ≤ 1/2+(-a-τ)/(2*b)), max_eq_right (min_le_right _ _)]

/-- The middle piece of the level interpolation is degenerate only where the
interpolation is the identity. -/
theorem tubeRad_lt_ballRad_or (ha : 0 < a) (hb : 0 < b) :
    tubeRad a τ < ballRad a b τ ∨ tubeRad a τ = cliffRad a b τ := by
  by_cases h₁ : a ≤ τ
  · right
    rw [tubeRad_of_sq_le (by nlinarith), cliffRad_of_ge ha h₁]
  by_cases h₂ : τ ≤ -(a+b)
  · right
    rw [tubeRad_of_sq_le (by nlinarith), cliffRad_of_le hb h₂]
  left
  rw [not_le] at h₁ h₂
  by_cases h₃ : τ ≤ -a
  · rw [tubeRad_of_sq_le (by nlinarith)]
    unfold ballRad
    have : 0 < Real.sqrt ((a+b)^2-(τ+b)^2) := Real.sqrt_pos.mpr (by nlinarith)
    linarith
  · rw [not_le] at h₃
    unfold tubeRad ballRad
    have : Real.sqrt (a^2-τ^2) < Real.sqrt ((a+b)^2-(τ+b)^2) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    linarith

theorem profile_le : profile a m ≤ a := min_le_left _ _

theorem neg_le_profile (ha : 0 < a) : -a ≤ profile a m :=
  le_min (by linarith) (le_max_left _ _)

theorem profile_of_one_le (ha : 0 < a) (hm : 1 ≤ m) : profile a m = a := by
  unfold profile
  apply min_eq_left
  apply le_max_of_le_right
  nlinarith

theorem le_profile_iff (ha : 0 < a) (hb : 0 < b) (hτ : τ ≤ a) :
    τ ≤ profile a m ↔ (τ ≤ -a ∨ cliffRad a b τ ≤ m) := by
  unfold profile
  rw [le_min_iff, le_max_iff, and_iff_right hτ]
  by_cases h : τ ≤ -a
  · simp only [h, true_or]
  · rw [not_le] at h
    rw [cliffRad_of_mem ha hb h.le hτ]
    have he : τ/(4*a) = τ/a/4 := by field_simp
    have hd : τ ≤ a*(4*m-3) ↔ τ/a ≤ 4*m-3 := by
      rw [div_le_iff₀ ha]
      constructor <;> intro hh <;> nlinarith
    rw [he, hd]
    constructor
    · rintro (h' | h')
      · exact absurd h' (not_le.mpr h)
      · right
        linarith
    · rintro (h' | h')
      · exact absurd h' (not_le.mpr h)
      · right
        linarith

theorem lt_profile_iff (ha : 0 < a) (hb : 0 < b) (hτ : τ ≤ a) :
    τ < profile a m ↔ τ < a ∧ (τ < -a ∨ cliffRad a b τ < m) := by
  unfold profile
  rw [lt_min_iff, lt_max_iff]
  apply and_congr_right
  intro _
  by_cases h : τ < -a
  · simp only [h, true_or]
  · rw [not_lt] at h
    rw [cliffRad_of_mem ha hb h hτ]
    have he : τ/(4*a) = τ/a/4 := by field_simp
    have hd : τ < a*(4*m-3) ↔ τ/a < 4*m-3 := by
      rw [div_lt_iff₀ ha]
      constructor <;> intro hh <;> nlinarith
    rw [he, hd]
    constructor
    · rintro (h' | h')
      · exact absurd h' (not_lt.mpr h)
      · right
        linarith
    · rintro (h' | h')
      · exact absurd h' (not_lt.mpr h)
      · right
        linarith

end Profiles

/-! ### Radial expansion in each level -/

/-- The radial rule of the expansion at height `τ`. -/
def expandRad (a b τ m : ℝ) : ℝ := pl (cliffRad a b τ) (tubeRad a τ) (ballRad a b τ) m

/-- The scalar by which a vector of norm `m` at height `τ` is multiplied. -/
def expandFactor (a b τ m : ℝ) : ℝ :=
  expandRad a b τ (max m (cliffRad a b τ))/max m (cliffRad a b τ)

section Expand
variable {a b τ m : ℝ}

theorem strictMono_expandRad (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    StrictMono (expandRad a b τ) :=
  strictMono_pl (cliffRad_pos ha hb) cliffRad_le_tubeRad (tubeRad_le_ballRad ha hb)
    (tubeRad_lt_ballRad_or ha hb)

theorem expandRad_cliff (ha : 0 < a) (hb : 0 < b) :
    expandRad a b τ (cliffRad a b τ) = tubeRad a τ :=
  pl_node (cliffRad_pos ha hb) cliffRad_le_tubeRad (tubeRad_le_ballRad ha hb)

theorem expandRad_ball (ha : 0 < a) (hb : 0 < b) :
    expandRad a b τ (ballRad a b τ) = ballRad a b τ :=
  pl_top cliffRad_le_tubeRad (tubeRad_le_ballRad ha hb)

theorem expandRad_of_ball_le (ha : 0 < a) (hb : 0 < b) (h : ballRad a b τ ≤ m) :
    expandRad a b τ m = m :=
  pl_of_ge cliffRad_le_tubeRad (tubeRad_le_ballRad ha hb) h

theorem one_le_expandFactor (ha : 0 < a) (hb : 0 < b) : 1 ≤ expandFactor a b τ m := by
  have hk := cliffRad_pos (τ := τ) ha hb
  have hpos : 0 < max m (cliffRad a b τ) := hk.trans_le (le_max_right _ _)
  unfold expandFactor expandRad
  rw [one_le_div hpos]
  exact le_pl

theorem expandFactor_le (ha : 0 < a) (hb : 0 < b) :
    expandFactor a b τ m ≤ 1+2*(tubeRad a τ-cliffRad a b τ) := by
  have hk := half_le_cliffRad (τ := τ) ha hb
  have hmax : 1/2 ≤ max m (cliffRad a b τ) := hk.trans (le_max_right _ _)
  have hpos : 0 < max m (cliffRad a b τ) := lt_of_lt_of_le (by norm_num) hmax
  have hd : 0 ≤ tubeRad a τ-cliffRad a b τ := sub_nonneg.mpr cliffRad_le_tubeRad
  unfold expandFactor expandRad
  rw [div_le_iff₀ hpos]
  have := pl_le_add (k := cliffRad a b τ) (A := tubeRad a τ) (B := ballRad a b τ)
    (m := max m (cliffRad a b τ)) cliffRad_le_tubeRad (tubeRad_le_ballRad ha hb)
    (le_max_right _ _)
  nlinarith

theorem expandFactor_eq_one (ha : 0 < a) (hb : 0 < b) (h : tubeRad a τ = cliffRad a b τ) :
    expandFactor a b τ m = 1 :=
  le_antisymm ((expandFactor_le ha hb).trans (by rw [h]; simp)) (one_le_expandFactor ha hb)

theorem expandFactor_mul (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m) :
    expandFactor a b τ m*m = expandRad a b τ m := by
  have hk := cliffRad_pos (τ := τ) ha hb
  unfold expandFactor
  by_cases h : cliffRad a b τ ≤ m
  · rw [max_eq_left h]
    have hmpos : 0 < m := hk.trans_le h
    field_simp
  · rw [not_le] at h
    rw [max_eq_right h.le, expandRad_cliff ha hb]
    unfold expandRad
    rw [pl_of_le hk cliffRad_le_tubeRad (tubeRad_le_ballRad ha hb) hm h.le]
    ring

theorem expandFactor_of_ball_le (ha : 0 < a) (hb : 0 < b) (h : ballRad a b τ ≤ m) :
    expandFactor a b τ m = 1 := by
  have hk := cliffRad_pos (τ := τ) ha hb
  have hkm : cliffRad a b τ ≤ m :=
    (cliffRad_le_tubeRad.trans (tubeRad_le_ballRad ha hb)).trans h
  unfold expandFactor
  rw [max_eq_left hkm, expandRad_of_ball_le ha hb h]
  exact div_self (hk.trans_le hkm).ne'

/-- Joint continuity of the scalar. At the two degenerate heights the
interpolation is squeezed onto the identity. -/
theorem continuous_expandFactor (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun p : ℝ × ℝ => expandFactor a b p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, m₀⟩
  have hκ : Continuous (fun p : ℝ × ℝ => cliffRad a b p.1) :=
    (continuous_cliffRad a b).comp continuous_fst
  have hA : Continuous (fun p : ℝ × ℝ => tubeRad a p.1) :=
    (continuous_tubeRad a).comp continuous_fst
  have hB : Continuous (fun p : ℝ × ℝ => ballRad a b p.1) :=
    (continuous_ballRad a b).comp continuous_fst
  by_cases hdeg : ballRad a b τ₀ = cliffRad a b τ₀
  · have hAk : tubeRad a τ₀ = cliffRad a b τ₀ :=
      le_antisymm ((tubeRad_le_ballRad ha hb).trans hdeg.le) cliffRad_le_tubeRad
    have hval : expandFactor a b τ₀ m₀ = 1 := expandFactor_eq_one ha hb hAk
    have hup : Continuous (fun p : ℝ × ℝ => 1+2*(tubeRad a p.1-cliffRad a b p.1)) := by
      fun_prop
    have hup0 : (fun p : ℝ × ℝ => 1+2*(tubeRad a p.1-cliffRad a b p.1)) (τ₀, m₀) = 1 := by
      simp [hAk]
    change Tendsto (fun p : ℝ × ℝ => expandFactor a b p.1 p.2) (𝓝 (τ₀, m₀))
      (𝓝 (expandFactor a b τ₀ m₀))
    rw [hval]
    have hupt : Tendsto (fun p : ℝ × ℝ => 1+2*(tubeRad a p.1-cliffRad a b p.1)) (𝓝 (τ₀, m₀))
        (𝓝 ((fun p : ℝ × ℝ => 1+2*(tubeRad a p.1-cliffRad a b p.1)) (τ₀, m₀))) :=
      hup.tendsto _
    rw [hup0] at hupt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (1:ℝ))) hupt
    · intro p
      exact one_le_expandFactor ha hb
    · intro p
      exact expandFactor_le ha hb
  · have hne : (fun p : ℝ × ℝ => ballRad a b p.1-cliffRad a b p.1) (τ₀, m₀) ≠ 0 :=
      sub_ne_zero.mpr hdeg
    have hmaxne : (fun p : ℝ × ℝ => max p.2 (cliffRad a b p.1)) (τ₀, m₀) ≠ 0 :=
      ((cliffRad_pos ha hb).trans_le (le_max_right _ _)).ne'
    have hkne : (fun p : ℝ × ℝ => cliffRad a b p.1) (τ₀, m₀) ≠ 0 := (cliffRad_pos ha hb).ne'
    have hmax : ContinuousAt (fun p : ℝ × ℝ => max p.2 (cliffRad a b p.1)) (τ₀, m₀) :=
      (continuous_snd.max hκ).continuousAt
    have hratio : ContinuousAt (fun p : ℝ × ℝ =>
        (ballRad a b p.1-tubeRad a p.1)/(ballRad a b p.1-cliffRad a b p.1)) (τ₀, m₀) :=
      (hB.sub hA).continuousAt.div (hB.sub hκ).continuousAt hne
    have hfirst : ContinuousAt (fun p : ℝ × ℝ =>
        tubeRad a p.1*max p.2 (cliffRad a b p.1)/cliffRad a b p.1) (τ₀, m₀) :=
      (hA.continuousAt.mul hmax).div hκ.continuousAt hkne
    have hsecond : ContinuousAt (fun p : ℝ × ℝ =>
        tubeRad a p.1+(max p.2 (cliffRad a b p.1)-cliffRad a b p.1)*
          ((ballRad a b p.1-tubeRad a p.1)/(ballRad a b p.1-cliffRad a b p.1))) (τ₀, m₀) :=
      hA.continuousAt.add ((hmax.sub hκ.continuousAt).mul hratio)
    exact ((hfirst.min hsecond).max hmax).div hmax hmaxne

end Expand

/-! ### Vertical compression of the slab -/

/-- The increasing piecewise linear map of the height with nodes
`-c ↦ -c`, `a ↦ θ` and slope one outside `[-c,a]`. -/
def vl (c a θ τ : ℝ) : ℝ := max (min τ (-c+(τ+c)*((θ+c)/(a+c)))) (θ+τ-a)

section VL
variable {c a θ τ : ℝ}

theorem continuous_vl (c a : ℝ) : Continuous (fun p : ℝ × ℝ => vl c a p.1 p.2) := by
  unfold vl
  fun_prop

theorem strictMono_vl (hac : 0 < a+c) (hθ : 0 < θ+c) : StrictMono (vl c a θ) := by
  have hr : 0 < (θ+c)/(a+c) := div_pos hθ hac
  intro τ₁ τ₂ h
  unfold vl
  apply max_lt_max _ (by linarith)
  apply min_lt_min h
  have := mul_lt_mul_of_pos_right (add_lt_add_right h c) hr
  linarith

theorem vl_bottom (hθa : θ ≤ a) : vl c a θ (-c) = -c := by
  unfold vl
  simp only [neg_add_cancel, zero_mul, add_zero, min_self]
  exact max_eq_left (by linarith)

theorem vl_top (hac : 0 < a+c) : vl c a θ a = θ := by
  have : (a+c)*((θ+c)/(a+c)) = θ+c := by field_simp
  unfold vl
  rw [this]
  have h₁ : -c+(θ+c) = θ := by ring
  have h₂ : θ+a-a = θ := by ring
  rw [h₁, h₂]
  exact max_eq_right (min_le_right _ _)

theorem vl_of_eq (hac : 0 < a+c) : vl c a a τ = τ := by
  have : (a+c)/(a+c) = 1 := div_self hac.ne'
  unfold vl
  rw [this]
  have h₁ : -c+(τ+c)*1 = τ := by ring
  have h₂ : a+τ-a = τ := by ring
  rw [h₁, h₂]
  simp

theorem vl_of_le (hac : 0 < a+c) (hθa : θ ≤ a) (h : τ ≤ -c) :
    vl c a θ τ = τ := by
  have hr1 : (θ+c)/(a+c) ≤ 1 := (div_le_one hac).mpr (by linarith)
  have hx : (τ+c)*1 ≤ (τ+c)*((θ+c)/(a+c)) :=
    mul_le_mul_of_nonpos_left hr1 (by linarith)
  unfold vl
  rw [min_eq_left (by linarith)]
  exact max_eq_left (by linarith)

theorem vl_le_self (hθa : θ ≤ a) : vl c a θ τ ≤ τ := by
  unfold vl
  exact max_le (min_le_left _ _) (by linarith)

theorem le_vl : θ+τ-a ≤ vl c a θ τ := le_max_right _ _

theorem surjective_vl (hθa : θ ≤ a) : Function.Surjective (vl c a θ) := by
  intro y
  have hcont : ContinuousOn (vl c a θ) (Icc y (y+(a-θ))) :=
    ((continuous_vl c a).comp (Continuous.prodMk_right θ)).continuousOn
  have hmem : y ∈ Icc (vl c a θ y) (vl c a θ (y+(a-θ))) :=
    ⟨vl_le_self hθa, by have := le_vl (c := c) (a := a) (θ := θ) (τ := y+(a-θ)); linarith⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith) hcont hmem
  exact ⟨x, hx⟩

end VL

/-! ### The two maps of the coordinate space -/

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Vertical compression: the fibre `[-(a+2b),a]` over a slab point of
horizontal radius `m` is mapped onto `[-(a+2b),profile a m]`. -/
def compress (a b : ℝ) (q : H × ℝ) : H × ℝ :=
  (q.1, vl (a+2*b) a (profile a ‖q.1‖) q.2)

/-- Radial expansion in each level. -/
def expand (a b : ℝ) (q : H × ℝ) : H × ℝ :=
  (expandFactor a b q.2 ‖q.1‖ • q.1, q.2)

/-- The cap push. -/
def capPush (a b : ℝ) (q : H × ℝ) : H × ℝ := expand a b (compress a b q)

/-- The slab together with the known part of the rim region. -/
def known (a b : ℝ) : Set (H × ℝ) :=
  {q | -(a+2*b) ≤ q.2 ∧ q.2 ≤ a ∧ ‖q.1‖ ≤ ballRad a b q.2}

/-- The intermediate region between the two maps. -/
def notched (a b : ℝ) : Set (H × ℝ) :=
  {q | -(a+2*b) ≤ q.2 ∧ q.2 ≤ a ∧ ‖q.1‖ ≤ ballRad a b q.2 ∧
    (q.2 ≤ -a ∨ cliffRad a b q.2 ≤ ‖q.1‖)}

/-- The known region with the open neighbourhood of the patch and the open
top face removed. -/
def carved (a b : ℝ) : Set (H × ℝ) :=
  {q | -(a+2*b) ≤ q.2 ∧ q.2 ≤ a ∧ ‖q.1‖ ≤ ballRad a b q.2 ∧
    (q.2 ≤ -a ∨ tubeRad a q.2 ≤ ‖q.1‖)}

/-- The part of the carved region strictly below the top level and strictly
outside the closed neighbourhood of the patch. -/
def carvedInterior (a b : ℝ) : Set (H × ℝ) :=
  {q | -(a+2*b) ≤ q.2 ∧ q.2 < a ∧ ‖q.1‖ ≤ ballRad a b q.2 ∧
    (q.2 < -a ∨ tubeRad a q.2 < ‖q.1‖)}

section Maps
variable {a b : ℝ}

omit [NormedSpace ℝ H] in
theorem continuous_compress (a b : ℝ) : Continuous (compress a b : H × ℝ → H × ℝ) := by
  have h : Continuous (fun q : H × ℝ => ((profile a ‖q.1‖, q.2) : ℝ × ℝ)) :=
    ((continuous_profile a).comp continuous_fst.norm).prodMk continuous_snd
  exact continuous_fst.prodMk ((continuous_vl (a+2*b) a).comp h)

theorem continuous_expand (ha : 0 < a) (hb : 0 < b) :
    Continuous (expand a b : H × ℝ → H × ℝ) := by
  have h : Continuous (fun q : H × ℝ => ((q.2, ‖q.1‖) : ℝ × ℝ)) :=
    continuous_snd.prodMk continuous_fst.norm
  exact (((continuous_expandFactor ha hb).comp h).smul continuous_fst).prodMk continuous_snd

theorem continuous_capPush (ha : 0 < a) (hb : 0 < b) :
    Continuous (capPush a b : H × ℝ → H × ℝ) :=
  (continuous_expand ha hb).comp (continuous_compress a b)

private theorem profile_add_pos (ha : 0 < a) (hb : 0 < b) (m : ℝ) :
    0 < profile a m+(a+2*b) := by
  linarith [neg_le_profile (m := m) ha]

omit [NormedSpace ℝ H] in
theorem compress_injective (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (compress a b : H × ℝ → H × ℝ) := by
  rintro ⟨w₁, τ₁⟩ ⟨w₂, τ₂⟩ h
  have hw : w₁ = w₂ := congrArg Prod.fst h
  subst hw
  have hτ := congrArg Prod.snd h
  exact Prod.ext rfl ((strictMono_vl (by linarith) (profile_add_pos ha hb _)).injective hτ)

omit [NormedSpace ℝ H] in
theorem compress_surjective (a b : ℝ) :
    Function.Surjective (compress a b : H × ℝ → H × ℝ) := by
  rintro ⟨w, σ⟩
  obtain ⟨τ, hτ⟩ := surjective_vl (c := a+2*b) (profile_le (a := a) (m := ‖w‖)) σ
  exact ⟨(w, τ), Prod.ext rfl hτ⟩

theorem norm_expand_fst (ha : 0 < a) (hb : 0 < b) (q : H × ℝ) :
    ‖(expand a b q).1‖ = expandRad a b q.2 ‖q.1‖ := by
  change ‖expandFactor a b q.2 ‖q.1‖ • q.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_expandFactor ha hb)),
    expandFactor_mul ha hb (norm_nonneg _)]

theorem expand_injective (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (expand a b : H × ℝ → H × ℝ) := by
  rintro ⟨w₁, τ₁⟩ ⟨w₂, τ₂⟩ h
  have hτ : τ₁ = τ₂ := congrArg Prod.snd h
  subst hτ
  have hn : expandRad a b τ₁ ‖w₁‖ = expandRad a b τ₁ ‖w₂‖ := by
    rw [← norm_expand_fst ha hb (w₁, τ₁), ← norm_expand_fst ha hb (w₂, τ₁), h]
  have hm : ‖w₁‖ = ‖w₂‖ := (strictMono_expandRad ha hb τ₁).injective hn
  have hw := congrArg Prod.fst h
  change expandFactor a b τ₁ ‖w₁‖ • w₁ = expandFactor a b τ₁ ‖w₂‖ • w₂ at hw
  rw [hm] at hw
  have hne : expandFactor a b τ₁ ‖w₂‖ ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_expandFactor ha hb)).ne'
  exact Prod.ext (smul_right_injective H hne hw) rfl

theorem expand_surjective (ha : 0 < a) (hb : 0 < b) :
    Function.Surjective (expand a b : H × ℝ → H × ℝ) := by
  rintro ⟨w, τ⟩
  have hk := cliffRad_pos (τ := τ) ha hb
  have hcont : ContinuousOn (expandRad a b τ) (Icc 0 ‖w‖) :=
    (continuous_pl _ _ _).continuousOn
  have hmem : ‖w‖ ∈ Icc (expandRad a b τ 0) (expandRad a b τ ‖w‖) := by
    refine ⟨?_, le_pl⟩
    unfold expandRad
    rw [pl_zero hk cliffRad_le_tubeRad (tubeRad_le_ballRad ha hb)]
    exact norm_nonneg _
  obtain ⟨m, hm, hmw⟩ := intermediate_value_Icc (norm_nonneg w) hcont hmem
  have hfpos : 0 < expandFactor a b τ m :=
    lt_of_lt_of_le zero_lt_one (one_le_expandFactor ha hb)
  have hnorm : ‖(expandFactor a b τ m)⁻¹ • w‖ = m := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hfpos.le, ← hmw,
      ← expandFactor_mul ha hb hm.1]
    field_simp
  refine ⟨((expandFactor a b τ m)⁻¹ • w, τ), Prod.ext ?_ rfl⟩
  change expandFactor a b τ ‖(expandFactor a b τ m)⁻¹ • w‖ • (expandFactor a b τ m)⁻¹ • w = w
  rw [hnorm, smul_smul, mul_inv_cancel₀ hfpos.ne', one_smul]

/-- The cap push is a bijection of the whole coordinate space. -/
theorem capPush_bijective (ha : 0 < a) (hb : 0 < b) :
    Function.Bijective (capPush a b : H × ℝ → H × ℝ) :=
  ⟨(expand_injective ha hb).comp (compress_injective ha hb),
    (expand_surjective ha hb).comp (compress_surjective a b)⟩

omit [NormedSpace ℝ H] in
theorem compress_mem_notched_iff (ha : 0 < a) (hb : 0 < b) (q : H × ℝ) :
    compress a b q ∈ notched (H := H) a b ↔ q ∈ known (H := H) a b := by
  obtain ⟨w, τ⟩ := q
  have hac : 0 < a+(a+2*b) := by linarith
  have hθ := profile_add_pos ha hb ‖w‖
  have hmono := strictMono_vl hac hθ
  have hbot : vl (a+2*b) a (profile a ‖w‖) (-(a+2*b)) = -(a+2*b) := vl_bottom profile_le
  have htop : vl (a+2*b) a (profile a ‖w‖) a = profile a ‖w‖ := vl_top hac
  change (-(a+2*b) ≤ vl (a+2*b) a (profile a ‖w‖) τ ∧ vl (a+2*b) a (profile a ‖w‖) τ ≤ a ∧
    ‖w‖ ≤ ballRad a b (vl (a+2*b) a (profile a ‖w‖) τ) ∧
      (vl (a+2*b) a (profile a ‖w‖) τ ≤ -a ∨
        cliffRad a b (vl (a+2*b) a (profile a ‖w‖) τ) ≤ ‖w‖)) ↔
    (-(a+2*b) ≤ τ ∧ τ ≤ a ∧ ‖w‖ ≤ ballRad a b τ)
  by_cases hw : 1 ≤ ‖w‖
  · rw [profile_of_one_le ha hw, vl_of_eq hac]
    constructor
    · rintro ⟨h₁, h₂, h₃, _⟩
      exact ⟨h₁, h₂, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, h₂, h₃, Or.inr (cliffRad_le_one.trans hw)⟩
  · rw [not_le] at hw
    have hB : ∀ σ, ‖w‖ ≤ ballRad a b σ := fun σ => hw.le.trans one_le_ballRad
    have h₁ : -(a+2*b) ≤ vl (a+2*b) a (profile a ‖w‖) τ ↔ -(a+2*b) ≤ τ := by
      have h := hmono.le_iff_le (a := -(a+2*b)) (b := τ)
      rwa [hbot] at h
    have h₂ : vl (a+2*b) a (profile a ‖w‖) τ ≤ profile a ‖w‖ ↔ τ ≤ a := by
      have h := hmono.le_iff_le (a := τ) (b := a)
      rwa [htop] at h
    constructor
    · rintro ⟨g₁, g₂, _, g₄⟩
      exact ⟨h₁.mp g₁, h₂.mp ((le_profile_iff ha hb g₂).mpr g₄), hB _⟩
    · rintro ⟨g₁, g₂, _⟩
      have g := h₂.mpr g₂
      have gle : vl (a+2*b) a (profile a ‖w‖) τ ≤ a := g.trans profile_le
      exact ⟨h₁.mpr g₁, gle, hB _, (le_profile_iff ha hb gle).mp g⟩

theorem expand_mem_carved_iff (ha : 0 < a) (hb : 0 < b) (q : H × ℝ) :
    expand a b q ∈ carved (H := H) a b ↔ q ∈ notched (H := H) a b := by
  have hmono := strictMono_expandRad ha hb q.2
  have hB : expandRad a b q.2 ‖q.1‖ ≤ ballRad a b q.2 ↔ ‖q.1‖ ≤ ballRad a b q.2 := by
    have h := hmono.le_iff_le (a := ‖q.1‖) (b := ballRad a b q.2)
    rwa [expandRad_ball ha hb] at h
  have hA : tubeRad a q.2 ≤ expandRad a b q.2 ‖q.1‖ ↔ cliffRad a b q.2 ≤ ‖q.1‖ := by
    have h := hmono.le_iff_le (a := cliffRad a b q.2) (b := ‖q.1‖)
    rwa [expandRad_cliff ha hb] at h
  change (-(a+2*b) ≤ q.2 ∧ q.2 ≤ a ∧ ‖(expand a b q).1‖ ≤ ballRad a b q.2 ∧
    (q.2 ≤ -a ∨ tubeRad a q.2 ≤ ‖(expand a b q).1‖)) ↔ _
  rw [norm_expand_fst ha hb, hB, hA]
  rfl

/-- The cap push sends the known region exactly onto the carved region. -/
theorem capPush_mem_carved_iff (ha : 0 < a) (hb : 0 < b) (q : H × ℝ) :
    capPush a b q ∈ carved (H := H) a b ↔ q ∈ known (H := H) a b :=
  (expand_mem_carved_iff ha hb _).trans (compress_mem_notched_iff ha hb q)

omit [NormedSpace ℝ H] in
theorem compress_eq_self (ha : 0 < a) (hb : 0 < b) {q : H × ℝ}
    (h : q.2 ≤ -(a+2*b) ∨ 1 ≤ ‖q.1‖) : compress a b q = q := by
  have hac : 0 < a+(a+2*b) := by linarith
  refine Prod.ext rfl ?_
  change vl (a+2*b) a (profile a ‖q.1‖) q.2 = q.2
  rcases h with h | h
  · exact vl_of_le hac profile_le h
  · rw [profile_of_one_le ha h, vl_of_eq hac]

theorem expand_eq_self (ha : 0 < a) (hb : 0 < b) {q : H × ℝ}
    (h : q.2 ≤ -(a+2*b) ∨ ballRad a b q.2 ≤ ‖q.1‖) : expand a b q = q := by
  refine Prod.ext ?_ rfl
  change expandFactor a b q.2 ‖q.1‖ • q.1 = q.1
  rcases h with h | h
  · have hk : tubeRad a q.2 = cliffRad a b q.2 := by
      rw [tubeRad_of_sq_le (by nlinarith), cliffRad_of_le hb (by linarith)]
    rw [expandFactor_eq_one ha hb hk, one_smul]
  · rw [expandFactor_of_ball_le ha hb h, one_smul]

/-- The cap push fixes every point below the depth `a+2b` and every point
outside the rim disk. -/
theorem capPush_eq_self (ha : 0 < a) (hb : 0 < b) {q : H × ℝ}
    (h : q.2 ≤ -(a+2*b) ∨ ballRad a b q.2 ≤ ‖q.1‖) : capPush a b q = q := by
  have hc : compress a b q = q :=
    compress_eq_self ha hb (h.imp_right fun h' => one_le_ballRad.trans h')
  unfold capPush
  rw [hc]
  exact expand_eq_self ha hb h

/-- Below the top level the cap push lands strictly outside the closed
neighbourhood of the patch, and conversely. -/
theorem capPush_mem_carvedInterior_iff (ha : 0 < a) (hb : 0 < b) (q : H × ℝ) :
    capPush a b q ∈ carvedInterior (H := H) a b ↔ q ∈ known (H := H) a b ∧ q.2 < a := by
  obtain ⟨w, τ⟩ := q
  have hac : 0 < a+(a+2*b) := by linarith
  have hθ := profile_add_pos ha hb ‖w‖
  have hmonoV := strictMono_vl hac hθ
  have htop : vl (a+2*b) a (profile a ‖w‖) a = profile a ‖w‖ := vl_top hac
  set σ := vl (a+2*b) a (profile a ‖w‖) τ with hσ
  have hmono := strictMono_expandRad ha hb σ
  have hA : tubeRad a σ < expandRad a b σ ‖w‖ ↔ cliffRad a b σ < ‖w‖ := by
    have h := hmono.lt_iff_lt (a := cliffRad a b σ) (b := ‖w‖)
    rwa [expandRad_cliff ha hb] at h
  have hlt : σ < profile a ‖w‖ ↔ τ < a := by
    have h := hmonoV.lt_iff_lt (a := τ) (b := a)
    rwa [htop] at h
  have hmem := capPush_mem_carved_iff ha hb (w, τ)
  have hnorm : ‖(capPush a b (w, τ)).1‖ = expandRad a b σ ‖w‖ :=
    norm_expand_fst ha hb (compress a b (w, τ))
  have hsnd : (capPush a b (w, τ)).2 = σ := rfl
  constructor
  · rintro ⟨g₁, g₂, g₃, g₄⟩
    rw [hsnd] at g₁ g₂ g₃ g₄
    rw [hnorm] at g₃ g₄
    have hcar : capPush a b (w, τ) ∈ carved (H := H) a b := by
      refine ⟨by rw [hsnd]; exact g₁, by rw [hsnd]; exact g₂.le, by rw [hsnd, hnorm]; exact g₃, ?_⟩
      rw [hsnd, hnorm]
      exact g₄.imp le_of_lt le_of_lt
    refine ⟨hmem.mp hcar, hlt.mp ?_⟩
    exact (lt_profile_iff ha hb g₂.le).mpr ⟨g₂, g₄.imp_right hA.mp⟩
  · rintro ⟨hk, hτ⟩
    obtain ⟨g₁, g₂, g₃, _⟩ := hmem.mpr hk
    rw [hsnd] at g₁ g₂ g₃
    have h := (lt_profile_iff ha hb g₂).mp (hlt.mpr hτ)
    refine ⟨by rw [hsnd]; exact g₁, by rw [hsnd]; exact h.1, by rw [hsnd]; exact g₃, ?_⟩
    rw [hsnd, hnorm]
    exact h.2.imp_right hA.mpr

end Maps

/-! ### Flat coordinates of the capped source -/

/-- Flat coordinates of a capped source point `(v,t,s)`: the rim coordinate
`s` is added to the horizontal radius. -/
def toFlat (p : H × ℝ × ℝ) : H × ℝ := ((1+p.2.2) • p.1, p.2.1)

/-- Capped coordinates of a flat point. -/
def ofFlat (q : H × ℝ) : H × ℝ × ℝ :=
  ((max ‖q.1‖ 1)⁻¹ • q.1, q.2, max (‖q.1‖-1) 0)

/-- Squared distance from a flat point to the flat patch. -/
def radSq (q : H × ℝ) : ℝ := q.2^2+(max (‖q.1‖-1) 0)^2

theorem continuous_toFlat : Continuous (toFlat : H × ℝ × ℝ → H × ℝ) := by
  unfold toFlat
  fun_prop

theorem continuous_ofFlat : Continuous (ofFlat : H × ℝ → H × ℝ × ℝ) := by
  have hpos : ∀ q : H × ℝ, max ‖q.1‖ 1 ≠ 0 := fun q =>
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
  have h₁ : Continuous (fun q : H × ℝ => (max ‖q.1‖ 1)⁻¹ • q.1) :=
    ((continuous_fst.norm.max continuous_const).inv₀ hpos).smul continuous_fst
  have h₂ : Continuous (fun q : H × ℝ => max (‖q.1‖-1) 0) :=
    (continuous_fst.norm.sub continuous_const).max continuous_const
  exact h₁.prodMk (continuous_snd.prodMk h₂)

theorem toFlat_ofFlat (q : H × ℝ) : toFlat (ofFlat q) = q := by
  have hpos : 0 < max ‖q.1‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have he : 1+max (‖q.1‖-1) 0 = max ‖q.1‖ 1 := by
    rw [← max_add_add_left]
    simp
  refine Prod.ext ?_ rfl
  change (1+max (‖q.1‖-1) 0) • (max ‖q.1‖ 1)⁻¹ • q.1 = q.1
  rw [he, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

theorem ofFlat_toFlat {ρ : ℝ} {p : H × ℝ × ℝ}
    (hp : p ∈ Geometry.CappedDisk.model H ρ) : ofFlat (toFlat p) = p := by
  obtain ⟨v, t, s⟩ := p
  obtain ⟨hv, hs, hcomp, _⟩ := hp
  change ‖v‖ ≤ 1 at hv
  change 0 ≤ s at hs
  change s*(1-‖v‖) = 0 at hcomp
  have hnorm : ‖(1+s) • v‖ = (1+s)*‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  change ((max ‖(1+s) • v‖ 1)⁻¹ • (1+s) • v, t, max (‖(1+s) • v‖-1) 0) = (v, t, s)
  rw [hnorm]
  rcases mul_eq_zero.mp hcomp with h | h
  · subst h
    simp only [add_zero, one_mul, one_smul]
    rw [max_eq_right hv, inv_one, one_smul, max_eq_right (by linarith)]
  · have hv1 : ‖v‖ = 1 := by linarith
    rw [hv1, mul_one, max_eq_left (by linarith), smul_smul,
      inv_mul_cancel₀ (by linarith : (1+s) ≠ 0), one_smul]
    have : 1+s-1 = s := by ring
    rw [this, max_eq_left hs]

theorem ofFlat_mem {ρ : ℝ} {q : H × ℝ} (h : radSq q ≤ ρ^2) :
    ofFlat q ∈ Geometry.CappedDisk.model H ρ := by
  have hpos : 0 < max ‖q.1‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm : ‖(max ‖q.1‖ 1)⁻¹ • q.1‖ = ‖q.1‖/max ‖q.1‖ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
    ring
  refine ⟨?_, le_max_right _ _, ?_, ?_⟩
  · change ‖(max ‖q.1‖ 1)⁻¹ • q.1‖ ≤ 1
    rw [hnorm]
    exact (div_le_one hpos).mpr (le_max_left _ _)
  · change max (‖q.1‖-1) 0*(1-‖(max ‖q.1‖ 1)⁻¹ • q.1‖) = 0
    rw [hnorm]
    by_cases hw : ‖q.1‖ ≤ 1
    · rw [max_eq_right (by linarith)]
      simp
    · rw [not_le] at hw
      rw [max_eq_left hw.le, div_self (by linarith)]
      simp
  · exact h

theorem radSq_toFlat {ρ : ℝ} {p : H × ℝ × ℝ}
    (hp : p ∈ Geometry.CappedDisk.model H ρ) : radSq (toFlat p) = p.2.1^2+p.2.2^2 := by
  have h := ofFlat_toFlat hp
  have h₂ : max (‖(toFlat p).1‖-1) 0 = p.2.2 := congrArg (fun r => r.2.2) h
  have h₁ : (toFlat p).2 = p.2.1 := rfl
  unfold radSq
  rw [h₂, h₁]

/-! ### The regions in terms of the distance to the patch -/

section Regions
variable {a b : ℝ} {q : H × ℝ}

omit [NormedSpace ℝ H] in
private theorem rim_sq_le (hq : q ∈ known (H := H) a b) :
    (max (‖q.1‖-1) 0)^2 ≤ (a+b)^2-(q.2+b)^2 := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  have hX : 0 ≤ (a+b)^2-(q.2+b)^2 := by nlinarith
  have hs : max (‖q.1‖-1) 0 ≤ Real.sqrt ((a+b)^2-(q.2+b)^2) := by
    apply max_le _ (Real.sqrt_nonneg _)
    unfold ballRad at h₃
    linarith
  calc
    (max (‖q.1‖-1) 0)^2 ≤ (Real.sqrt ((a+b)^2-(q.2+b)^2))^2 :=
      pow_le_pow_left₀ (le_max_right _ _) hs 2
    _ = _ := Real.sq_sqrt hX

omit [NormedSpace ℝ H] in
/-- Every point of the known region is within `a+2b` of the patch. -/
theorem radSq_le_of_mem_known (hb : 0 < b) (hq : q ∈ known (H := H) a b) :
    radSq q ≤ (a+2*b)^2 := by
  have h := rim_sq_le hq
  obtain ⟨h₁, h₂, _⟩ := hq
  unfold radSq
  nlinarith

omit [NormedSpace ℝ H] in
/-- The known region lies in the disk of radius `a+b` about the point at
depth `b` below the rim. -/
theorem rim_small_ball (hq : q ∈ known (H := H) a b) :
    (max (‖q.1‖-1) 0)^2+(q.2+b)^2 ≤ (a+b)^2 := by
  linarith [rim_sq_le hq]

omit [NormedSpace ℝ H] in
/-- Below the top level it lies strictly inside the disk of radius `a+2b`
about the point at depth `2b`. -/
theorem rim_large_ball (hb : 0 < b) (hq : q ∈ known (H := H) a b)
    (hτ : q.2 < a) : (max (‖q.1‖-1) 0)^2+(q.2+2*b)^2 < (a+2*b)^2 := by
  have h := rim_sq_le hq
  nlinarith

omit [NormedSpace ℝ H] in
/-- The closed `a`-neighbourhood of the patch lies in the known region. -/
theorem mem_known_of_radSq_le (ha : 0 < a) (hb : 0 < b) (h : radSq q ≤ a^2) :
    q ∈ known (H := H) a b := by
  unfold radSq at h
  have hs0 : 0 ≤ max (‖q.1‖-1) 0 := le_max_right _ _
  have hτ : q.2^2 ≤ a^2 := by nlinarith
  have hτ' := abs_le_of_sq_le_sq' hτ ha.le
  refine ⟨by linarith [hτ'.1], hτ'.2, ?_⟩
  have hs : max (‖q.1‖-1) 0 ≤ Real.sqrt ((a+b)^2-(q.2+b)^2) := by
    rw [Real.le_sqrt hs0 (by nlinarith [hτ'.1, hτ'.2])]
    nlinarith [hτ'.2]
  unfold ballRad
  linarith [le_max_left (‖q.1‖-1) 0]

omit [NormedSpace ℝ H] in
theorem le_radSq_of_mem_carved (hq : q ∈ carved (H := H) a b) :
    a^2 ≤ radSq q := by
  obtain ⟨_, _, _, h | h⟩ := hq
  · unfold radSq
    nlinarith [sq_nonneg (max (‖q.1‖-1) 0)]
  · unfold radSq
    by_cases hX : 0 ≤ a^2-q.2^2
    · have hs : Real.sqrt (a^2-q.2^2) ≤ max (‖q.1‖-1) 0 := by
        unfold tubeRad at h
        exact le_max_of_le_left (by linarith)
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rw [Real.sq_sqrt hX] at this
      linarith
    · nlinarith [sq_nonneg (max (‖q.1‖-1) 0)]

omit [NormedSpace ℝ H] in
/-- A point of the known region at distance at least `a` from the patch is
carved, unless it is on the open top face. -/
theorem mem_carved_of_le_radSq (hq : q ∈ known (H := H) a b)
    (h : a^2 ≤ radSq q) (htop : ¬(‖q.1‖ < 1 ∧ q.2 = a)) : q ∈ carved (H := H) a b := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  refine ⟨h₁, h₂, h₃, ?_⟩
  by_cases hτ : q.2 ≤ -a
  · exact Or.inl hτ
  right
  rw [not_le] at hτ
  unfold radSq at h
  by_cases hw : 1 ≤ ‖q.1‖
  · rw [max_eq_left (by linarith)] at h
    unfold tubeRad
    have : Real.sqrt (a^2-q.2^2) ≤ ‖q.1‖-1 := by
      rw [Real.sqrt_le_left (by linarith)]
      linarith
    linarith
  · rw [not_le] at hw
    rw [max_eq_right (by linarith)] at h
    have hsq : a^2 ≤ q.2^2 := by nlinarith
    have : a ≤ q.2 := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    exact absurd ⟨hw, le_antisymm h₂ this⟩ htop

omit [NormedSpace ℝ H] in
/-- The slab meets the carved region below the top level only at depth at
least `a`. -/
theorem le_neg_of_mem_carved (hq : q ∈ carved (H := H) a b)
    (hτ : q.2 < a) (hw : ‖q.1‖ ≤ 1) : q.2 ≤ -a := by
  obtain ⟨_, _, _, h | h⟩ := hq
  · exact h
  · have hA : tubeRad a q.2 = 1 := le_antisymm (h.trans hw) one_le_tubeRad
    unfold tubeRad at hA
    have hz : Real.sqrt (a^2-q.2^2) = 0 := by linarith
    have hsq : a^2 ≤ q.2^2 := by linarith [Real.sqrt_eq_zero'.mp hz]
    by_contra hlt
    rw [not_le] at hlt
    nlinarith

omit [NormedSpace ℝ H] in
theorem norm_le_one_of_mem_known_top (ha : 0 < a) (hb : 0 < b)
    (hq : q ∈ known (H := H) a b) (hτ : q.2 = a) : ‖q.1‖ ≤ 1 := by
  have h := hq.2.2
  rwa [ballRad_of_ge ha hb hτ.ge] at h

omit [NormedSpace ℝ H] in
theorem carved_subset_known : carved (H := H) a b ⊆ known a b :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

omit [NormedSpace ℝ H] in
/-- A point of the carved region below the top level and off the closed
neighbourhood of the patch is in the carved interior, and conversely. -/
theorem mem_carvedInterior_iff :
    q ∈ carvedInterior (H := H) a b ↔ q ∈ carved (H := H) a b ∧ q.2 < a ∧ a^2 < radSq q := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨⟨h₁, h₂.le, h₃, h₄.imp le_of_lt le_of_lt⟩, h₂, ?_⟩
    unfold radSq
    rcases h₄ with h | h
    · nlinarith [sq_nonneg (max (‖q.1‖-1) 0)]
    · by_cases hX : 0 ≤ a^2-q.2^2
      · have hs : Real.sqrt (a^2-q.2^2) < max (‖q.1‖-1) 0 := by
          unfold tubeRad at h
          exact lt_max_of_lt_left (by linarith)
        have := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
        rw [Real.sq_sqrt hX] at this
        linarith
      · nlinarith [sq_nonneg (max (‖q.1‖-1) 0)]
  · rintro ⟨⟨h₁, _, h₃, h₄⟩, h₂, hr⟩
    refine ⟨h₁, h₂, h₃, ?_⟩
    by_cases hlt : q.2 < -a
    · exact Or.inl hlt
    right
    rw [not_lt] at hlt
    have hX : 0 ≤ a^2-q.2^2 := by nlinarith
    unfold radSq at hr
    have hA : tubeRad a q.2 ≤ ‖q.1‖ := by
      rcases h₄ with h | h
      · have he : q.2 = -a := le_antisymm h hlt
        rw [tubeRad_of_sq_le (by rw [he]; nlinarith)]
        by_contra hw
        rw [not_le] at hw
        rw [max_eq_right (by linarith), he] at hr
        nlinarith
      · exact h
    refine lt_of_le_of_ne hA ?_
    intro he
    have hs : max (‖q.1‖-1) 0 = Real.sqrt (a^2-q.2^2) := by
      rw [← he]
      unfold tubeRad
      rw [add_sub_cancel_left]
      exact max_eq_left (Real.sqrt_nonneg _)
    rw [hs, Real.sq_sqrt hX] at hr
    linarith

/-- A flat point that is not in the known region and is not above the top
of the slab is fixed by the cap push. -/
theorem capPush_eq_self_of_not_mem (ha : 0 < a) (hb : 0 < b) (hq : q ∉ known (H := H) a b)
    (hslab : ‖q.1‖ ≤ 1 → q.2 ≤ a) : capPush a b q = q := by
  apply capPush_eq_self ha hb
  by_cases h₁ : q.2 ≤ -(a+2*b)
  · exact Or.inl h₁
  right
  by_cases h₂ : q.2 ≤ a
  · by_contra hB
    exact hq ⟨(not_le.mp h₁).le, h₂, (not_le.mp hB).le⟩
  · rw [ballRad_of_ge ha hb (not_le.mp h₂).le]
    by_contra hw
    exact h₂ (hslab (not_le.mp hw).le)

end Regions

end ExtendibilityPaper.SectionSeven.ReadoutCapModel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.continuous_capPush,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.capPush_bijective,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.capPush_mem_carved_iff,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.capPush_mem_carvedInterior_iff,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.capPush_eq_self,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.capPush_eq_self_of_not_mem,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.toFlat_ofFlat,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.ofFlat_toFlat,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.ofFlat_mem,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.radSq_toFlat,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.radSq_le_of_mem_known,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.rim_small_ball,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.rim_large_ball,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.mem_known_of_radSq_le,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.le_radSq_of_mem_carved,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.mem_carved_of_le_radSq,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.le_neg_of_mem_carved,
      ``ExtendibilityPaper.SectionSeven.ReadoutCapModel.mem_carvedInterior_iff] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
