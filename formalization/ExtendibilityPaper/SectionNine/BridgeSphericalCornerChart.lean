import ExtendibilityPaper.SectionNine.BridgeCompactRimRescaling
import ExtendibilityPaper.SectionNine.BridgeTransverseRoundingChangeReference
import ExtendibilityPaper.SectionNine.BridgeCapLocalRoundingSupport

/-! The explicit corner chart of the capped handle along both spherical rims.

The base is the disjoint union of two copies of the unit sphere of
`Ambient (n+1)`, one for each rim. The two normal coordinates of a point
`q` near a rim are

  `wallFun q / (scale * gapSlope (|q.1| - 3))` and
  `capFun q / (scale * gapSlope (|q.1| - 3))`,

the standard pair of defining functions divided by a common positive
factor. The factor is chosen so that the chart has a closed formula: the
difference `wallFun - capFun` depends on the height alone and equals
`(|t| - 3) * gapSlope (|t| - 3)` with `gapSlope` a polynomial which is
positive near zero, so the difference of the two normal coordinates is
`(|t| - 3) / scale`. The chart sends the base point `y` and the normal
coordinates `z` to the height `± (3 + scale * (z 0 - z 1))` and the point
of radius `√(radiusSq z)` in the direction `y`.

In this chart the capped handle is exactly the union of the two half
planes `z 0 ≤ 0` and `z 1 ≤ 0`, on the whole disk of radius three. No
regularity of a rounding enters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open _root_.ExtendibilityPaper.Geometry
namespace SphericalCorner

/-! ### The height profile -/

/-- The quotient of `wallFun - capFun` by the height offset `|t| - 3`. -/
def gapSlope (s : ℝ) : ℝ := 4/3 - 7*s/9 - s*(2/3 + s/9)^2

/-- The square of the wall radius at height offset `s`. -/
def wallSq (s : ℝ) : ℝ := (2 - ((3 + s)/3)^2)^2

theorem gap_factor (s : ℝ) : (1 - s^2) - wallSq s = s * gapSlope s := by
  unfold wallSq gapSlope
  ring

theorem gapSlope_bounds {s : ℝ} (h : |s| ≤ 1/10) : 1 ≤ gapSlope s ∧ gapSlope s ≤ 3/2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have b0 : 0 ≤ 2/3 + s/9 := by linarith
  have b1 : 2/3 + s/9 ≤ 25/36 := by linarith
  have hB : (2/3 + s/9)^2 ≤ 1/2 := (pow_le_pow_left₀ b0 b1 2).trans (by norm_num)
  have hA : 0 ≤ (2/3 + s/9)^2 := sq_nonneg _
  unfold gapSlope
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hi) hA,
    mul_nonneg (show 0 ≤ s + 1/10 by linarith) hA,
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hB),
    mul_nonneg (show 0 ≤ s + 1/10 by linarith) (sub_nonneg.mpr hB)]

theorem wallSq_bounds {s : ℝ} (h : |s| ≤ 1/10) : 1/2 ≤ wallSq s := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have b : 3/4 ≤ 2 - ((3 + s)/3)^2 := by nlinarith
  unfold wallSq
  nlinarith

theorem contDiff_gapSlope : ContDiff ℝ ∞ gapSlope := by
  unfold gapSlope
  fun_prop

theorem contDiff_wallSq : ContDiff ℝ ∞ wallSq := by
  unfold wallSq
  fun_prop

/-! ### Normal coordinates -/

/-- The scale of the normal coordinates. -/
def scale : ℝ := 1/100

/-- The height offset `|t| - 3` in normal coordinates. -/
def offset (z : Ambient 2) : ℝ := scale * (z 0 - z 1)

/-- The square of the radius in normal coordinates. -/
def radiusSq (z : Ambient 2) : ℝ := scale * z 0 * gapSlope (offset z) + wallSq (offset z)

theorem abs_coord_le (z : Ambient 2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z i

theorem abs_offset_le {z : Ambient 2} (hz : ‖z‖ < 3) : |offset z| ≤ 6/100 := by
  have h0 := abs_le.mp ((abs_coord_le z 0).trans hz.le)
  have h1 := abs_le.mp ((abs_coord_le z 1).trans hz.le)
  unfold offset scale
  rw [abs_le]
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

theorem abs_offset_le' {z : Ambient 2} (hz : ‖z‖ < 3) : |offset z| ≤ 1/10 :=
  (abs_offset_le hz).trans (by norm_num)

theorem gapSlope_offset_pos {z : Ambient 2} (hz : ‖z‖ < 3) : 0 < gapSlope (offset z) :=
  lt_of_lt_of_le zero_lt_one (gapSlope_bounds (abs_offset_le' hz)).1

theorem radiusSq_pos {z : Ambient 2} (hz : ‖z‖ < 3) : 0 < radiusSq z := by
  have h0 := abs_le.mp ((abs_coord_le z 0).trans hz.le)
  obtain ⟨g1,g2⟩ := gapSlope_bounds (abs_offset_le' hz)
  have w := wallSq_bounds (abs_offset_le' hz)
  unfold radiusSq scale
  nlinarith [mul_nonneg (show 0 ≤ z 0 + 3 by linarith [h0.1]) (show 0 ≤ gapSlope (offset z) by linarith)]

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun z : Ambient 2 => z i) :=
  contDiff_euclidean.mp contDiff_id i

theorem contDiff_offset : ContDiff ℝ ∞ offset :=
  contDiff_const.mul ((contDiff_coord 0).sub (contDiff_coord 1))

theorem contDiff_radiusSq : ContDiff ℝ ∞ radiusSq :=
  ((contDiff_const.mul (contDiff_coord 0)).mul (contDiff_gapSlope.comp contDiff_offset)).add
    (contDiff_wallSq.comp contDiff_offset)

/-! ### The capped handle near the rim heights -/

/-- The wall function in terms of the height offset. -/
theorem wallFun_eq {m : ℕ} (q : ℝ × Ambient m) :
    wallFun q = ‖q.2‖^2 - wallSq (|q.1| - 3) := by
  have sq : (q.1/3)^2 = ((3 + (|q.1| - 3))/3)^2 := by
    rw [show 3 + (|q.1| - 3) = |q.1| by ring,div_pow,div_pow,sq_abs]
  unfold wallFun wallSq
  rw [sq]

/-- The difference of the two defining functions depends on the height
alone, and vanishes to first order exactly at the rim heights. -/
theorem gap_eq {m : ℕ} (q : ℝ × Ambient m) :
    wallFun q - capFun q = (|q.1| - 3) * gapSlope (|q.1| - 3) := by
  rw [← gap_factor,wallFun_eq]
  unfold capFun
  ring

/-- Near the two rim heights the capped handle is the union of the
nonpositive sets of the wall function and the cap function. -/
theorem handleBody_iff_wall_or_cap {m : ℕ} {q : ℝ × Ambient m} (near : abs (|q.1| - 3) < 1/4) :
    q ∈ handleBody m ↔ wallFun q ≤ 0 ∨ capFun q ≤ 0 := by
  obtain ⟨t,x⟩ := q
  change abs (|t| - 3) < 1/4 at near
  obtain ⟨lo,hi⟩ := abs_lt.mp near
  have sq : (t/3)^2 = |t|^2/9 := by rw [div_pow,sq_abs]; norm_num
  rw [handleBody_slice]
  change (if |t| ≤ 3 then ‖x‖ ≤ 2 - (t/3)^2 else (|t| - 3)^2 + ‖x‖^2 ≤ 1) ↔
    ‖x‖^2 - (2 - (t/3)^2)^2 ≤ 0 ∨ ‖x‖^2 - (1 - (|t| - 3)^2) ≤ 0
  rw [sq]
  have a0 := abs_nonneg t
  by_cases h3 : |t| ≤ 3
  · simp only [h3,↓reduceIte]
    have base : 1 ≤ 2 - |t|^2/9 := by nlinarith
    have w : ‖x‖ ≤ 2 - |t|^2/9 ↔ ‖x‖^2 - (2 - |t|^2/9)^2 ≤ 0 := by
      rw [sub_nonpos]
      exact (sq_le_sq₀ (norm_nonneg x) (by linarith)).symm
    rw [w]
    constructor
    · exact Or.inl
    · rintro (h|h)
      · exact h
      · nlinarith [sq_nonneg (|t| - 3)]
  · simp only [h3,↓reduceIte]
    have h3' := not_le.mp h3
    constructor
    · intro h
      exact Or.inr (by linarith)
    · rintro (h|h)
      · have g0 : 0 ≤ 2 - |t|^2/9 := by nlinarith
        have g1 : 2 - |t|^2/9 ≤ 1 - 2*(|t| - 3)/3 := by nlinarith [sq_nonneg (|t| - 3)]
        have g2 : (2 - |t|^2/9)^2 ≤ (1 - 2*(|t| - 3)/3)^2 := pow_le_pow_left₀ g0 g1 2
        nlinarith [mul_pos (sub_pos.mpr h3') (sub_pos.mpr hi)]
      · linarith

/-! ### The base and the two maps -/

variable {n : ℕ}
local notation "E" => Ambient (n+1)
local notation "P" => ℝ × Ambient (n+1)
local notation "D" => Ambient 2
local notation "S" => sphere (0 : Ambient (n+1)) 1
local notation "Y" => sphere (0 : Ambient (n+1)) 1 ⊕ sphere (0 : Ambient (n+1)) 1

/-- The dimension of the ambient space of the rim sphere. The manifold
structure of the sphere is the one of Mathlib for this fact. -/
local instance finrankFact (n : ℕ) : Fact (Module.finrank ℝ (Ambient (n+1)) = n+1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The sign of the height on each of the two rims. -/
def rimSign : Y → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The point of the unit sphere under a base point. -/
def base : Y → S := Sum.elim id id

theorem rimSign_sq (c : Y) : rimSign c * rimSign c = 1 := by
  cases c <;> simp [rimSign]

theorem norm_base (c : Y) : ‖(base c : E)‖ = 1 := norm_eq_of_mem_sphere _

/-- The chart map. -/
def cornerMap (p : Y × D) : P :=
  (rimSign p.1 * (3 + offset p.2), Real.sqrt (radiusSq p.2) • (base p.1 : E))

/-- The normal coordinates of a point: the wall function and the cap
function divided by a common positive factor. -/
def normalCoord (q : P) : D :=
  !₂[wallFun q / (scale * gapSlope (|q.1| - 3)), capFun q / (scale * gapSlope (|q.1| - 3))]

theorem normalCoord_zero (q : P) :
    normalCoord q 0 = wallFun q / (scale * gapSlope (|q.1| - 3)) := by
  simp [normalCoord]

theorem normalCoord_one (q : P) :
    normalCoord q 1 = capFun q / (scale * gapSlope (|q.1| - 3)) := by
  simp [normalCoord]

/-- A point of the sphere, the value of `direction` at the origin. -/
def pole : S := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The radial projection to the unit sphere. -/
def direction (x : E) : S :=
  if h : x = 0 then pole else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem coe_direction {x : E} (h : x ≠ 0) : (direction x : E) = ‖x‖⁻¹ • x := by
  simp only [direction,h,↓reduceDIte]

/-- The copy of the sphere selected by the sign of the height. -/
def side (t : ℝ) (y : S) : Y := if 0 < t then Sum.inl y else Sum.inr y

/-- The inverse chart map. -/
def cornerInv (q : P) : Y × D := (side q.1 (direction q.2), normalCoord q)

theorem abs_fst_cornerMap (c : Y) {z : D} (hz : ‖z‖ < 3) :
    |(cornerMap (c,z)).1| - 3 = offset z := by
  have o := abs_le.mp (abs_offset_le' hz)
  have pos : 0 < 3 + offset z := by linarith [o.1]
  cases c with
  | inl y =>
    change |1 * (3 + offset z)| - 3 = offset z
    rw [one_mul,abs_of_pos pos]
    ring
  | inr y =>
    change |-1 * (3 + offset z)| - 3 = offset z
    rw [neg_one_mul,abs_neg,abs_of_pos pos]
    ring

theorem norm_sq_snd_cornerMap (c : Y) {z : D} (hz : ‖z‖ < 3) :
    ‖(cornerMap (c,z)).2‖^2 = radiusSq z := by
  change ‖Real.sqrt (radiusSq z) • (base c : E)‖^2 = _
  rw [norm_smul,norm_base,mul_one,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (radiusSq_pos hz).le]

/-- The wall function in the chart. -/
theorem wallFun_cornerMap (c : Y) {z : D} (hz : ‖z‖ < 3) :
    wallFun (cornerMap (c,z)) = scale * z 0 * gapSlope (offset z) := by
  rw [wallFun_eq,norm_sq_snd_cornerMap c hz,abs_fst_cornerMap c hz]
  unfold radiusSq
  ring

/-- The cap function in the chart. -/
theorem capFun_cornerMap (c : Y) {z : D} (hz : ‖z‖ < 3) :
    capFun (cornerMap (c,z)) = scale * z 1 * gapSlope (offset z) := by
  have g := gap_eq (cornerMap (c,z))
  rw [wallFun_cornerMap c hz,abs_fst_cornerMap c hz] at g
  have o : offset z = scale * (z 0 - z 1) := rfl
  linear_combination (-1) * g - gapSlope (offset z) * o

theorem normalCoord_cornerMap (c : Y) {z : D} (hz : ‖z‖ < 3) :
    normalCoord (cornerMap (c,z)) = z := by
  have pos := (gapSlope_offset_pos hz).ne'
  have sc : scale ≠ 0 := by norm_num [scale]
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [normalCoord_zero,wallFun_cornerMap c hz,abs_fst_cornerMap c hz]
    field_simp
  · rw [normalCoord_one,capFun_cornerMap c hz,abs_fst_cornerMap c hz]
    field_simp

theorem direction_smul {r : ℝ} (hr : 0 < r) (y : S) : direction (r • (y : E)) = y := by
  have hy : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
  have ne : r • (y : E) ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere y)
  apply Subtype.ext
  rw [coe_direction ne,norm_smul,hy,mul_one,Real.norm_of_nonneg hr.le,smul_smul,
    inv_mul_cancel₀ hr.ne',one_smul]

theorem side_rimSign (c : Y) {r : ℝ} (hr : 0 < r) : side (rimSign c * r) (base c) = c := by
  cases c <;> simp [side,rimSign,base,hr,hr.asymm]

theorem rimSign_side_mul (t : ℝ) (y : S) : rimSign (side t y) * |t| = t := by
  unfold side
  split_ifs with h
  · simp [rimSign,abs_of_pos h]
  · simp [rimSign,abs_of_nonpos (not_lt.mp h)]

theorem base_side (t : ℝ) (y : S) : base (side t y) = y := by
  unfold side
  split_ifs <;> rfl

theorem cornerInv_cornerMap (c : Y) {z : D} (hz : ‖z‖ < 3) :
    cornerInv (cornerMap (c,z)) = (c,z) := by
  have o := abs_le.mp (abs_offset_le' hz)
  have pos : 0 < 3 + offset z := by linarith [o.1]
  have rpos := Real.sqrt_pos.mpr (radiusSq_pos hz)
  refine Prod.ext ?_ (normalCoord_cornerMap c hz)
  change side (rimSign c * (3 + offset z))
    (direction (Real.sqrt (radiusSq z) • (base c : E))) = c
  rw [direction_smul rpos,side_rimSign c pos]

/-- The band of heights and the complement of the axis where the inverse
formula is valid. -/
def rimBand (n : ℕ) : Set (ℝ × Ambient (n+1)) := {q | abs (|q.1| - 3) < 1/10 ∧ q.2 ≠ 0}

theorem isOpen_rimBand : IsOpen (rimBand n) :=
  (isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem rimBand_fst_ne {q : P} (hq : q ∈ rimBand n) : q.1 ≠ 0 := by
  intro h0
  have h := hq.1
  rw [h0] at h
  norm_num at h

theorem gapSlope_pos_of_band {q : P} (h : abs (|q.1| - 3) < 1/10) :
    0 < gapSlope (|q.1| - 3) :=
  lt_of_lt_of_le zero_lt_one (gapSlope_bounds h.le).1

theorem offset_normalCoord {q : P} (h : abs (|q.1| - 3) < 1/10) :
    offset (normalCoord q) = |q.1| - 3 := by
  have pos := (gapSlope_pos_of_band h).ne'
  have sc : scale ≠ 0 := by norm_num [scale]
  have g := gap_eq q
  unfold offset
  rw [normalCoord_zero,normalCoord_one,← sub_div,g]
  field_simp

theorem radiusSq_normalCoord {q : P} (h : abs (|q.1| - 3) < 1/10) :
    radiusSq (normalCoord q) = ‖q.2‖^2 := by
  have pos := (gapSlope_pos_of_band h).ne'
  have sc : scale ≠ 0 := by norm_num [scale]
  unfold radiusSq
  rw [offset_normalCoord h,normalCoord_zero,wallFun_eq]
  field_simp
  ring

theorem cornerMap_cornerInv {q : P} (h : abs (|q.1| - 3) < 1/10) (hx : q.2 ≠ 0) :
    cornerMap (cornerInv q) = q := by
  apply Prod.ext
  · change rimSign (side q.1 (direction q.2)) * (3 + offset (normalCoord q)) = q.1
    rw [offset_normalCoord h,show 3 + (|q.1| - 3) = |q.1| by ring,rimSign_side_mul]
  · change Real.sqrt (radiusSq (normalCoord q)) • (base (side q.1 (direction q.2)) : E) = q.2
    rw [radiusSq_normalCoord h,Real.sqrt_sq (norm_nonneg _),base_side,coe_direction hx,
      smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

/-! ### Smoothness -/

theorem continuous_rimSign : Continuous (rimSign (n:=n)) :=
  continuous_const.sumElim continuous_const

theorem continuous_base : Continuous (base (n:=n)) := continuous_id.sumElim continuous_id

theorem continuous_cornerMap : Continuous (cornerMap (n:=n)) :=
  ((continuous_rimSign.comp continuous_fst).mul
    (continuous_const.add (contDiff_offset.continuous.comp continuous_snd))).prodMk
    ((Real.continuous_sqrt.comp (contDiff_radiusSq.continuous.comp continuous_snd)).smul
      (continuous_subtype_val.comp (continuous_base.comp continuous_fst)))

theorem contMDiff_rimSign : ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (rimSign (n:=n)) :=
  contMDiff_const.sumElim contMDiff_const

theorem contMDiff_base : ContMDiff (𝓡 n) (𝓡 n) ∞ (base (n:=n)) :=
  contMDiff_id.sumElim contMDiff_id

/-- The chart map is smooth on the disk bundle of radius three. -/
theorem contMDiffOn_cornerMap :
    ContMDiffOn ((𝓡 n).prod 𝓘(ℝ,D)) 𝓘(ℝ,P) ∞ (cornerMap (n:=n)) (univ ×ˢ ball 0 3) := by
  let F : ℝ × E × D → P := fun p => (p.1 * (3 + offset p.2.2),Real.sqrt (radiusSq p.2.2) • p.2.1)
  let O : Set (ℝ × E × D) := {p | p.2.2 ∈ ball (0:D) 3}
  have c2 : ContDiff ℝ ∞ (fun p : ℝ × E × D => p.2.2) := contDiff_snd.comp contDiff_snd
  have c1 : ContDiff ℝ ∞ (fun p : ℝ × E × D => p.2.1) := contDiff_fst.comp contDiff_snd
  have hF : ContDiffOn ℝ ∞ F O := by
    refine ContDiffOn.prodMk ?_ ?_
    · exact (contDiff_fst.mul (contDiff_const.add (contDiff_offset.comp c2))).contDiffOn
    · exact ((contDiff_radiusSq.comp c2).contDiffOn.sqrt
        (fun p hp => (radiusSq_pos (mem_ball_zero_iff.mp hp)).ne')).smul c1.contDiffOn
  let G : Y × D → ℝ × E × D := fun p => (rimSign p.1,(base p.1 : E),p.2)
  have hG : ContMDiff ((𝓡 n).prod 𝓘(ℝ,D)) 𝓘(ℝ,ℝ × E × D) ∞ G :=
    (contMDiff_rimSign.comp contMDiff_fst).prodMk_space
      (((contMDiff_coe_sphere.comp contMDiff_base).comp contMDiff_fst).prodMk_space contMDiff_snd)
  exact hF.contMDiffOn.comp hG.contMDiffOn (fun p hp => hp.2)

/-- The radial projection is smooth off the origin. -/
theorem contMDiffAt_direction {x : E} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ,E) (𝓡 n) ∞ (direction (n:=n)) x := by
  let U : TopologicalSpace.Opens E := ⟨{x | x ≠ 0},isOpen_ne⟩
  have smoothOn : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : E => ‖x‖⁻¹ • x) {x | x ≠ 0} :=
    ContDiffOn.contMDiffOn fun x hx =>
      (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).contDiffWithinAt
  have g : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : U => ‖(x : E)‖⁻¹ • (x : E)) :=
    smoothOn.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have mem : ∀ x : U, ‖(x : E)‖⁻¹ • (x : E) ∈ sphere (0 : E) 1 := fun x => by
    rw [← coe_direction x.2]
    exact (direction (x : E)).2
  have r := ContMDiff.codRestrict_sphere (n:=n) g mem
  have eq : (fun x : U => direction (x : E)) = Set.codRestrict _ _ mem := by
    funext x
    apply Subtype.ext
    exact coe_direction x.2
  rw [← eq] at r
  exact (contMDiffAt_subtype_iff (U:=U) (f:=direction) (x:=⟨x,hx⟩)).mp r.contMDiffAt

/-- The normal coordinates are smooth on the band. -/
theorem contDiffOn_normalCoord : ContDiffOn ℝ ∞ (normalCoord (n:=n)) (rimBand n) := by
  rw [contDiffOn_euclidean]
  have den : ContDiffOn ℝ ∞ (fun q : P => scale * gapSlope (|q.1| - 3)) (rimBand n) :=
    fun q hq => (contDiffAt_const.mul (contDiff_gapSlope.contDiffAt.comp q
      (((contDiffAt_abs (rimBand_fst_ne hq)).comp q contDiffAt_fst).sub
        contDiffAt_const))).contDiffWithinAt
  have dne : ∀ q ∈ rimBand n, scale * gapSlope (|q.1| - 3) ≠ 0 := fun q hq =>
    (mul_pos (by norm_num [scale]) (gapSlope_pos_of_band hq.1)).ne'
  have cap : ContDiffOn ℝ ∞ (capFun : P → ℝ) (rimBand n) := fun q hq =>
    (contDiffAt_capFun (rimBand_fst_ne hq)).contDiffWithinAt
  rw [Fin.forall_fin_two]
  exact ⟨(contDiff_wallFun.contDiffOn.div den dne).congr (fun q _ => normalCoord_zero q),
    (cap.div den dne).congr (fun q _ => normalCoord_one q)⟩

/-- The inverse chart map is smooth on the band. -/
theorem contMDiffOn_cornerInv :
    ContMDiffOn 𝓘(ℝ,P) ((𝓡 n).prod 𝓘(ℝ,D)) ∞ (cornerInv (n:=n)) (rimBand n) := by
  refine ContMDiffOn.prodMk ?_ contDiffOn_normalCoord.contMDiffOn
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have dir : ContMDiffAt 𝓘(ℝ,P) (𝓡 n) ∞ (fun q : P => direction q.2) q :=
    (contMDiffAt_direction hq.2).comp q contDiff_snd.contMDiff.contMDiffAt
  rcases lt_or_gt_of_ne (rimBand_fst_ne hq) with neg|pos
  · have ev : (fun q : P => side q.1 (direction q.2)) =ᶠ[𝓝 q]
        fun q => Sum.inr (direction q.2) := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds neg] with p hp
      have hp' : p.1 < 0 := hp
      simp [side,hp'.asymm]
    exact (ContMDiff.inr.contMDiffAt.comp q dir).congr_of_eventuallyEq ev
  · have ev : (fun q : P => side q.1 (direction q.2)) =ᶠ[𝓝 q]
        fun q => Sum.inl (direction q.2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds pos] with p hp
      have hp' : 0 < p.1 := hp
      simp [side,hp']
    exact (ContMDiff.inl.contMDiffAt.comp q dir).congr_of_eventuallyEq ev

/-! ### The chart -/

/-- The corner chart of the capped handle along both rims. The base is the
disjoint union of the two rim spheres and the fibre is the normal plane. -/
def chart (n : ℕ) : OpenPartialHomeomorph
    ((sphere (0 : Ambient (n+1)) 1 ⊕ sphere (0 : Ambient (n+1)) 1) × Ambient 2)
    (ℝ × Ambient (n+1)) where
  toFun := cornerMap
  invFun := cornerInv
  source := univ ×ˢ ball 0 3
  target := rimBand n ∩ normalCoord ⁻¹' ball 0 3
  map_source' := by
    rintro ⟨c,z⟩ ⟨-,hz⟩
    have hz' : ‖z‖ < 3 := mem_ball_zero_iff.mp hz
    refine ⟨⟨?_,?_⟩,?_⟩
    · change abs (|(cornerMap (c,z)).1| - 3) < 1/10
      rw [abs_fst_cornerMap c hz']
      exact (abs_offset_le hz').trans_lt (by norm_num)
    · exact smul_ne_zero (Real.sqrt_pos.mpr (radiusSq_pos hz')).ne'
        (ne_zero_of_mem_unit_sphere _)
    · change normalCoord (cornerMap (c,z)) ∈ ball 0 3
      rw [normalCoord_cornerMap c hz']
      exact hz
  map_target' := fun q hq => ⟨mem_univ _,hq.2⟩
  left_inv' := by
    rintro ⟨c,z⟩ ⟨-,hz⟩
    exact cornerInv_cornerMap c (mem_ball_zero_iff.mp hz)
  right_inv' := fun q hq => cornerMap_cornerInv hq.1.1 hq.1.2
  open_source := isOpen_univ.prod isOpen_ball
  open_target :=
    contDiffOn_normalCoord.continuousOn.isOpen_inter_preimage isOpen_rimBand isOpen_ball
  continuousOn_toFun := continuous_cornerMap.continuousOn
  continuousOn_invFun := contMDiffOn_cornerInv.continuousOn.mono inter_subset_left

@[simp] theorem chart_apply (p : Y × D) : chart n p = cornerMap p := rfl

@[simp] theorem chart_symm_apply (q : P) : (chart n).symm q = cornerInv q := rfl

theorem chart_source : (chart n).source = univ ×ˢ ball (0 : D) 3 := rfl

theorem chart_target : (chart n).target = rimBand n ∩ normalCoord ⁻¹' ball 0 3 := rfl

/-- The chart is smooth, for the manifold structure of the two spheres. -/
theorem contMDiffOn_chart :
    ContMDiffOn ((𝓡 n).prod 𝓘(ℝ,D)) 𝓘(ℝ,P) ∞ (chart n) (chart n).source :=
  contMDiffOn_cornerMap

/-- The inverse of the chart is smooth. -/
theorem contMDiffOn_chart_symm :
    ContMDiffOn 𝓘(ℝ,P) ((𝓡 n).prod 𝓘(ℝ,D)) ∞ (chart n).symm (chart n).target :=
  contMDiffOn_cornerInv.mono inter_subset_left

/-- The source contains the closed disk bundle of radius two. -/
theorem closedBall_subset_source : (univ : Set Y) ×ˢ closedBall (0 : D) 2 ⊆ (chart n).source :=
  prod_mono subset_rfl (closedBall_subset_ball (by norm_num))

/-- The first normal coordinate is the wall function divided by a positive
factor. -/
theorem chart_symm_wall (q : P) :
    ((chart n).symm q).2 0 = wallFun q / (scale * gapSlope (|q.1| - 3)) := normalCoord_zero q

/-- The second normal coordinate is the cap function divided by the same
positive factor. -/
theorem chart_symm_cap (q : P) :
    ((chart n).symm q).2 1 = capFun q / (scale * gapSlope (|q.1| - 3)) := normalCoord_one q

/-- The common factor of the two normal coordinates is positive on the
target. -/
theorem factor_pos {q : P} (hq : q ∈ (chart n).target) :
    0 < scale * gapSlope (|q.1| - 3) :=
  mul_pos (by norm_num [scale]) (gapSlope_pos_of_band hq.1.1)

/-- The zero section is the pair of rims. -/
theorem chart_zero (c : Y) : chart n (c,0) = (rimSign c * 3,(base c : E)) := by
  have o : offset (0 : D) = 0 := by simp [offset]
  have r : radiusSq (0 : D) = 1 := by
    rw [radiusSq,o]
    norm_num [wallSq]
  change (rimSign c * (3 + offset 0),Real.sqrt (radiusSq 0) • (base c : E)) = _
  rw [o,r,Real.sqrt_one,one_smul,add_zero]

/-- The zero section of the chart is exactly the union of the two rims. -/
theorem image_zero_section : chart n '' (univ ×ˢ {0}) = attachingRims (n+1) := by
  ext ⟨t,x⟩
  constructor
  · rintro ⟨⟨c,z⟩,⟨-,hz⟩,eq⟩
    obtain rfl : z = 0 := hz
    rw [chart_zero] at eq
    rw [← eq]
    refine ⟨?_,(base c).2⟩
    cases c <;> simp [rimSign]
  · rintro ⟨ht,hx⟩
    rcases ht with rfl|rfl
    · exact ⟨(Sum.inr ⟨x,hx⟩,0),⟨mem_univ _,rfl⟩,by rw [chart_zero]; simp [rimSign,base]⟩
    · exact ⟨(Sum.inl ⟨x,hx⟩,0),⟨mem_univ _,rfl⟩,by rw [chart_zero]; simp [rimSign,base]⟩

/-- In the chart the capped handle is the union of the two half planes, on
the whole disk of radius three. -/
theorem chart_mem_handleBody (c : Y) {z : D} (hz : ‖z‖ < 3) :
    chart n (c,z) ∈ handleBody (n+1) ↔ z 0 ≤ 0 ∨ z 1 ≤ 0 := by
  have near : abs (|(cornerMap (c,z)).1| - 3) < 1/4 := by
    rw [abs_fst_cornerMap c hz]
    exact (abs_offset_le hz).trans_lt (by norm_num)
  have pos : 0 < scale * gapSlope (offset z) :=
    mul_pos (by norm_num [scale]) (gapSlope_offset_pos hz)
  have e (a : ℝ) : scale * a * gapSlope (offset z) ≤ 0 ↔ a ≤ 0 := by
    rw [show scale * a * gapSlope (offset z) = a * (scale * gapSlope (offset z)) by ring]
    constructor
    · intro h
      by_contra hc
      exact absurd h (not_le.mpr (mul_pos (not_le.mp hc) pos))
    · intro h
      nlinarith [mul_nonneg (neg_nonneg.mpr h) pos.le]
  rw [chart_apply,handleBody_iff_wall_or_cap near,wallFun_cornerMap c hz,capFun_cornerMap c hz,
    e,e]

/-- The capped handle is a cone in every normal disk of radius two. -/
theorem chart_cone (c : Y) {z : D} (hz : ‖z‖ ≤ 2) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    chart n (c,t • z) ∈ handleBody (n+1) ↔ chart n (c,z) ∈ handleBody (n+1) := by
  have hz' : ‖z‖ < 3 := by linarith
  have htz : ‖t • z‖ < 3 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    nlinarith [norm_nonneg z]
  have e (a : ℝ) : t * a ≤ 0 ↔ a ≤ 0 := by
    constructor
    · intro h
      by_contra hc
      exact absurd h (not_le.mpr (mul_pos ht (not_le.mp hc)))
    · intro h
      nlinarith [mul_nonneg ht.le (neg_nonneg.mpr h)]
  rw [chart_mem_handleBody c htz,chart_mem_handleBody c hz']
  simp only [PiLp.smul_apply,smul_eq_mul,e]

/-! ### Explicit windows -/

theorem norm_le_of_coord_sq {z : D} {r : ℝ} (hr : 0 ≤ r) (h : (z 0)^2 + (z 1)^2 ≤ r^2) :
    ‖z‖ ≤ r := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  exact Real.sqrt_le_iff.mpr ⟨hr,h⟩

/-- The unit disk bundle of the chart contains an explicit window at the
two rims. A body which agrees with the capped handle off this window
agrees with it off the unit disk bundle. -/
theorem window_subset_image_unit {q : P} (ht : abs (|q.1| - 3) ≤ 1/1000)
    (hx : abs (‖q.2‖^2 - 1) ≤ 3/1000) : q ∈ chart n '' (univ ×ˢ closedBall (0 : D) 1) := by
  have band : abs (|q.1| - 3) < 1/10 := ht.trans_lt (by norm_num)
  have hx0 : q.2 ≠ 0 := by
    intro h
    rw [h,norm_zero] at hx
    norm_num at hx
  obtain ⟨g1,-⟩ := gapSlope_bounds band.le
  obtain ⟨xlo,xhi⟩ := abs_le.mp hx
  have wall : |wallFun q| ≤ 45/10000 := by
    rw [wallFun_eq]
    obtain ⟨slo,shi⟩ := abs_le.mp ht
    set s := |q.1| - 3
    have id : wallSq s - 1 = (2*s/3 + s^2/9) * ((2*s/3 + s^2/9) - 2) := by
      unfold wallSq
      ring
    have s2 : s^2 ≤ 1/1000000 := by nlinarith
    have s0 := sq_nonneg s
    have ulo : -(7/10000) ≤ 2*s/3 + s^2/9 := by linarith
    have uhi : 2*s/3 + s^2/9 ≤ 7/10000 := by linarith
    have u2 : (2*s/3 + s^2/9)^2 ≤ 49/100000000 := by nlinarith
    have u0 := sq_nonneg (2*s/3 + s^2/9)
    rw [abs_le]
    constructor <;> nlinarith
  have cap : |capFun q| ≤ 31/10000 := by
    obtain ⟨slo,shi⟩ := abs_le.mp ht
    unfold capFun
    have s2 : (|q.1| - 3)^2 ≤ 1/1000000 := by nlinarith
    have s0 := sq_nonneg (|q.1| - 3)
    rw [abs_le]
    constructor <;> linarith
  have fpos : (1:ℝ)/100 ≤ scale * gapSlope (|q.1| - 3) := by
    unfold scale
    linarith
  have coord {a : ℝ} {b : ℝ} (ha : |a| ≤ b/100) (hb : 0 ≤ b) :
      |a / (scale * gapSlope (|q.1| - 3))| ≤ b := by
    rw [abs_div,abs_of_pos (by linarith : 0 < scale * gapSlope (|q.1| - 3)),
      div_le_iff₀ (by linarith)]
    nlinarith
  have a0 : |normalCoord q 0| ≤ 45/100 := by
    rw [normalCoord_zero]
    exact coord (by linarith) (by norm_num)
  have a1 : |normalCoord q 1| ≤ 31/100 := by
    rw [normalCoord_one]
    exact coord (by linarith) (by norm_num)
  have small : ‖normalCoord q‖ ≤ 1 := by
    refine norm_le_of_coord_sq zero_le_one ?_
    have b0 := abs_le.mp a0
    have b1 := abs_le.mp a1
    nlinarith
  exact ⟨cornerInv q,⟨mem_univ _,mem_closedBall_zero_iff.mpr small⟩,cornerMap_cornerInv band hx0⟩

/-- The disk bundle of radius two lies in an explicit window at the two
rims. -/
theorem image_closedBall_two_subset :
    chart n '' (univ ×ˢ closedBall (0 : D) 2) ⊆
      {q : P | abs (|q.1| - 3) ≤ 1/25 ∧ abs (‖q.2‖^2 - 1) ≤ 1/10} := by
  rintro _ ⟨⟨c,z⟩,⟨-,hz⟩,rfl⟩
  have hz2 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.mp hz
  have hz3 : ‖z‖ < 3 := by linarith
  have h0 := abs_le.mp ((abs_coord_le z 0).trans hz2)
  have h1 := abs_le.mp ((abs_coord_le z 1).trans hz2)
  have off : |offset z| ≤ 1/25 := by
    unfold offset scale
    rw [abs_le]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
  obtain ⟨g1,g2⟩ := gapSlope_bounds (abs_offset_le' hz3)
  rw [chart_apply]
  refine ⟨by rw [abs_fst_cornerMap c hz3]; exact off,?_⟩
  rw [norm_sq_snd_cornerMap c hz3]
  unfold radiusSq
  obtain ⟨slo,shi⟩ := abs_le.mp off
  set s := offset z
  have id : wallSq s - 1 = (2*s/3 + s^2/9) * ((2*s/3 + s^2/9) - 2) := by
    unfold wallSq
    ring
  have s2 : s^2 ≤ 16/10000 := by nlinarith
  have s0 := sq_nonneg s
  have ulo : -(27/1000) ≤ 2*s/3 + s^2/9 := by linarith
  have uhi : 2*s/3 + s^2/9 ≤ 27/1000 := by linarith
  have u2 : (2*s/3 + s^2/9)^2 ≤ 729/1000000 := by nlinarith
  have u0 := sq_nonneg (2*s/3 + s^2/9)
  have prod : |z 0 * gapSlope s| ≤ 3 := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < gapSlope s)]
    calc |z 0| * gapSlope s ≤ 2 * (3/2) :=
          mul_le_mul ((abs_coord_le z 0).trans hz2) g2 (by linarith) (by norm_num)
      _ = 3 := by norm_num
  obtain ⟨plo,phi⟩ := abs_le.mp prod
  unfold scale
  rw [abs_le]
  constructor <;> nlinarith

end SphericalCorner
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.contMDiffOn_chart,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.contMDiffOn_chart_symm,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.closedBall_subset_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.image_zero_section,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart_mem_handleBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.chart_cone,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.window_subset_image_unit,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.SphericalCorner.image_closedBall_two_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
