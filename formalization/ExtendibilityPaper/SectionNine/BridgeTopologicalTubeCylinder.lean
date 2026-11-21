import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! The topological handle as a round ball with smooth end faces.

The handle is `I × D`, the unit interval times the closed unit ball of `E`.
With `s = 2 t - 1` it is the closed unit ball of `ℝ × E` for the maximum
norm. The radial normalization

  `z ↦ (‖z‖ / euc z) • z`,  `euc (s,x) = √(s² + ‖x‖²)`,

is a homeomorphism of `ℝ × E` which maps the ball of the maximum norm onto
the Euclidean ball `s² + ‖x‖² ≤ 1`. Its restriction `tubeBall` is a
homeomorphism of the handle onto the round ball. It is not differentiable
along the rims `|s| = ‖x‖ = 1`, and nothing is claimed there or on the wall.

On the end `s = σ`, `σ = ±1`, the normalization is the face map

  `faceMap σ x = (σ,x) / √(1 + ‖x‖²)`.

This formula is smooth on all of `E`, so past the rim of the face. It is
injective with injective differential, since `(a,y) ↦ y / (σ a)` is a smooth
left inverse, and its values are on the unit sphere on the side of `σ`.
The image of the closed unit ball is the cap `σ a > 0`, `a² ≥ 1/2`.

A point of the handle is mapped into the face of sign `σ` exactly when it
lies on the end of that sign. So the two faces are disjoint, each end of
the handle is one face, and the interior levels are mapped off both. -/

noncomputable section
open Set Metric Function Topology Filter
open scoped ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TopologicalTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The two gauges -/

/-- The Euclidean gauge of `ℝ × E`. -/
def euc (z : ℝ × E) : ℝ := Real.sqrt (z.1^2 + ‖z.2‖^2)

omit [InnerProductSpace ℝ E] in
theorem euc_nonneg (z : ℝ × E) : 0 ≤ euc z := Real.sqrt_nonneg _

omit [InnerProductSpace ℝ E] in
theorem euc_sq (z : ℝ × E) : euc z^2 = z.1^2 + ‖z.2‖^2 := Real.sq_sqrt (by positivity)

omit [InnerProductSpace ℝ E] in
theorem continuous_euc : Continuous (euc : ℝ × E → ℝ) := by
  unfold euc
  fun_prop

omit [InnerProductSpace ℝ E] in
theorem norm_le_euc (z : ℝ × E) : ‖z‖ ≤ euc z := by
  rw [Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖z.2‖])
  · rw [←abs_norm z.2]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])

omit [InnerProductSpace ℝ E] in
theorem euc_le (z : ℝ × E) : euc z ≤ 2 * ‖z‖ := by
  have a : |z.1| ≤ ‖z‖ := by
    rw [←Real.norm_eq_abs]
    exact norm_fst_le z
  have b : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have a2 : z.1^2 ≤ ‖z‖^2 := by
    rw [←sq_abs z.1]
    exact pow_le_pow_left₀ (abs_nonneg _) a 2
  have b2 : ‖z.2‖^2 ≤ ‖z‖^2 := pow_le_pow_left₀ (norm_nonneg _) b 2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg ‖z‖]⟩

omit [InnerProductSpace ℝ E] in
theorem euc_eq_zero {z : ℝ × E} : euc z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := norm_le_euc z
    rw [h] at this
    exact norm_eq_zero.mp (le_antisymm this (norm_nonneg z))
  · rintro rfl
    simp [euc]

theorem euc_smul (c : ℝ) (z : ℝ × E) : euc (c • z) = |c| * euc z := by
  have e : (c • z).1^2 + ‖(c • z).2‖^2 = c^2 * (z.1^2 + ‖z.2‖^2) := by
    change (c * z.1)^2 + ‖c • z.2‖^2 = _
    rw [norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
    ring
  unfold euc
  rw [e,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs]

/-! ### The radial normalization -/

/-- From the maximum gauge to the Euclidean gauge. -/
def roundMap (z : ℝ × E) : ℝ × E := (‖z‖ / euc z) • z

/-- From the Euclidean gauge to the maximum gauge. -/
def flatMap (w : ℝ × E) : ℝ × E := (euc w / ‖w‖) • w

theorem euc_roundMap (z : ℝ × E) : euc (roundMap z) = ‖z‖ := by
  by_cases h : z = 0
  · subst h
    simp [roundMap,euc]
  · have pos : 0 < euc z := lt_of_le_of_ne (euc_nonneg z) (fun e => h (euc_eq_zero.mp e.symm))
    rw [roundMap,euc_smul,abs_of_nonneg (div_nonneg (norm_nonneg z) pos.le),
      div_mul_cancel₀ _ pos.ne']

theorem norm_flatMap (w : ℝ × E) : ‖flatMap w‖ = euc w := by
  by_cases h : w = 0
  · subst h
    simp [flatMap,euc]
  · have pos : 0 < ‖w‖ := norm_pos_iff.mpr h
    rw [flatMap,norm_smul,Real.norm_of_nonneg (div_nonneg (euc_nonneg w) pos.le),
      div_mul_cancel₀ _ pos.ne']

theorem norm_roundMap (z : ℝ × E) : ‖roundMap z‖ = ‖z‖ / euc z * ‖z‖ := by
  rw [roundMap,norm_smul,Real.norm_of_nonneg (div_nonneg (norm_nonneg z) (euc_nonneg z))]

theorem flatMap_roundMap (z : ℝ × E) : flatMap (roundMap z) = z := by
  by_cases h : z = 0
  · subst h
    simp [flatMap,roundMap]
  · have e : 0 < euc z := lt_of_le_of_ne (euc_nonneg z) (fun e => h (euc_eq_zero.mp e.symm))
    have n : 0 < ‖z‖ := norm_pos_iff.mpr h
    rw [flatMap,euc_roundMap,norm_roundMap,roundMap,smul_smul]
    have one : ‖z‖ / (‖z‖ / euc z * ‖z‖) * (‖z‖ / euc z) = 1 := by
      field_simp
    rw [one,one_smul]

theorem roundMap_flatMap (w : ℝ × E) : roundMap (flatMap w) = w := by
  by_cases h : w = 0
  · subst h
    simp [flatMap,roundMap]
  · have e : 0 < euc w := lt_of_le_of_ne (euc_nonneg w) (fun e => h (euc_eq_zero.mp e.symm))
    have n : 0 < ‖w‖ := norm_pos_iff.mpr h
    rw [roundMap,norm_flatMap,flatMap,euc_smul,
      abs_of_nonneg (div_nonneg e.le n.le),smul_smul]
    have one : euc w / (euc w / ‖w‖ * euc w) * (euc w / ‖w‖) = 1 := by
      field_simp
    rw [one,one_smul]

/-- A bounded quotient of gauges times the identity is continuous. -/
theorem continuous_ratio_smul {a b : ℝ × E → ℝ} (ca : Continuous a) (cb : Continuous b)
    (hb : ∀ z, z ≠ 0 → b z ≠ 0) {K : ℝ} (bound : ∀ z, |a z / b z| ≤ K) :
    Continuous fun z : ℝ × E => (a z / b z) • z := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z = 0
  · subst h
    change Tendsto (fun z : ℝ × E => (a z / b z) • z) (𝓝 0) (𝓝 ((a 0 / b 0) • (0 : ℝ × E)))
    rw [smul_zero]
    apply squeeze_zero_norm (a:=fun z : ℝ × E => K * ‖z‖)
    · intro z
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg z)
    · have c : Continuous fun z : ℝ × E => K * ‖z‖ := by fun_prop
      have t := c.tendsto 0
      rw [norm_zero,mul_zero] at t
      exact t
  · exact (ca.continuousAt.div cb.continuousAt (hb z h)).smul continuousAt_id

theorem continuous_roundMap : Continuous (roundMap : ℝ × E → ℝ × E) :=
  continuous_ratio_smul continuous_norm continuous_euc (fun z h e => h (euc_eq_zero.mp e))
    (K:=1) (fun z => by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg z) (euc_nonneg z))]
      exact div_le_one_of_le₀ (norm_le_euc z) (euc_nonneg z))

theorem continuous_flatMap : Continuous (flatMap : ℝ × E → ℝ × E) :=
  continuous_ratio_smul continuous_euc continuous_norm (fun z h e => h (norm_eq_zero.mp e))
    (K:=2) (fun z => by
      rw [abs_of_nonneg (div_nonneg (euc_nonneg z) (norm_nonneg z))]
      by_cases h : ‖z‖ = 0
      · rw [h,div_zero]
        norm_num
      · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg z) (Ne.symm h))]
        exact euc_le z)

/-- The radial normalization of the whole space. -/
def roundHomeomorph : (ℝ × E) ≃ₜ (ℝ × E) where
  toFun := roundMap
  invFun := flatMap
  left_inv := flatMap_roundMap
  right_inv := roundMap_flatMap
  continuous_toFun := continuous_roundMap
  continuous_invFun := continuous_flatMap

/-! ### The handle -/

/-- The point of the maximum ball over a point of the handle. -/
def tubePoint (p : I × closedBall (0:E) 1) : ℝ × E := (2 * p.1.val - 1,p.2.val)

omit [InnerProductSpace ℝ E] in
theorem norm_tubePoint_le (p : I × closedBall (0:E) 1) : ‖tubePoint p‖ ≤ 1 := by
  rw [Prod.norm_def]
  apply max_le
  · change ‖2 * p.1.val - 1‖ ≤ 1
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [p.1.property.1,p.1.property.2]
  · exact mem_closedBall_zero_iff.mp p.2.property

/-- The round ball of `ℝ × E`. -/
abbrev RoundBody (E : Type*) [NormedAddCommGroup E] : Type _ :=
  {w : ℝ × E // w.1^2 + ‖w.2‖^2 ≤ 1}

theorem roundMap_mem {z : ℝ × E} (hz : ‖z‖ ≤ 1) :
    (roundMap z).1^2 + ‖(roundMap z).2‖^2 ≤ 1 := by
  rw [←euc_sq,euc_roundMap]
  nlinarith [norm_nonneg z]

theorem flatMap_mem {w : ℝ × E} (hw : w.1^2 + ‖w.2‖^2 ≤ 1) : ‖flatMap w‖ ≤ 1 := by
  rw [norm_flatMap]
  have := euc_sq w
  nlinarith [euc_nonneg w]

/-- The handle is homeomorphic to the round ball by the radial
normalization. -/
def tubeBall : (I × closedBall (0:E) 1) ≃ₜ RoundBody E where
  toFun p := ⟨roundMap (tubePoint p),roundMap_mem (norm_tubePoint_le p)⟩
  invFun w :=
    (⟨((flatMap w.val).1 + 1)/2,by
        have := (norm_fst_le (flatMap w.val)).trans (flatMap_mem w.property)
        rw [Real.norm_eq_abs,abs_le] at this
        constructor <;> linarith [this.1,this.2]⟩,
      ⟨(flatMap w.val).2,mem_closedBall_zero_iff.mpr
        ((norm_snd_le (flatMap w.val)).trans (flatMap_mem w.property))⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change ((flatMap (roundMap (tubePoint p))).1 + 1)/2 = p.1.val
      rw [flatMap_roundMap]
      change (2 * p.1.val - 1 + 1)/2 = p.1.val
      ring
    · apply Subtype.ext
      change (flatMap (roundMap (tubePoint p))).2 = p.2.val
      rw [flatMap_roundMap]
      rfl
  right_inv w := by
    apply Subtype.ext
    change roundMap (2 * (((flatMap w.val).1 + 1)/2) - 1,(flatMap w.val).2) = w.val
    rw [show 2 * (((flatMap w.val).1 + 1)/2) - 1 = (flatMap w.val).1 by ring]
    exact roundMap_flatMap w.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_roundMap.comp
    unfold tubePoint
    fun_prop
  continuous_invFun := by
    have c : Continuous fun w : RoundBody E => flatMap w.val :=
      continuous_flatMap.comp continuous_subtype_val
    exact (Continuous.subtype_mk (((continuous_fst.comp c).add continuous_const).div_const 2) _).prodMk
      (Continuous.subtype_mk (continuous_snd.comp c) _)

theorem tubeBall_val (p : I × closedBall (0:E) 1) :
    (tubeBall p).val = roundMap (tubePoint p) := rfl

/-! ### The end faces -/

/-- The face of sign `sg`, as a map of all of `E`. -/
def faceMap (sg : ℝ) (x : E) : ℝ × E := (Real.sqrt (1 + ‖x‖^2))⁻¹ • (sg,x)

omit [InnerProductSpace ℝ E] in
theorem sqrt_pos (x : E) : 0 < Real.sqrt (1 + ‖x‖^2) := Real.sqrt_pos.mpr (by positivity)

theorem faceMap_fst (sg : ℝ) (x : E) : (faceMap sg x).1 = (Real.sqrt (1 + ‖x‖^2))⁻¹ * sg := rfl

theorem faceMap_snd (sg : ℝ) (x : E) : (faceMap sg x).2 = (Real.sqrt (1 + ‖x‖^2))⁻¹ • x := rfl

/-- The face map is smooth on the whole parameter space. -/
theorem contDiff_faceMap (sg : ℝ) : ContDiff ℝ ∞ (faceMap sg : E → ℝ × E) := by
  have n : ContDiff ℝ ∞ fun x : E => 1 + ‖x‖^2 := contDiff_const.add (contDiff_norm_sq ℝ)
  have r : ContDiff ℝ ∞ fun x : E => Real.sqrt (1 + ‖x‖^2) :=
    n.sqrt (fun x => by positivity)
  exact (r.inv (fun x => (sqrt_pos x).ne')).smul (contDiff_const.prodMk contDiff_id)

/-- The values of the face map are on the unit sphere. -/
theorem faceMap_sphere {sg : ℝ} (hsg : sg^2 = 1) (x : E) :
    (faceMap sg x).1^2 + ‖(faceMap sg x).2‖^2 = 1 := by
  have sq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + ‖x‖^2)
  have pos := sqrt_pos x
  rw [faceMap_fst,faceMap_snd,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),mul_pow,
    mul_pow,hsg,inv_pow,sq]
  field_simp

/-- The face is on the side of its sign. -/
theorem sign_faceMap {sg : ℝ} (hsg : sg^2 = 1) (x : E) :
    sg * (faceMap sg x).1 = (Real.sqrt (1 + ‖x‖^2))⁻¹ := by
  rw [faceMap_fst]
  linear_combination (Real.sqrt (1 + ‖x‖^2))⁻¹ * hsg

theorem sign_faceMap_pos {sg : ℝ} (hsg : sg^2 = 1) (x : E) : 0 < sg * (faceMap sg x).1 := by
  rw [sign_faceMap hsg]
  exact inv_pos.mpr (sqrt_pos x)

/-- The smooth coordinate which reads the face parameter. -/
def faceRead (sg : ℝ) (w : ℝ × E) : E := (sg * w.1)⁻¹ • w.2

theorem faceRead_faceMap {sg : ℝ} (hsg : sg^2 = 1) (x : E) : faceRead sg (faceMap sg x) = x := by
  rw [faceRead,sign_faceMap hsg,faceMap_snd,smul_smul,inv_inv,
    mul_inv_cancel₀ (sqrt_pos x).ne',one_smul]

theorem contDiffAt_faceRead (sg : ℝ) {w : ℝ × E} (hw : sg * w.1 ≠ 0) :
    ContDiffAt ℝ ∞ (faceRead sg : ℝ × E → E) w :=
  ((contDiffAt_const.mul contDiffAt_fst).inv hw).smul contDiffAt_snd

theorem faceMap_injective {sg : ℝ} (hsg : sg^2 = 1) : Injective (faceMap sg : E → ℝ × E) :=
  fun x y h => by rw [←faceRead_faceMap hsg x,h,faceRead_faceMap hsg]

/-- The differential of the face map is injective at every parameter. -/
theorem fderiv_faceMap_injective {sg : ℝ} (hsg : sg^2 = 1) (x : E) :
    Injective (fderiv ℝ (faceMap sg : E → ℝ × E) x) := by
  have dF := ((contDiff_faceMap (E:=E) sg).contDiffAt (x:=x)).differentiableAt (by simp)
  have dR := (contDiffAt_faceRead sg (sign_faceMap_pos hsg x).ne').differentiableAt (by simp)
  have comp := dR.hasFDerivAt.comp x dF.hasFDerivAt
  have idd : HasFDerivAt (faceRead sg ∘ faceMap sg) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => faceRead_faceMap hsg y)
  have eq := comp.unique idd
  have val (a : E) : fderiv ℝ (faceRead sg) (faceMap sg x) (fderiv ℝ (faceMap sg) x a) = a := by
    have := DFunLike.congr_fun eq a
    simpa using this
  intro a b h
  rw [←val a,h,val b]

/-- On the end of sign `sg` the radial normalization is the face map. -/
theorem roundMap_end {sg : ℝ} (hsg : sg^2 = 1) {x : E} (hx : ‖x‖ ≤ 1) :
    roundMap ((sg,x) : ℝ × E) = faceMap sg x := by
  have abs1 : |sg| = 1 := by
    have : |sg|^2 = 1^2 := by rw [sq_abs,hsg]; norm_num
    exact (sq_eq_sq₀ (abs_nonneg sg) (by norm_num)).mp this
  have n : ‖((sg,x) : ℝ × E)‖ = 1 := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs1]
    exact max_eq_left hx
  have e : euc ((sg,x) : ℝ × E) = Real.sqrt (1 + ‖x‖^2) := by
    change Real.sqrt (sg^2 + ‖x‖^2) = _
    rw [hsg]
  rw [roundMap,n,e,one_div]
  rfl

/-- The image of the closed unit ball under the face map: the cap of the
unit sphere on the side of `sg` with `a² ≥ 1/2`. -/
theorem faceMap_image {sg : ℝ} (hsg : sg^2 = 1) :
    (faceMap sg : E → ℝ × E) '' closedBall 0 1 =
      {w | w.1^2 + ‖w.2‖^2 = 1 ∧ 0 < sg * w.1 ∧ 1/2 ≤ w.1^2} := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have nx := mem_closedBall_zero_iff.mp hx
    have sq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + ‖x‖^2)
    have pos := sqrt_pos x
    refine ⟨faceMap_sphere hsg x,sign_faceMap_pos hsg x,?_⟩
    rw [faceMap_fst,mul_pow,hsg,mul_one,inv_pow,sq]
    rw [le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith [norm_nonneg x]
  · rintro w ⟨sphere,side,big⟩
    have a2 : (sg * w.1)^2 = w.1^2 := by rw [mul_pow,hsg,one_mul]
    have n2 : ‖w.2‖^2 = 1 - w.1^2 := by linarith
    have nx : ‖(sg * w.1)⁻¹ • w.2‖^2 = (1 - w.1^2)/w.1^2 := by
      rw [norm_smul,mul_pow,norm_inv,Real.norm_eq_abs,inv_pow,sq_abs,a2,n2]
      field_simp
    have w1 : 0 < w.1^2 := by linarith
    have ne : w.1 ≠ 0 := by
      intro h
      rw [h] at w1
      norm_num at w1
    have root : Real.sqrt (1 + ‖(sg * w.1)⁻¹ • w.2‖^2) = (sg * w.1)⁻¹ := by
      rw [nx,show 1 + (1 - w.1^2)/w.1^2 = ((sg * w.1)⁻¹)^2 by
        rw [inv_pow,a2]
        field_simp
        ring]
      exact Real.sqrt_sq (inv_nonneg.mpr side.le)
    refine ⟨(sg * w.1)⁻¹ • w.2,?_,?_⟩
    · rw [mem_closedBall_zero_iff]
      have le : ‖(sg * w.1)⁻¹ • w.2‖^2 ≤ 1^2 := by
        rw [nx,div_le_iff₀ w1]
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp le
    · rw [faceMap,root,inv_inv]
      apply Prod.ext
      · change sg * w.1 * sg = w.1
        linear_combination w.1 * hsg
      · change (sg * w.1) • (sg * w.1)⁻¹ • w.2 = w.2
        rw [smul_smul,mul_inv_cancel₀ side.ne',one_smul]

/-- The two faces are disjoint, on all of `E`. -/
theorem faceMap_disjoint (x y : E) : faceMap (1:ℝ) x ≠ faceMap (-1:ℝ) y := by
  intro h
  have p := sign_faceMap_pos (sg:=(1:ℝ)) (by norm_num) x
  have q := sign_faceMap_pos (sg:=(-1:ℝ)) (by norm_num) y
  rw [h] at p
  linarith

/-! ### The ends of the handle and the faces -/

/-- The sign of the end with label `i`. -/
def endSign (i : Bool) : ℝ := bif i then 1 else -1

theorem endSign_sq (i : Bool) : endSign i^2 = 1 := by
  cases i <;> norm_num [endSign]

/-- The level of the end with label `i`. -/
def endLevel (i : Bool) : I := bif i then 1 else 0

omit [InnerProductSpace ℝ E] in
theorem tubePoint_end (i : Bool) (x : closedBall (0:E) 1) :
    tubePoint (endLevel i,x) = (endSign i,x.val) := by
  cases i
  · change ((2 * (0:ℝ) - 1,x.val) : ℝ × E) = (-1,x.val)
    norm_num
  · change ((2 * (1:ℝ) - 1,x.val) : ℝ × E) = (1,x.val)
    norm_num

/-- Each end of the handle is mapped by the face map of its sign. -/
theorem tubeBall_end (i : Bool) (x : closedBall (0:E) 1) :
    (tubeBall (endLevel i,x)).val = faceMap (endSign i) x.val := by
  rw [tubeBall_val,tubePoint_end,roundMap_end (endSign_sq i) (mem_closedBall_zero_iff.mp x.property)]

/-- A point of the handle is mapped into the closed face of label `i`
exactly when it is on the end of that label, and then by the face map at
its own parameter. Interior levels are mapped off both faces. -/
theorem tubeBall_mem_face_iff (i : Bool) (p : I × closedBall (0:E) 1) :
    (tubeBall p).val ∈ (faceMap (endSign i) : E → ℝ × E) '' closedBall 0 1 ↔
      p.1 = endLevel i := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have same : tubeBall (endLevel i,⟨y,hy⟩) = tubeBall p :=
      Subtype.ext ((tubeBall_end i ⟨y,hy⟩).trans eq)
    exact (congrArg Prod.fst (tubeBall.injective same)).symm
  · intro h
    refine ⟨p.2.val,p.2.property,?_⟩
    have shape : p = (endLevel i,p.2) := Prod.ext h rfl
    rw [shape]
    exact (tubeBall_end i p.2).symm

/-- The interior levels are mapped off both faces. -/
theorem tubeBall_not_mem_face {p : I × closedBall (0:E) 1} (lo : p.1 ≠ 0) (hi : p.1 ≠ 1)
    (i : Bool) : (tubeBall p).val ∉ (faceMap (endSign i) : E → ℝ × E) '' closedBall 0 1 := by
  rw [tubeBall_mem_face_iff]
  cases i
  · exact lo
  · exact hi

end ExtendibilityPaper.SectionNine.BridgeSpine.TopologicalTube
