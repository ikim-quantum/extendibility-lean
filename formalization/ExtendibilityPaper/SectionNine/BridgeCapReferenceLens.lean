import ExtendibilityPaper.SectionNine.BridgeCapHandleAttachment

/-! Coordinates on a reference filled end with a flat material attaching
face. The interval fibers collapse at the rim, as required for the cap. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "D" => RoundBall.Source m
local notation "B" => RoundBall.Source (m+1)
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => WithLp 2 (ℝ × E)

def height (x : E) : ℝ := (1 - ‖x‖^2) / (1 + ‖x‖^2)
private def transv (x : E) : E := (2 / (1 + ‖x‖^2)) • x

theorem height_nonneg (x : D) : 0 ≤ height x.val := by
  have h := (sq_le_sq₀ (norm_nonneg x.val) zero_le_one).mpr (mem_closedBall_zero_iff.mp x.property)
  exact div_nonneg (by linarith) (by positivity)

@[fun_prop] theorem continuous_height : Continuous (@height m) :=
  (continuous_const.sub (continuous_norm.pow 2)).div (continuous_const.add (continuous_norm.pow 2)) (fun _ => by positivity)

@[fun_prop] private theorem continuous_transv : Continuous (@transv m) := by
  have hn : Continuous (fun x : E => 2 / (1+‖x‖^2)) :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 2)) (fun x => by positivity)
  exact hn.smul continuous_id

private theorem on_circle (x : E) : height x ^ 2 + ‖transv x‖ ^ 2 = 1 := by
  rw [transv,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2 / (1 + ‖x‖^2))]
  unfold height
  field_simp; ring

private def foot (w : E) : E := (1 + Real.sqrt (1 - ‖w‖^2))⁻¹ • w

private theorem foot_transv (x : D) : foot (transv x.val) = x.val := by
  have circle := on_circle x.val
  rw [foot,show 1 - ‖transv x.val‖^2 = height x.val ^ 2 by linarith,
    Real.sqrt_sq (height_nonneg x),transv,smul_smul]
  suffices (1 + height x.val)⁻¹ * (2 / (1 + ‖x.val‖^2)) = 1 by rw [this,one_smul]
  have h : 1 + height x.val = 2 / (1 + ‖x.val‖^2) := by unfold height; field_simp; ring
  rw [h,inv_mul_cancel₀ (by positivity)]

private theorem reconstruct {w : E} (hw : ‖w‖ ≤ 1) :
    ‖foot w‖ ≤ 1 ∧ height (foot w) = Real.sqrt (1 - ‖w‖^2) ∧ transv (foot w) = w := by
  let k := Real.sqrt (1 - ‖w‖^2)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k^2 = 1 - ‖w‖^2 := Real.sq_sqrt (by
    nlinarith [(sq_le_sq₀ (norm_nonneg w) (by norm_num : (0:ℝ)≤1)).mpr hw])
  have den : 0 < 1+k := by linarith
  have normFoot : ‖foot w‖ = ‖w‖ / (1+k) := by
    rw [foot,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr den.le),div_eq_inv_mul]
  have hheight : height (foot w) = k := by
    apply (div_eq_iff (by positivity : 1+‖foot w‖^2 ≠ 0)).mpr
    rw [normFoot]
    field_simp
    nlinarith [hk2,congrArg (fun t : ℝ => k*t) hk2]
  refine ⟨normFoot ▸ (div_le_one den).mpr (by linarith),hheight,?_⟩
  have scale : 2/(1+‖foot w‖^2) = 1+k := by
    rw [←hheight]
    unfold height
    field_simp; ring
  rw [transv,scale,foot,smul_smul,mul_inv_cancel₀ den.ne',one_smul]

abbrev Lens (m : ℕ) := {v : ℝ × RoundBall.Source m // v.1 ∈ Icc 0 (2 * height v.2.val)}

def basePoint (x : D) : Lens m := ⟨(0,x),le_rfl,by linarith [height_nonneg x]⟩

/-- The base disk has its original stereographic coordinates pointwise.
The homeomorphism is asserted up to the rim, where the lens has a corner. -/
theorem reference_cap_lens_faces (pole : S) :
    ∃ H : Lens m ≃ₜ B, (∀ x : D, H (basePoint x) = RoundBall.boundaryInclusion _ (roundFace pole x)) ∧
      ∀ v, ‖(H v).val‖ = 1 ↔ v.val.1 = 0 ∨ v.val.1 = 2 * height v.val.2.val := by
  obtain ⟨F,frame⟩ := reference_cap_frame pole
  let put (v : Lens m) : P := WithLp.toLp 2 (v.val.1-height v.val.2.val,transv v.val.2.val)
  have inside (v : Lens m) : F (put v) ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff,F.norm_map]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖v.val.1-height v.val.2.val‖^2 + ‖transv v.val.2.val‖^2 ≤ 1^2
    rw [Real.norm_eq_abs,sq_abs]
    nlinarith [on_circle v.val.2.val,mul_nonneg v.property.1 (sub_nonneg.mpr v.property.2)]
  let toBall (v : Lens m) : B := ⟨F (put v),inside v⟩
  let coords (y : B) := F.symm y.val
  have bound (y : B) : (coords y).fst^2 + ‖(coords y).snd‖^2 ≤ 1 := by
    have h : ‖coords y‖ ≤ 1 := (F.symm.norm_map y.val).trans_le (mem_closedBall_zero_iff.mp y.property)
    have h' := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h
    rwa [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,one_pow] at h'
  have hw (y : B) : ‖(coords y).snd‖ ≤ 1 := by nlinarith [bound y,sq_nonneg ((coords y).fst),sq_nonneg (‖(coords y).snd‖-1)]
  let x (y : B) : D := ⟨foot (coords y).snd,mem_closedBall_zero_iff.mpr (reconstruct (hw y)).1⟩
  let get (y : B) : Lens m := ⟨((coords y).fst + height (x y).val,x y),by
    have he := (reconstruct (hw y)).2.1
    have hp := height_nonneg (x y)
    have ht : height (x y).val ^ 2 = 1-‖(coords y).snd‖^2 := by
      rw [show (x y).val = foot (coords y).snd from rfl,he,Real.sq_sqrt (by nlinarith [bound y,sq_nonneg (coords y).fst])]
    have hs : |(coords y).fst| ≤ height (x y).val := (sq_le_sq₀ (abs_nonneg _) hp).mp (by
      rw [sq_abs,ht]; linarith [bound y])
    constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]⟩
  have co (v : Lens m) : coords (toBall v) = put v := F.symm_apply_apply _
  have back (v : Lens m) : x (toBall v) = v.val.2 := by
    apply Subtype.ext
    change foot (coords (toBall v)).snd = _
    rw [co]; exact foot_transv _
  have cput : Continuous put := by
    unfold put
    fun_prop
  have ccoords : Continuous coords := F.symm.continuous.comp continuous_subtype_val
  have cfoot : Continuous (@foot m) := by
    unfold foot
    exact ((continuous_const.add ((continuous_const.sub (continuous_norm.pow 2)).sqrt)).inv₀
      (fun w : E => (by positivity : 0 < 1 + Real.sqrt (1 - ‖w‖^2)).ne')).smul continuous_id
  have cx : Continuous x := Continuous.subtype_mk (cfoot.comp ((WithLp.continuous_snd 2 ℝ E).comp ccoords)) _
  refine ⟨{
      toFun := toBall
      invFun := get
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (F.continuous.comp cput).subtype_mk _
      continuous_invFun := ((((WithLp.continuous_fst 2 ℝ E).comp ccoords).add
        (continuous_height.comp (continuous_subtype_val.comp cx))).prodMk cx).subtype_mk _ },?_,?_⟩
  · intro v
    apply Subtype.ext
    change ((coords (toBall v)).fst + height (x (toBall v)).val,x (toBall v)) = _
    rw [back,co]
    exact Prod.ext (sub_add_cancel _ _) rfl
  · intro y
    apply Subtype.ext
    change F (put (get y)) = _
    rw [←F.apply_symm_apply y.val]
    apply congrArg F
    apply (WithLp.equiv 2 (ℝ × E)).injective
    change ((coords y).fst+height (x y).val-height (x y).val,transv (x y).val) = _
    exact Prod.ext (add_sub_cancel_right _ _) (reconstruct (hw y)).2.2
  · intro z
    apply Subtype.ext
    change F (WithLp.toLp 2 (0-height z.val,transv z.val)) = ((chartAt E pole).symm ((2:ℝ) • z.val)).val
    rw [frame,zero_sub,height,←neg_div,neg_sub]
    rfl

  · intro v
    change ‖F (put v)‖ = 1 ↔ _
    rw [F.norm_map]
    have normSq : ‖put v‖^2 = (v.val.1-height v.val.2.val)^2 + ‖transv v.val.2.val‖^2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖v.val.1-height v.val.2.val‖^2 + ‖transv v.val.2.val‖^2 = _
      rw [Real.norm_eq_abs,sq_abs]
    have circle := on_circle v.val.2.val
    constructor
    · intro h
      have hz : v.val.1 * (v.val.1 - 2 * height v.val.2.val) = 0 := by
        rw [h] at normSq
        nlinarith
      exact (mul_eq_zero.mp hz).imp_right sub_eq_zero.mp
    · rintro (h|h)
      all_goals rw [h] at normSq
      all_goals nlinarith [norm_nonneg (put v),sq_nonneg (‖put v‖-1)]

/-- The base disk is parametrized pointwise, including its rim. -/
theorem reference_cap_lens (pole : S) :
    ∃ H : Lens m ≃ₜ B, ∀ x : D, H (basePoint x) = RoundBall.boundaryInclusion _ (roundFace pole x) := by
  obtain ⟨H,base,_⟩ := reference_cap_lens_faces pole
  exact ⟨H,base⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
