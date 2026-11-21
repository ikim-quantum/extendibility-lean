import ExtendibilityPaper.SectionNine.BridgeCapPhysicalHandle
import ExtendibilityPaper.Geometry.ConfinedDilation

/-! A smooth disk obtained by rounding the two circular edges of the
physical handle attachment in arbitrarily narrow axial bands. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m

private def middle (t : ℝ) := (2-(t/3)^2)^2 / (16-t^2)
private def endRatio (t : ℝ) := (|t|-2)/(4+|t|)

private theorem middle_bounds {t : ℝ} (ht : |t| ≤ 7/2) : 0 < 2-(t/3)^2 ∧ 0 < 16-t^2 := by
  have h := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 7/2)).mpr ht
  rw [sq_abs] at h
  constructor <;> linarith

private theorem sm_middle {t : ℝ} (ht : |t| ≤ 7/2) : ContDiffAt ℝ ∞ middle t :=
  ((contDiffAt_const.sub ((contDiffAt_id.div_const 3).pow 2)).pow 2).div
    (contDiffAt_const.sub (contDiffAt_id.pow 2)) (middle_bounds ht).2.ne'

private theorem sm_end {t : ℝ} (ht : 2 < |t|) : ContDiffAt ℝ ∞ endRatio t := by
  have nz : t ≠ 0 := fun h => by subst t; norm_num at ht
  have s : ContDiffAt ℝ ∞ abs t := contDiffAt_norm ℝ nz
  exact (s.sub contDiffAt_const).div (contDiffAt_const.add s) (by positivity)

private theorem smooth_scale {δ : ℝ} (hd : 0 < δ) (small : δ ≤ 1/2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < g t) ∧
      (∀ t, |t| ≤ 3-δ → g t = middle t) ∧
      (∀ t, 3+δ ≤ |t| → g t = endRatio t) ∧
      ∀ t, g t ∈ uIcc (middle t) (endRatio t) := by
  let χ : ContDiffBump (0:ℝ) := ⟨3-δ,3+δ,by linarith,by linarith⟩
  let g (t : ℝ) := χ t * middle t + (1-χ t) * endRatio t
  have left (t : ℝ) (ht : |t| ≤ 3-δ) : g t = middle t := by
    have h : t ∈ closedBall (0:ℝ) χ.rIn := mem_closedBall_zero_iff.mpr ht
    simp [g,χ.one_of_mem_closedBall h]
  have right (t : ℝ) (ht : 3+δ ≤ |t|) : g t = endRatio t := by
    have h : χ.rOut ≤ dist t 0 := by simpa only [dist_zero_right,Real.norm_eq_abs] using ht
    simp [g,χ.zero_of_le_dist h]
  have cm {t : ℝ} (h : |t| ≤ 7/2) : 0 < middle t :=
    div_pos (sq_pos_of_pos (middle_bounds h).1) (middle_bounds h).2
  have ce {t : ℝ} (h : 2 < |t|) : 0 < endRatio t := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨g,?_,?_,left,right,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases l : |t| < 3-δ
    · apply (sm_middle (by linarith : |t| ≤ 7/2)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds l] with s hs
      exact left s hs.le
    by_cases r : 3+δ < |t|
    · apply (sm_end (by linarith : 2 < |t|)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds r] with s hs
      exact right s hs.le
    exact (χ.contDiff.contDiffAt.mul (sm_middle (by linarith))).add
      ((contDiffAt_const.sub χ.contDiff.contDiffAt).mul (sm_end (by linarith)))
  · intro t
    by_cases l : |t| ≤ 3-δ
    · rw [left _ l]; exact cm (by linarith)
    by_cases r : 3+δ ≤ |t|
    · rw [right _ r]; exact ce (by linarith)
    have posM := cm (by linarith : |t| ≤ 7/2)
    have posE := ce (by linarith : 2 < |t|)
    by_cases one : χ t = 1
    · simpa [g,one] using posM
    exact add_pos_of_nonneg_of_pos (mul_nonneg χ.nonneg posM.le)
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne χ.le_one one)) posE)
  · intro t
    exact (convex_uIcc (middle t) (endRatio t)) left_mem_uIcc right_mem_uIcc
      χ.nonneg (sub_nonneg.mpr χ.le_one) (by ring)

private theorem mem_image_equiv {X Y : Type*} (e : X ≃ Y) (s : Set X) (y : Y) :
    y ∈ e '' s ↔ e.symm y ∈ s := by
  constructor
  · rintro ⟨x,hx,rfl⟩; simpa using hx
  · intro h; exact ⟨_,h,e.apply_symm_apply _⟩

private def stretch (g : ℝ → ℝ) (sg : ContDiff ℝ ∞ g) (pos : ∀ t, 0 < g t) :
    (ℝ × E) ≃ₘ[ℝ] (ℝ × E) where
  toFun p := (p.1,Real.sqrt (g p.1) • p.2)
  invFun p := (p.1,(Real.sqrt (g p.1))⁻¹ • p.2)
  left_inv p := by ext <;> simp [(Real.sqrt_pos.mpr (pos p.1)).ne']
  right_inv p := by ext <;> simp [(Real.sqrt_pos.mpr (pos p.1)).ne']
  contMDiff_toFun := (contDiff_fst.prodMk
    (((sg.sqrt (fun t => (pos t).ne')).comp contDiff_fst).smul contDiff_snd)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk
    ((((sg.sqrt (fun t => (pos t).ne')).inv (fun t => (Real.sqrt_pos.mpr (pos t)).ne')).comp
      contDiff_fst).smul contDiff_snd)).contMDiff

/-- The rounded body is the image of the Euclidean unit disk under a global
diffeomorphism. It agrees with the actual cap-and-handle union outside the
two seam bands. In the bands its squared radius interpolates between the
analytically continued cap and handle profiles. -/
theorem rounded_handle_disk {δ : ℝ} (hd : 0 < δ) (small : δ ≤ 1/2) :
    ∃ (D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × E)) (g : ℝ → ℝ), ContDiff ℝ ∞ g ∧
      (∀ t, 0 < g t) ∧ (∀ t y, (t,y) ∈ D '' closedBall 0 1 ↔
        ‖y‖^2 ≤ g t * (16-t^2)) ∧
      (∀ t y, (|t| ≤ 3-δ ∨ 3+δ ≤ |t|) → ((t,y) ∈ D '' closedBall 0 1 ↔ (t,y) ∈ handleBody m)) ∧
      ∀ t, 3-δ ≤ |t| → |t| ≤ 3+δ →
        g t * (16-t^2) ∈ uIcc ((2-(t/3)^2)^2) (1-(|t|-3)^2) := by
  obtain ⟨g,sg,pos,left,right,between⟩ := smooth_scale hd small
  let p := RoundBall.boundaryBasepoint (m+1)
  obtain ⟨F,_⟩ := reference_cap_frame p
  let Q := F.symm.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E)
  let A := (ConfinedDilation.frame (0:Ambient (m+1)) 4 (by norm_num)).trans Q.toDiffeomorph
  let D := A.trans (stretch (m:=m) g sg pos)
  have ball (t : ℝ) (y : E) : (t,y) ∈ A '' closedBall 0 1 ↔ t^2+‖y‖^2 ≤ 16 := by
    change (t,y) ∈ A.toEquiv '' _ ↔ _
    rw [mem_image_equiv,mem_closedBall_zero_iff]
    change ‖(4:ℝ)⁻¹ • (F (WithLp.toLp 2 (t,y)) - 0)‖ ≤ 1 ↔ _
    simp only [sub_zero,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4⁻¹),F.norm_map]
    have hn := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (t,y))
    change ‖WithLp.toLp 2 (t,y)‖^2 = ‖t‖^2+‖y‖^2 at hn
    rw [Real.norm_eq_abs,sq_abs] at hn
    constructor <;> intro h
    · have h' : ‖WithLp.toLp 2 (t,y)‖ ≤ 4 := by linarith
      nlinarith [(sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).mpr h']
    · nlinarith [norm_nonneg (WithLp.toLp 2 (t,y)),sq_nonneg (‖WithLp.toLp 2 (t,y)‖-4)]
  have profile (t : ℝ) (y : E) : (t,y) ∈ D '' closedBall 0 1 ↔ ‖y‖^2 ≤ g t*(16-t^2) := by
    change (t,y) ∈ ((stretch g sg pos) ∘ A) '' _ ↔ _
    rw [image_comp]
    change (t,y) ∈ (stretch g sg pos).toEquiv '' _ ↔ _
    rw [mem_image_equiv]
    change (t,(Real.sqrt (g t))⁻¹ • y) ∈ A '' _ ↔ _
    rw [ball,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,Real.sq_sqrt (pos t).le]
    rw [←div_eq_inv_mul,←le_sub_iff_add_le',div_le_iff₀ (pos t)]
    ring_nf
  have cap (t : ℝ) : endRatio t*(16-t^2) = 1-(|t|-3)^2 := by
    unfold endRatio
    field_simp
    nlinarith [sq_abs t,congrArg (fun z : ℝ => |t| * z) (sq_abs t)]
  have mid {t : ℝ} (h : |t| ≤ 7/2) : middle t*(16-t^2) = (2-(t/3)^2)^2 :=
    div_mul_cancel₀ _ (middle_bounds h).2.ne'
  refine ⟨D,g,sg,pos,profile,?_,?_⟩
  · intro t y h
    rw [profile,handleBody_slice]
    rcases h with l|r
    · rw [ite_eq_left (by linarith : |t| ≤ 3),left _ l,mid (by linarith)]
      exact sq_le_sq₀ (norm_nonneg _) (middle_bounds (by linarith : |t| ≤ 7/2)).1.le
    · rw [ite_eq_right (by linarith : ¬ |t| ≤ 3),right _ r,cap]
      constructor <;> intro h <;> linarith
  · intro t _ ht
    have h : |t| ≤ 7/2 := by linarith
    rw [←mid h,←cap]
    rcases mem_uIcc.mp (between t) with ⟨a,b⟩|⟨a,b⟩
    · exact mem_uIcc_of_le (mul_le_mul_of_nonneg_right a (middle_bounds h).2.le)
        (mul_le_mul_of_nonneg_right b (middle_bounds h).2.le)
    · exact mem_uIcc_of_ge (mul_le_mul_of_nonneg_right a (middle_bounds h).2.le)
        (mul_le_mul_of_nonneg_right b (middle_bounds h).2.le)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
