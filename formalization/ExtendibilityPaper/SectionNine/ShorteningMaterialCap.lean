import ExtendibilityPaper.SectionNine.ElongationCaps
import ExtendibilityPaper.Geometry.SmoothDiskAmbientDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A smoothly capped material disk with a prescribed transverse profile on a
closed central interval. The end caps come from a smooth change of coordinates
of the closed Euclidean unit disk, including both axial tips. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Set Metric Real
open scoped Manifold ContDiff
variable {d : ℕ}

private def transverseStretch (k : ℝ → ℝ) (x : Hairpin.Ambient d) : Hairpin.Ambient d :=
  Hairpin.plane d (x 0) 0 + k (x 0) • Hairpin.transverse d x

private theorem transverse_zero (x : Hairpin.Ambient d) : Hairpin.transverse d x 0 = 0 := by
  simp [Hairpin.transverse]

private theorem stretch_axis (k : ℝ → ℝ) (x : Hairpin.Ambient d) :
    transverseStretch k x 0 = x 0 := by
  simp [transverseStretch,transverse_zero]

private theorem stretch_transverse (k : ℝ → ℝ) (x : Hairpin.Ambient d) :
    Hairpin.transverse d (transverseStretch k x) = k (x 0) • Hairpin.transverse d x := by
  unfold Hairpin.transverse
  rw [stretch_axis]
  simp [transverseStretch,Hairpin.transverse]

private theorem undo_stretch {k l : ℝ → ℝ} (h : ∀ t, l t * k t = 1) (x : Hairpin.Ambient d) :
    transverseStretch l (transverseStretch k x) = x := by
  unfold transverseStretch at *
  change Hairpin.plane d (transverseStretch k x 0) 0 +
    l (transverseStretch k x 0) • Hairpin.transverse d (transverseStretch k x) = x
  rw [stretch_axis,stretch_transverse,smul_smul,h,one_smul]
  simp [Hairpin.transverse]

private theorem smooth_stretch {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (transverseStretch (d := d) k) := by
  unfold transverseStretch Hairpin.transverse Hairpin.plane
  fun_prop

private def stretchDiffeomorph (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hpos : ∀ t, 0 < k t) :
    Diffeomorph (𝓡 (d+2)) (𝓡 (d+2)) (Hairpin.Ambient d) (Hairpin.Ambient d) ∞ where
  toFun := transverseStretch k
  invFun := transverseStretch (fun t => (k t)⁻¹)
  left_inv := undo_stretch (fun t => inv_mul_cancel₀ (hpos t).ne')
  right_inv := undo_stretch (fun t => mul_inv_cancel₀ (hpos t).ne')
  contMDiff_toFun := (smooth_stretch hk).contMDiff
  contMDiff_invFun := (smooth_stretch (hk.inv (fun t => (hpos t).ne'))).contMDiff

private def centralBump {a : ℝ} (ha : 0 < a) (ha' : a < 1) : ContDiffBump (0 : ℝ) where
  rIn := a
  rOut := (1+a)/2
  rIn_pos := ha
  rIn_lt_rOut := by linarith

private def cutParameter {a : ℝ} (ha : 0 < a) (ha' : a < 1) (t : ℝ) :=
  centralBump ha ha' t * t

private theorem cutParameter_abs_lt {a : ℝ} (ha : 0 < a) (ha' : a < 1) (t : ℝ) :
    |cutParameter ha ha' t| < 1 := by
  let b := centralBump ha ha'
  by_cases ht : |t| < (1+a)/2
  · change |b t * t| < 1
    rw [abs_mul,abs_of_nonneg b.nonneg]
    nlinarith [mul_le_of_le_one_left (abs_nonneg t) (b.le_one (x:=t))]
  · have hzero := b.zero_of_le_dist (x:=t) (by simpa [b,centralBump,Real.dist_eq] using le_of_not_gt ht)
    change |b t * t| < 1
    simp [hzero]

private def sectionFactor {a : ℝ} (ha : 0 < a) (ha' : a < 1) (R : ℝ → ℝ) (s : ℝ) :=
  R s / √(1-(cutParameter ha ha' s)^2)

private theorem denominator_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1) (s : ℝ) :
    0 < 1-(cutParameter ha ha' s)^2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (cutParameter_abs_lt ha ha' s)
  nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < 1+cutParameter ha ha' s by linarith)]

private theorem factor_smooth {a : ℝ} (ha : 0 < a) (ha' : a < 1) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (sectionFactor ha ha' R) := by
  have ht : ContDiff ℝ ∞ (cutParameter ha ha') := (centralBump ha ha').contDiff.mul contDiff_id
  have hd : ContDiff ℝ ∞ (fun s => 1-(cutParameter ha ha' s)^2) := contDiff_const.sub (ht.pow 2)
  exact hR.div (hd.sqrt (fun t => (denominator_pos ha ha' t).ne'))
    (fun t => (Real.sqrt_pos.2 (denominator_pos ha ha' t)).ne')

/-- A genuine smooth filled disk in material coordinates. -/
def materialCap {a : ℝ} (ha : 0 < a) (ha' : a < 1) {R : ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R) (hpos : ∀ s, 0 < R s) : SmoothDiskEmbedding (d+2) :=
  SmoothDiskEmbedding.ofAmbientDiffeomorph (stretchDiffeomorph (sectionFactor ha ha' R)
    (factor_smooth ha ha' hR) (fun t => div_pos (hpos _) (Real.sqrt_pos.2 (denominator_pos ha ha' t))))

theorem materialCap_section {a : ℝ} (ha : 0 < a) (ha' : a < 1) {R : ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R) (hpos : ∀ s, 0 < R s) (x : Hairpin.Ambient d) (hx : |x 0| ≤ a) :
    x ∈ (materialCap ha ha' hR hpos).image ↔ ‖Hairpin.transverse d x‖ ≤ R (x 0) := by
  let k := sectionFactor ha ha' R
  let e := stretchDiffeomorph (d:=d) k (factor_smooth ha ha' hR)
    (fun t => div_pos (hpos _) (Real.sqrt_pos.2 (denominator_pos ha ha' t)))
  change x ∈ (SmoothDiskEmbedding.ofAmbientDiffeomorph e).image ↔ _
  rw [SmoothDiskEmbedding.ofAmbientDiffeomorph_image]
  change x ∈ e.toEquiv '' closedBall 0 1 ↔ _
  rw [e.toEquiv.image_eq_preimage_symm]
  change ‖transverseStretch (fun u => (k u)⁻¹) x - 0‖ ≤ 1 ↔ _
  rw [sub_zero]
  let y := transverseStretch (fun u => (k u)⁻¹) x
  have hnorm := Hairpin.norm_axial_split d y
  change ‖y‖ ≤ 1 ↔ _
  rw [show y 0 = x 0 from stretch_axis _ _,show Hairpin.transverse d y = _ from stretch_transverse _ _,
    norm_smul,Real.norm_eq_abs] at hnorm
  have hc : cutParameter ha ha' (x 0) = x 0 := by
    unfold cutParameter
    rw [(centralBump ha ha').one_of_mem_closedBall (by simpa [centralBump,Real.dist_eq] using hx),one_mul]
  have hrad := denominator_pos ha ha' (x 0)
  rw [hc] at hrad
  have hs := Real.sq_sqrt hrad.le
  have hR0 := hpos (x 0)
  have hinv : (k (x 0))⁻¹ = √(1-(x 0)^2) / R (x 0) := by simp [k,sectionFactor,hc]
  rw [hinv,abs_of_pos (div_pos (Real.sqrt_pos.2 hrad) hR0)] at hnorm
  have he : (1 - ‖y‖^2) * (R (x 0))^2 =
      (1-(x 0)^2) * ((R (x 0))^2 - ‖Hairpin.transverse d x‖^2) := by
    rw [hnorm]
    field_simp
    nlinarith [hs]
  constructor
  · intro hy
    by_contra! hn
    have hbad := mul_neg_of_pos_of_neg hrad (sub_neg.mpr (by nlinarith [sq_nonneg (‖Hairpin.transverse d x‖-R (x 0))] : R (x 0)^2 < ‖Hairpin.transverse d x‖^2))
    nlinarith [mul_nonneg (show 0 ≤ 1-‖y‖^2 by nlinarith [norm_nonneg y]) (sq_nonneg (R (x 0)))]
  · intro hn
    have hp := mul_nonneg hrad.le (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg (Hairpin.transverse d x)]) hn))
    by_contra! hy
    have hh := mul_neg_of_neg_of_pos (show 1-‖y‖^2 < 0 by nlinarith [sq_nonneg (‖y‖-1)]) (sq_pos_of_pos hR0)
    linarith

/-- Throughout the caps the transverse radius never exceeds the prescribed
profile. In particular both tips stay in the regular normal-coordinate tube. -/
theorem materialCap_enclosed {a : ℝ} (ha : 0 < a) (ha' : a < 1) {R : ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R) (hpos : ∀ s, 0 < R s) {x : Hairpin.Ambient d}
    (hx : x ∈ (materialCap ha ha' hR hpos).image) :
    |x 0| ≤ 1 ∧ ‖Hairpin.transverse d x‖ ≤ R (x 0) := by
  unfold materialCap at hx
  rw [SmoothDiskEmbedding.ofAmbientDiffeomorph_image] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  change |(transverseStretch _ z) 0| ≤ 1 ∧ ‖Hairpin.transverse d (transverseStretch _ z)‖ ≤ R ((transverseStretch _ z) 0)
  rw [stretch_axis,stretch_transverse]
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have hbase := Hairpin.norm_axial_split d z
  have ht : |cutParameter ha ha' (z 0)| ≤ |z 0| := by
    unfold cutParameter
    rw [abs_mul,abs_of_nonneg (centralBump ha ha').nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) (centralBump ha ha').le_one
  have ht' := sq_le_sq.mpr ht
  have hs := Real.sq_sqrt (denominator_pos ha ha' (z 0)).le
  have hlen : ‖Hairpin.transverse d z‖ ≤ √(1-(cutParameter ha ha' (z 0))^2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    nlinarith [sq_le_sq₀ (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 1) |>.mpr hz']
  refine ⟨(PiLp.norm_apply_le z 0).trans hz',?_⟩
  have hd := Real.sqrt_pos.2 (denominator_pos ha ha' (z 0))
  rw [norm_smul,Real.norm_eq_abs,sectionFactor,abs_of_pos (div_pos (hpos _) hd)]
  calc
    _ ≤ (R (z 0) / √(1-(cutParameter ha ha' (z 0))^2)) * √(1-(cutParameter ha ha' (z 0))^2) :=
      mul_le_mul_of_nonneg_left hlen (div_pos (hpos _) hd).le
    _ = _ := div_mul_cancel₀ _ hd.ne'

theorem smooth_materialCap_family {a : ℝ} (ha : 0<a) (ha' : a<1)
    (R : ℝ → ℝ → ℝ) (hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => R z.1 z.2))
    (hR : ∀ e, ContDiff ℝ ∞ (R e)) (hpos : ∀ e s, 0 < R e s) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ × RoundBall.Source (d+2) => (materialCap ha ha' (hR z.1) (hpos z.1)).map z.2) := by
  let g (z : ℝ × Hairpin.Ambient d) := transverseStretch (sectionFactor ha ha' (R z.1)) z.2
  have hfac : ContDiff ℝ ∞ (sectionFactor ha ha' (fun _ => 1)) :=
    factor_smooth ha ha' contDiff_const
  have hg : ContDiff ℝ ∞ g := by
    have he (z : ℝ × Hairpin.Ambient d) : g z =
        Hairpin.plane d (z.2 0) 0 + (R z.1 (z.2 0) * sectionFactor ha ha' (fun _ => 1) (z.2 0)) •
        Hairpin.transverse d z.2 := by simp [g,transverseStretch,sectionFactor,div_eq_mul_inv]
    rw [show g = _ from funext he]
    have hRad := hs.comp (f:=fun z : ℝ × Hairpin.Ambient d => (z.1,z.2 0)) (by fun_prop)
    unfold Hairpin.transverse Hairpin.plane
    fun_prop
  have hcoord : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓘(ℝ,ℝ).prod (𝓡 (d+2))) ∞
      (fun z : ℝ × RoundBall.Source (d+2) => (z.1,z.2.val)) :=
    contMDiff_fst.prodMk ((RoundBall.contMDiff_coe _).comp contMDiff_snd)
  have hgm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 (d+2))) (𝓡 (d+2)) ∞ g := by
    rw [←modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.contMDiff
  apply (hgm.comp hcoord).congr
  intro z
  exact (SmoothDiskEmbedding.ofAmbientDiffeomorph_apply _ _)

end ExtendibilityPaper.SectionNine.Retraction
