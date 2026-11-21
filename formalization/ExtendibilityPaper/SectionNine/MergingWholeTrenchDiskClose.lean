import ExtendibilityPaper.SectionNine.MergingWholeTrenchDiskBody

/-!
# Dependence of the slid defining function on the center height

For center heights `h, h'` in `(0,b]` the slid defining functions differ by
at most `|h'-h|·(2|height| + |h| + |h'|)/b` in value everywhere, and their
differentials differ by at most `72·|h'-h|/(c·b)` on the normal tube of the
sphere. Away from the rims both are the top function and the differentials
agree; near a rim the wall functions differ by an explicit affine function
of the height and the weights of the smooth maximum are Lipschitz.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry Geometry.RoundBall

/-- The smooth maximum is nonexpansive in its second argument. -/
theorem abs_smoothMax_sub_le_right {ε : ℝ} (hε : 0 < ε) (u v v' : ℝ) :
    |smoothMax ε u v' - smoothMax ε u v| ≤ |v' - v| := by
  have hd : ∀ y : ℝ, HasFDerivAt (fun z : ℝ => smoothMax ε u z)
      (smoothMaxWeight ε u y • (0 : ℝ →L[ℝ] ℝ) +
        (1 - smoothMaxWeight ε u y) • ContinuousLinearMap.id ℝ ℝ) y :=
    fun y => hasFDerivAt_smoothMax_comp hε.ne' (hasFDerivAt_const u y) (hasFDerivAt_id y)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (C := 1)
    (fun y _ => (hd y).differentiableAt) (fun y _ => by
      rw [(hd y).fderiv,smul_zero,zero_add,norm_smul,ContinuousLinearMap.norm_id,mul_one,
        Real.norm_eq_abs,abs_le]
      constructor <;> linarith [smoothMaxWeight_nonneg ε u y,smoothMaxWeight_le_one ε u y])
    convex_univ (mem_univ v) (mem_univ v')
  simpa only [Real.norm_eq_abs,one_mul] using h

section Generic
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- Two slid walls differ by an explicit affine function of the height. -/
theorem slideWall_sub (rim : Set (Ambient d)) {b : ℝ} (hb : b ≠ 0) (h h' : ℝ) (x : Ambient d) :
    slideWall F ν tube rim b h' x - slideWall F ν tube rim b h x =
      (h' - h) * (2 * F.signedNormalHeight ν tube x - (h + h'))/b := by
  simp only [slideWall,trenchFunction]
  field_simp
  ring

theorem abs_slideWall_sub_le (rim : Set (Ambient d)) {b : ℝ} (hb : 0 < b) (h h' : ℝ)
    (x : Ambient d) :
    |slideWall F ν tube rim b h' x - slideWall F ν tube rim b h x| ≤
      |h' - h| * (2 * |F.signedNormalHeight ν tube x| + |h| + |h'|)/b := by
  rw [slideWall_sub F ν tube rim hb.ne',abs_div,abs_mul,abs_of_pos hb]
  have hin : |2 * F.signedNormalHeight ν tube x - (h + h')| ≤
      2 * |F.signedNormalHeight ν tube x| + |h| + |h'| := by
    have h₁ := abs_sub (2 * F.signedNormalHeight ν tube x) (h + h')
    have h₂ := abs_add_le h h'
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
    linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hin (abs_nonneg _)) hb.le

theorem abs_slideTrench_sub_le (rim : Set (Ambient d)) {b c : ℝ} (hb : 0 < b) (hc0 : 0 < c)
    (h h' : ℝ) (x : Ambient d) :
    |slideTrench F ν tube rim b c h' x - slideTrench F ν tube rim b c h x| ≤
      |h' - h| * (2 * |F.signedNormalHeight ν tube x| + |h| + |h'|)/b :=
  (abs_smoothMax_sub_le_right (mul_pos hc0 hb) _ _ _).trans
    (abs_slideWall_sub_le F ν tube rim hb h h' x)

end Generic

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

variable {b c : ℝ} (H : TubeData F i ν s b c)
include H

/-- Value closeness of the slid defining functions, everywhere. -/
theorem abs_slideWhole_sub_le (h h' : ℝ) (x : Ambient d) :
    |slideWhole F i ν hs tube b c h' x - slideWhole F i ν hs tube b c h x| ≤
      |h' - h| * (2 * |F.signedNormalHeight outN outTube x| + |h| + |h'|)/b :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (abs_slideTrench_sub_le F outN outTube _ H.hb H.hc0 h h' x)
    (abs_slideTrench_sub_le F outN outTube _ H.hb H.hc0 h h' x))

/-- Differential closeness of the slid rounded functions near their rim. -/
theorem norm_fderiv_slideTrench_sub_le (j : Bool) {h h' : ℝ} (hh : 0 < h) (hhb : h ≤ b)
    (hh' : 0 ≤ h') (hh'b : h' ≤ b) (hb8 : b ≤ s/8) {z : Ambient d}
    (near : infDist z (F.boundaryMap '' rim i j) < 3*b/4) :
    ‖fderiv ℝ (slideTrench F outN outTube (F.boundaryMap '' rim i j) b c h') z -
        fderiv ℝ (slideTrench F outN outTube (F.boundaryMap '' rim i j) b c h) z‖ ≤
      |h' - h| * (72/(c*b)) := by
  have curvOut := F.outwardNormal_curvatureBound ν hs tube H.curv
  have hb := H.hb
  have hc0 := H.hc0
  have hc1 := H.hc1
  have hε : 0 < c*b := mul_pos hc0 hb
  obtain ⟨y,hy,hyd⟩ := (isCompact_rimImage F i j).exists_infDist_eq_dist
    (physical_rim_nonempty F i H.dim j) z
  obtain ⟨p,hp,rfl⟩ := hy
  have hzB : z ∈ closedBall (F.boundaryMap p) (s/2) := by
    rw [mem_closedBall,← hyd]; linarith
  obtain ⟨pt,-,-⟩ := branch_control_on_ball F outN outTube (isCompact_rimImage F i j) (H.reach j)
    curvOut (show 0 < 2*h by linarith) (show 2*h ≤ s/4 by linarith) p ⟨p,hp,rfl⟩
  obtain ⟨hnd,hnnorm,hQd,hQnorm⟩ := pt z hzB
  set Du := fderiv ℝ (F.signedNormalHeight outN outTube) z with hDu
  set DQ := fderiv ℝ (trenchFunction F outN outTube (F.boundaryMap '' rim i j) (2*h)) z with hDQ
  set n := F.signedNormalHeight outN outTube z with hn
  have du : HasFDerivAt (seamTop F outN outTube b) Du z := hnd.hasFDerivAt.sub_const (b/2)
  have dv : HasFDerivAt (slideWall F outN outTube (F.boundaryMap '' rim i j) b h) (b⁻¹ • -DQ) z := by
    have h' := (hQd.hasFDerivAt.const_sub (b^2/16)).const_mul b⁻¹
    have e : slideWall F outN outTube (F.boundaryMap '' rim i j) b h = fun y =>
        b⁻¹ * (b^2/16 - trenchFunction F outN outTube (F.boundaryMap '' rim i j) (2*h) y) := by
      funext y; rw [slideWall,div_eq_inv_mul]
    rw [e]; exact h'
  have dv' : HasFDerivAt (slideWall F outN outTube (F.boundaryMap '' rim i j) b h')
      (b⁻¹ • -DQ + (2*(h'-h)/b) • Du) z := by
    have e : slideWall F outN outTube (F.boundaryMap '' rim i j) b h' = fun y =>
        slideWall F outN outTube (F.boundaryMap '' rim i j) b h y +
          (2*(h'-h)/b) * seamTop F outN outTube b y + (h'-h)*(b-(h+h'))/b := by
      funext y
      have hsub := slideWall_sub F outN outTube (F.boundaryMap '' rim i j) hb.ne' h h' y
      have hrw : (h'-h) * (2 * F.signedNormalHeight outN outTube y - (h+h'))/b =
          (2*(h'-h)/b) * seamTop F outN outTube b y + (h'-h)*(b-(h+h'))/b := by
        rw [seamTop]; field_simp; ring
      linarith
    rw [e]
    exact (dv.add (du.const_mul _)).add_const _
  have df := hasFDerivAt_smoothMax_comp hε.ne' du dv
  have df' := hasFDerivAt_smoothMax_comp hε.ne' du dv'
  have efun (k : ℝ) : slideTrench F outN outTube (F.boundaryMap '' rim i j) b c k = fun y =>
      smoothMax (c*b) (seamTop F outN outTube b y)
        (slideWall F outN outTube (F.boundaryMap '' rim i j) b k y) := rfl
  rw [efun h',efun h,df'.fderiv,df.fderiv]
  set u := seamTop F outN outTube b z with hu
  set v := slideWall F outN outTube (F.boundaryMap '' rim i j) b h z with hv
  set v' := slideWall F outN outTube (F.boundaryMap '' rim i j) b h' z with hv'
  set θ := smoothMaxWeight (c*b) u v with hθ
  set θ' := smoothMaxWeight (c*b) u v' with hθ'
  have hθ'0 : 0 ≤ θ' := smoothMaxWeight_nonneg _ _ _
  have hθ'1 : θ' ≤ 1 := smoothMaxWeight_le_one _ _ _
  have hnabs : |n| ≤ 3*b/4 :=
    (abs_signedNormalHeight_le_infDist F outN outTube (physical_rim_nonempty F i H.dim j)
      (image_subset_range _ _) z).trans near.le
  have hvv : |v' - v| ≤ |h' - h| * (7/2) := by
    refine (abs_slideWall_sub_le F outN outTube _ hb h h' z).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_iff₀ hb,abs_of_pos hh,abs_of_nonneg hh']
    linarith
  have hweight : |θ' - θ| ≤ 14*|h' - h|/(c*b) := by
    have hw := abs_smoothMaxWeight_sub_le hε u v' u v
    rw [sub_self,abs_zero,zero_add] at hw
    refine hw.trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hε]
    linarith
  have hDv : ‖b⁻¹ • -DQ‖ ≤ 7/2 := by
    rw [norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg hb.le,inv_mul_le_iff₀ hb]
    linarith
  have hdiff : ‖Du - b⁻¹ • -DQ‖ ≤ 9/2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hnnorm]; linarith
  have hκ : |(1-θ') * (2*(h'-h)/b)| ≤ 2*|h' - h|/b := by
    rw [abs_mul,abs_div,abs_mul,abs_of_pos hb,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (sub_nonneg.mpr hθ'1)]
    have hnn : 0 ≤ 2*|h' - h|/b := by positivity
    nlinarith
  have split : θ' • Du + (1-θ') • (b⁻¹ • -DQ + (2*(h'-h)/b) • Du) -
      (θ • Du + (1-θ) • b⁻¹ • -DQ) =
      (θ' - θ) • (Du - b⁻¹ • -DQ) + ((1-θ') * (2*(h'-h)/b)) • Du := by module
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hnnorm,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
  have step1 : |θ' - θ| * ‖Du - b⁻¹ • -DQ‖ ≤ 14*|h' - h|/(c*b) * (9/2) :=
    mul_le_mul hweight hdiff (norm_nonneg _) (by positivity)
  have total : (14*|h' - h|/(c*b) * (9/2) + 2*|h' - h|/b) * (c*b) = 63*|h' - h| + 2*c*|h' - h| := by
    field_simp
    ring
  have hfinal : 14*|h' - h|/(c*b) * (9/2) + 2*|h' - h|/b ≤ |h' - h| * (72/(c*b)) := by
    have e : |h' - h| * (72/(c*b)) = (72*|h' - h|)/(c*b) := by ring
    rw [e,le_div_iff₀ hε,total]
    nlinarith [abs_nonneg (h' - h)]
  linarith

/-- Differential closeness of the slid defining functions on the normal tube. -/
theorem norm_fderiv_slideWhole_sub_le {h h' : ℝ} (hbh : b/2 ≤ h) (hhb : h ≤ b)
    (hbh' : b/2 ≤ h') (hh'b : h' ≤ b) (hb8 : b ≤ s/8) (z : Ambient d) :
    ‖fderiv ℝ (slideWhole F i ν hs tube b c h') z - fderiv ℝ (slideWhole F i ν hs tube b c h) z‖ ≤
      |h' - h| * (72/(c*b)) := by
  have hb := H.hb
  rcases near_or_far F i hb z with ⟨j,near⟩ | far
  · rw [(slideWhole_eventuallyEq_near F i ν hs tube H hbh' near).fderiv_eq,
      (slideWhole_eventuallyEq_near F i ν hs tube H hbh near).fderiv_eq]
    exact norm_fderiv_slideTrench_sub_le F i ν hs tube H j (by linarith) hhb (by linarith) hh'b
      hb8 near
  · rw [(slideWhole_eventuallyEq_top F i ν hs tube H hbh' far).fderiv_eq,
      (slideWhole_eventuallyEq_top F i ν hs tube H hbh far).fderiv_eq,sub_self,norm_zero]
    have := H.hc0
    positivity

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.abs_smoothMax_sub_le_right,
      ``ExtendibilityPaper.SectionNine.StandardMerging.abs_slideWhole_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.norm_fderiv_slideTrench_sub_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.norm_fderiv_slideWhole_sub_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
