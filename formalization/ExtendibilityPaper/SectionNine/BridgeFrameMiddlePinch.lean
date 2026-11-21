import ExtendibilityPaper.SectionNine.BridgeFrameTrackedFull

/-! Narrow only the middle of a tube. Both material end collars and the
entire marked annuli stay fixed. Each slice is a diffeomorphism in the
material tube coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def midBump (s : ℝ) := (1-weight (1/8) (1/4) s)*weight (3/4) (7/8) s

def midFactor (k t s : ℝ) := 1-(1-k)*leadClock t*midBump s

theorem smooth_midFactor (k : ℝ) : ContDiff ℝ ∞ (uncurry (midFactor k)) := by
  unfold uncurry midFactor midBump weight leadClock
  fun_prop

theorem midFactor_bounds {k : ℝ} (hk : 0<k) (hl : k≤1) (t s : ℝ) : 0 < midFactor k t s ∧ midFactor k t s≤1 := by
  have a : weight (1/8) (1/4) s∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have b : weight (3/4) (7/8) s∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have w : midBump s∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (by linarith [a.2]) b.1,(mul_le_of_le_one_right (by linarith [a.2]) b.2).trans (by linarith [a.1])⟩
  have v : leadClock t∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have l := mul_nonneg (sub_nonneg.mpr hl) v.1
  have h := (mul_le_of_le_one_right l w.2).trans (mul_le_of_le_one_right (sub_nonneg.mpr hl) v.2)
  exact ⟨by unfold midFactor; linarith,sub_le_self _ (mul_nonneg l w.1)⟩

theorem midFactor_near (k t : ℝ) {s : ℝ} (h : s≤1/8) : midFactor k t s=1 := by
  rw [midFactor,midBump,weight_inner (by norm_num : (1:ℝ)/8<1/4) h]; ring
theorem midFactor_far (k t : ℝ) {s : ℝ} (h : 7/8 ≤ s) : midFactor k t s=1 := by
  rw [midFactor,midBump,weight_outer (by norm_num : (3:ℝ)/4<7/8) h]; ring
@[simp] theorem midFactor_zero (k s : ℝ) : midFactor k 0 s=1 := by simp [midFactor]
theorem midFactor_middle {k t s : ℝ} (ht : 1/2≤t) (hs : s∈Icc (1/4:ℝ) (3/4)) : midFactor k t s=k := by
  rw [midFactor,midBump,leadClock,Real.smoothTransition.one_of_one_le (by linarith : 1≤2*t),
    weight_outer (by norm_num : (1:ℝ)/8<1/4) hs.1,weight_inner (by norm_num : (3:ℝ)/4<7/8) hs.2]; ring

def midPinch (k t : ℝ) (z : ℝ × V) := compress (midFactor k t z.1) z

theorem smooth_midPinch (k : ℝ) : ContDiff ℝ ∞ (uncurry (midPinch (V:=V) k)) :=
  smooth_compress.comp (((smooth_midFactor k).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk contDiff_snd)

theorem regular_midPinch {k : ℝ} (hk : 0<k) (hl : k≤1) (t : ℝ) (x : ℝ × V) :
    Injective (fderiv ℝ (midPinch k t) x) := by
  let u (s : ℝ) := midFactor k t s
  have hu : ContDiff ℝ ∞ u := (smooth_midFactor k).comp (contDiff_const.prodMk contDiff_id)
  have hn (z : ℝ × V) : u z.1≠0 := (midFactor_bounds hk hl _ _).1.ne'
  let inv (z : ℝ × V) := compress (u z.1)⁻¹ z
  have hi : ContDiff ℝ ∞ inv := smooth_compress.comp (((hu.comp contDiff_fst).inv hn).prodMk contDiff_id)
  have hs : ContDiff ℝ ∞ (midPinch (V:=V) k t) := (smooth_midPinch k).comp (contDiff_const.prodMk contDiff_id)
  have hid : inv ∘ midPinch k t=id := by
    funext z
    change (z.1,(u z.1)⁻¹ • u z.1 • z.2)=z
    simp [smul_smul,hn]
  have h := fderiv_comp x (hi.differentiable (by simp) _) (hs.differentiable (by simp) _)
  rw [hid,fderiv_id] at h
  intro v w hv
  exact show (ContinuousLinearMap.id ℝ (ℝ × V)) v=(ContinuousLinearMap.id ℝ (ℝ × V)) w from by
    rw [h]; exact congrArg (fderiv ℝ inv _) hv

end ExtendibilityPaper.SectionNine.BridgeFrame
