import ExtendibilityPaper.SectionNine.HairpinAttachmentChart
import ExtendibilityPaper.SectionNine.ShorteningBentChart
import ExtendibilityPaper.SectionNine.HairpinBendBuffer

/-! A single physical immersion carries the entire handle between the two
spherical attachment faces. Its axial correction matches both spherical
graphs and has zero derivative on the centerline. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry Metric Set
variable {d : ℕ}

private def shiftGraph (d : ℕ) (x : Ambient d) :=
  (1+graphHeight (‖transverse d x‖^2)) • axis d

def handleChart (d : ℕ) (L r : ℝ) (x : Ambient d) :=
  bendChart d L r x+shiftGraph d x

theorem handleChart_apply (L r : ℝ) (x : Ambient d) :
    handleChart d L r x=core d L r (x 0)+normalFrame (x 0) (transverse d x)+
      (1+graphHeight (‖transverse d x‖^2)) • axis d := rfl

private theorem transverse_smooth : ContDiff ℝ ∞ (transverse d) := by
  unfold transverse plane
  fun_prop

private theorem shift_smooth : ContDiff ℝ ∞ (shiftGraph d) :=
  (contDiff_const.add (graph_smooth.comp ((contDiff_norm_sq ℝ).comp transverse_smooth))).smul contDiff_const

theorem handleChart_smooth (L r : ℝ) : ContDiff ℝ ∞ (handleChart d L r) :=
  (smooth_bendChart d L r).add shift_smooth

private theorem transverse_line (t : ℝ) : transverse d (plane d t 0)=0 := by simp [transverse]

theorem handleChart_axis (L r t : ℝ) : handleChart d L r (plane d t 0)=core d L r t := by
  simp only [handleChart,bendChart,shiftGraph,transverse_line,plane_zero,norm_zero,zero_pow
    (by norm_num : (2:ℕ)≠0),graphHeight_zero,add_neg_cancel,zero_smul,add_zero]
  simp [Hairpin.normalFrame,rotatePlane,plane]

private theorem shift_deriv_axis (t : ℝ) : fderiv ℝ (shiftGraph d) (plane d t 0)=0 := by
  let z := plane d t 0
  have h := (hasStrictFDerivAt_norm_sq (transverse d z)).hasFDerivAt.comp z
    ((transverse_smooth (d:=d)).differentiable (by simp) z).hasFDerivAt
  rw [show transverse d z=0 from transverse_line t] at h
  have h0 : HasFDerivAt (fun x => ‖transverse d x‖^2) (0 : Ambient d →L[ℝ] ℝ) z := by simpa [Function.comp_def] using h
  have hg := ((graph_smooth.differentiable (by simp) (‖transverse d z‖^2)).hasFDerivAt.comp z h0)
  have hg0 : HasFDerivAt (fun x => graphHeight (‖transverse d x‖^2)) (0 : Ambient d →L[ℝ] ℝ) z := by simpa [Function.comp_def] using hg
  have hlast := (hg0.const_add 1).smul_const (axis d)
  change fderiv ℝ (fun y : Ambient d => (1+graphHeight (‖transverse d y‖^2)) • axis d) z=0
  simpa using hlast.fderiv

theorem handleChart_regular_axis (L : ℝ) {r : ℝ} (hr : 0<r) (t : ℝ) :
    Function.Injective (fderiv ℝ (handleChart d L r) (plane d t 0)) := by
  rw [show handleChart d L r=bendChart d L r+shiftGraph d from rfl,
    fderiv_add ((smooth_bendChart d L r).differentiable (by simp) _)
      (shift_smooth.differentiable (by simp) _),shift_deriv_axis,add_zero]
  exact bendChart_regular_axis L hr t

/-- One positive width works on the full finite handle, simultaneously for
global injectivity, immersion regularity and a prescribed physical buffer. -/
theorem exists_embedded_handle (L : ℝ) {r : ℝ} (hr : 0<r) (a b : ℝ)
    {η : ℝ} (hη : 0<η) :
    ∃ w>0, let D := {x : Ambient d | x 0 ∈ Icc a b ∧ ‖transverse d x‖≤w}
           InjOn (handleChart d L r) D ∧ ∀ x∈D,
             Function.Injective (fderiv ℝ (handleChart d L r) x) ∧
             dist (handleChart d L r x) (core d L r (x 0)) < η := by
  let f := handleChart d L r
  let K := (fun t : ℝ => plane d t 0) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image (by unfold plane; fun_prop)
  have hf := handleChart_smooth (d:=d) L r
  have hi : InjOn f K := by
    rintro _ ⟨s,_,rfl⟩ _ ⟨t,_,rfl⟩ h
    simp only [f,handleChart_axis] at h
    rw [core_injective d L hr h]
  obtain ⟨U,hU,hKU,hUi⟩ := hi.exists_isOpen_superset hK (fun _ _ => hf.continuous.continuousAt) (by
    rintro _ ⟨t,_,rfl⟩
    let x := plane d t 0
    let B := fderiv ℝ f x
    let e := (B.toLinearMap.linearEquivOfInjective (handleChart_regular_axis L hr t) rfl).toContinuousLinearEquiv
    have hdiff : HasStrictFDerivAt f e.toContinuousLinearMap x := hf.contDiffAt.hasStrictFDerivAt (by simp)
    let g := hdiff.toOpenPartialHomeomorph f
    exact ⟨g.source,g.open_source.mem_nhds hdiff.mem_toOpenPartialHomeomorph_source,g.injOn⟩)
  let V := {x : Ambient d | Function.Injective (fderiv ℝ f x)} ∩
    {x | dist (f x) (core d L r (x 0)) < η}
  have hV : IsOpen V := (ContinuousLinearMap.isOpen_injective.preimage (hf.continuous_fderiv (by simp))).inter
    (isOpen_lt (hf.continuous.dist ((core_smooth d L r).continuous.comp (by fun_prop))) continuous_const)
  have hKV : K⊆V := by
    rintro _ ⟨t,_,rfl⟩
    exact ⟨handleChart_regular_axis L hr t,by simpa [f,handleChart_axis] using hη⟩
  obtain ⟨w,hw,hinc⟩ := hK.exists_cthickening_subset_open (hU.inter hV) (subset_inter hKU hKV)
  have hsub : {x : Ambient d | x 0∈Icc a b ∧ ‖transverse d x‖≤w}⊆U∩V := by
    intro x hx
    exact hinc (mem_cthickening_of_dist_le _ _ _ _ ⟨_,hx.1,rfl⟩ (by simpa [dist_eq_norm,transverse] using hx.2))
  exact ⟨w,hw,hUi.mono (hsub.trans inter_subset_left),fun _ hx => (hsub hx).2⟩

end ExtendibilityPaper.SectionNine.HairpinJoin
