import ExtendibilityPaper.SectionNine.ShorteningMaterialCap
import ExtendibilityPaper.SectionNine.ShorteningNormalFrame

/-! The normal-coordinate map of the hairpin is a genuine smooth regular
chart on thin solid tubes, including the axial tips of a material cap. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin
open Set Metric Real Filter Topology
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ}

def bendChart (d : ℕ) (L r : ℝ) (x : Ambient d) : Ambient d :=
  core d L r (x 0) + normalFrame (x 0) (transverse d x)

theorem smooth_bendChart (d : ℕ) (L r : ℝ) : ContDiff ℝ ∞ (bendChart d L r) := by
  apply ContDiff.add
  · exact (core_smooth d L r).comp (by fun_prop)
  · exact smooth_normalFrame.comp (f := fun x : Ambient d => (x 0, transverse d x)) (by unfold transverse plane; fun_prop)

private theorem transverse_axis_line (v t : ℝ) (h : Ambient d) :
    transverse d (plane d v 0 + t • h) = t • transverse d h := by
  unfold transverse
  simp [plane,add_smul,smul_sub,smul_smul]

/-- At the centerline a material velocity decomposes into its tangent and
orthogonal parts, irrespective of the curvature of the bend. -/
theorem bendChart_axis_deriv (L r v : ℝ) (h : Ambient d) :
    fderiv ℝ (bendChart d L r) (plane d v 0) h =
      (h 0) • deriv (core d L r) v + normalFrame v (transverse d h) := by
  let ℓ (t : ℝ) := plane d v 0+t • h
  have hl : HasDerivAt ℓ h 0 := by simpa [ℓ] using (hasDerivAt_id (0:ℝ)).smul_const h |>.const_add (plane d v 0)
  have hF := ((smooth_bendChart d L r).differentiable (by simp) (ℓ 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hpar : HasDerivAt (fun t : ℝ => v+t*h 0) (h 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (h 0)).const_add v
  have hc := ((core_smooth d L r).differentiable (by simp) v).hasDerivAt
  have ht : HasDerivAt (fun t : ℝ => core d L r (v + t*h 0)) ((h 0) • deriv (core d L r) v) 0 := by
    have hc' : HasDerivAt (core d L r) (deriv (core d L r) v) (v+0*h 0) := by simpa using hc
    exact hc'.scomp 0 hpar
  have hs : ContDiff ℝ ∞ (fun t : ℝ => normalFrame (v+t*h 0) (transverse d h)) :=
    smooth_normalFrame.comp (f := fun t : ℝ => (v+t*h 0,transverse d h)) (by fun_prop)
  have hn := (hasDerivAt_id (0:ℝ)).smul ((hs.differentiable (by simp) 0).hasDerivAt)
  have he : bendChart d L r ∘ ℓ = fun t => core d L r (v+t*h 0) +
      t • normalFrame (v+t*h 0) (transverse d h) := by
    funext t
    simp [ℓ,bendChart,transverse_axis_line,normalFrame_smul]
  rw [he] at hF
  have hn' : HasDerivAt (fun t : ℝ => t • normalFrame (v+t*h 0) (transverse d h))
      (normalFrame v (transverse d h)) 0 := by
    convert hn using 1 <;> simp
    funext t
    rfl
  have hsum : HasDerivAt (fun t : ℝ => core d L r (v+t*h 0) +
      t • normalFrame (v+t*h 0) (transverse d h))
      ((h 0) • deriv (core d L r) v + normalFrame v (transverse d h)) 0 := ht.add hn'
  simpa [ℓ] using hF.unique hsum

theorem bendChart_regular_axis (L : ℝ) {r : ℝ} (hr : 0 < r) (v : ℝ) :
    Function.Injective (fderiv ℝ (bendChart d L r) (plane d v 0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro h hh
  rw [bendChart_axis_deriv] at hh
  have hc := core_regular d L hr v
  have hperp : ⟪normalFrame v (transverse d h),deriv (core d L r) v⟫ = 0 := by
    rw [normalFrame_coordinates]
    simp [transverse]
  have he := congrArg (fun z => ⟪z,deriv (core d L r) v⟫) hh
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hperp,add_zero,inner_zero_left] at he
  have hz := (mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  rw [hz,zero_smul,zero_add] at hh
  have ht : transverse d h=0 := norm_eq_zero.mp (by rw [← normalFrame_norm v,hh,norm_zero])
  simpa [transverse,hz,plane] using ht

/-- Compactness supplies a uniform regular width over the entire chosen
material interval. The width scales with the physical dilation of the core. -/
theorem bendChart_uniform_regular (d : ℕ) (a b : ℝ) :
    ∃ s > 0, ∀ x : Ambient d, x 0 ∈ Icc a b → ‖transverse d x‖ ≤ s →
      Function.Injective (fderiv ℝ (bendChart d 0 1) x) := by
  let K := (fun v : ℝ => plane d v 0) '' Icc a b
  have hcomp : IsCompact K := isCompact_Icc.image (by unfold plane; fun_prop)
  let U := {x | Function.Injective (fderiv ℝ (bendChart d 0 1) x)}
  have hu : IsOpen U := ContinuousLinearMap.isOpen_injective.preimage
    ((smooth_bendChart d 0 1).continuous_fderiv (by simp))
  have hsub : K ⊆ U := by
    rintro _ ⟨v,_,rfl⟩
    exact bendChart_regular_axis 0 (by norm_num) v
  obtain ⟨s,hs,hinc⟩ := hcomp.exists_cthickening_subset_open hu hsub
  refine ⟨s,hs,fun x hx ht => hinc ?_⟩
  exact mem_cthickening_of_dist_le _ _ _ _ ⟨_,hx,rfl⟩ (by simpa [dist_eq_norm,transverse] using ht)

end ExtendibilityPaper.SectionNine.Hairpin
