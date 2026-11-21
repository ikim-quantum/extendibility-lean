import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ExtendibilityPaper.Geometry.RegularLevelNormalSides
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface

/-! At depth zero the outward side of a regular physical sheet is excluded
uniformly for nearby feet. This gives the boundary case of the inverse chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff InnerProductSpace Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry

variable {d : ℕ} {f : Ambient d → ℝ} {x : Ambient d}

theorem local_positive_normal_ray (sf : ContDiff ℝ ∞ f) (reg : ∀ z,fderiv ℝ f z≠0) (x : Ambient d) :
    ∃ δ>0, ∀ y∈ball x δ, ∀ t∈Ioo 0 δ, f y<f (y+t • SmoothLevel.normal f y) := by
  have sn : Continuous (SmoothLevel.normal f) := continuous_iff_continuousAt.mpr (fun y => (SmoothLevel.contDiffAt_normal sf (norm_pos_iff.mpr (reg y))).continuousAt)
  let D (p : Ambient d × ℝ) := fderiv ℝ f (p.1+p.2 • SmoothLevel.normal f p.1) (SmoothLevel.normal f p.1)
  have sd := sf.continuous_fderiv (by simp)
  have cD : Continuous D := by unfold D; fun_prop
  have pos : 0<D (x,0) := by simpa only [D,zero_smul,add_zero,SmoothLevel.fderiv_normal (norm_pos_iff.mpr (reg x))] using norm_pos_iff.mpr (reg x)
  obtain ⟨δ,hδ,U⟩ := Metric.mem_nhds_iff.mp (cD.continuousAt.eventually (Ioi_mem_nhds pos))
  refine ⟨δ,hδ,?_⟩
  intro y hy t ht
  let g (v : ℝ) := f (y+v • SmoothLevel.normal f y)
  have deriv (v : ℝ) : HasDerivAt g (D (y,v)) v :=
    (sf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v (by simpa only [one_smul,id_eq] using ((hasDerivAt_id v).smul_const (SmoothLevel.normal f y)).const_add y)
  have mono : StrictMonoOn g (Ioo (-δ) δ) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun v _ => (deriv v).continuousAt.continuousWithinAt) (fun v hv => by
      rw [(deriv v).deriv]
      apply U
      rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
      have iv : v∈Ioo (-δ) δ := interior_subset hv
      exact ⟨hy,iv.1,iv.2⟩)
  have result := mono (show (0:ℝ)∈Ioo (-δ) δ by exact ⟨by linarith,hδ⟩) ⟨by linarith [ht.1],ht.2⟩ ht.1
  simpa only [g,zero_smul,add_zero] using result

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
