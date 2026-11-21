import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A signed defining function decreasing in the last coordinate describes
the entire local sublevel by one smooth height. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exists_rim_sublevel_height {f : V × ℝ → ℝ} {x : V}
    (hf : ContDiffAt ℝ ∞ f (x,0)) (hx : f (x,0)=0)
    (hd : HasFDerivAt f (-(ContinuousLinearMap.snd ℝ V ℝ)) (x,0)) :
    ∃ h : V → ℝ, h x=0 ∧ ContDiffAt ℝ ∞ h x ∧ HasFDerivAt (𝕜 := ℝ) h 0 x ∧
      ∀ᶠ z in 𝓝 (x,(0:ℝ)), (f z≤0 ↔ h z.1≤z.2) ∧ (f z=0 ↔ h z.1=z.2) := by
  have D := hd.fderiv
  have inv : (fderiv ℝ f (x,0) ∘L .inr ℝ V ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := -(ContinuousLinearMap.id ℝ ℝ)) <;>
      ext <;> simp [D]
  let h := hf.implicitFunction (by simp) inv
  have h0 : h x=0 := hf.implicitFunction_apply_self (by simp) inv
  have hc : ContDiffAt ℝ ∞ h x := hf.contDiffAt_implicitFunction (by simp) inv
  have horiz : fderiv ℝ f (x,0) ∘L .inl ℝ V ℝ=0 := by ext; simp [D]
  have dh : HasFDerivAt (𝕜 := ℝ) h 0 x := by
    simpa only [horiz,ContinuousLinearMap.comp_zero,neg_zero] using
      (hf.hasStrictFDerivAt_implicitFunction (by simp) inv).hasFDerivAt
  have loc : ∀ᶠ z in 𝓝 (x,(0:ℝ)), DifferentiableAt ℝ f z ∧
      fderiv ℝ f z ((0:V),(1:ℝ)) < 0 := by
    have C : ContinuousAt (fun z => fderiv ℝ f z ((0:V),(1:ℝ))) (x,0) :=
      ((hf.fderiv_right (m:=0) (by simp)).continuousAt).clm_apply continuousAt_const
    have slope : fderiv ℝ f (x,0) ((0:V),1)<0 := by simp [D]
    exact (((hf.of_le (show (1:WithTop ℕ∞)≤∞ by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt (by simp))).and (C.eventually (Iio_mem_nhds slope))
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhds_iff.mp loc
  let J := Ioo (-δ) δ
  have j0 : (0:ℝ)∈J := ⟨by linarith,hδ⟩
  have mono (y : V) (hy : y∈ball x δ) : StrictAntiOn (fun t : ℝ => f (y,t)) J := by
    have der (t : ℝ) (ht : t∈J) : HasDerivAt (fun s : ℝ => f (y,s)) (fderiv ℝ f (y,t) (0,1)) t ∧
        fderiv ℝ f (y,t) (0,1)<0 := by
      have inBall : (y,t)∈ball (x,(0:ℝ)) δ := by
        rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
        exact ⟨hy,ht⟩
      obtain ⟨diff,slope⟩ := near inBall
      exact ⟨diff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t)),slope⟩
    exact strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (der t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).1.deriv ▸ (der t (interior_subset ht)).2)
  have hz : ∀ᶠ y in 𝓝 x, f (y,h y)=0 := by
    simpa only [hx] using hf.eventually_apply_implicitFunction (by simp) inv
  have hj : ∀ᶠ y in 𝓝 x, h y∈J := hc.continuousAt.eventually (h0.symm ▸ isOpen_Ioo.mem_nhds j0)
  have hball : ∀ᶠ y in 𝓝 x, y∈ball x δ := ball_mem_nhds x hδ
  have hy := hball.and (hz.and hj)
  have both := (continuous_fst.tendsto (x,(0:ℝ))).eventually hy
  refine ⟨h,h0,hc,dh,?_⟩
  filter_upwards [both,(continuous_snd.tendsto (x,(0:ℝ))).eventually (isOpen_Ioo.mem_nhds j0)]
    with z hz ht
  have anti := mono z.1 hz.1
  rw [←hz.2.1]
  exact ⟨anti.le_iff_ge ht hz.2.2, ⟨fun e => (anti.injOn ht hz.2.2 e).symm,fun e => congrArg (fun t => f (z.1,t)) e.symm⟩⟩

/-- If the defining function is smooth throughout a neighborhood, the
same height is smooth throughout a neighborhood. Local uniqueness identifies
the implicit functions constructed at the nearby points of its graph. -/
theorem eventually_smooth_rim_height {f : V × ℝ → ℝ} {x : V} {h : V → ℝ}
    (smooth : ∀ᶠ w in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ ∞ f w)
    (hd : HasFDerivAt f (-(ContinuousLinearMap.snd ℝ V ℝ)) (x,0))
    (h0 : h x=0) (hc : ContinuousAt h x)
    (root : ∀ᶠ w in 𝓝 (x,(0:ℝ)), f w=0 ↔ h w.1=w.2) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y := by
  have inv : (fderiv ℝ f (x,0) ∘L .inr ℝ V ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g:= -(ContinuousLinearMap.id ℝ ℝ)) <;>
      ext <;> simp [hd.fderiv]
  have C : ContinuousAt (fun w => fderiv ℝ f w ∘L .inr ℝ V ℝ) (x,0) :=
    ((smooth.self_of_nhds.fderiv_right (m:=0) (by simp)).continuousAt).clm_comp continuousAt_const
  have vertical := C.eventually inv.eventually_nhds
  have lift : Tendsto (fun y => (y,h y)) (𝓝 x) (𝓝 (x,0)) := by
    simpa only [h0,id_eq] using (continuousAt_id.prodMk hc).tendsto
  filter_upwards [lift.eventually smooth,lift.eventually vertical,lift.eventually root.eventually_nhds]
    with y hs hi hr
  have zero : f (y,h y)=0 := hr.self_of_nhds.mpr rfl
  let k := hs.implicitFunction (by simp) hi
  have ky : k y=h y := hs.implicitFunction_apply_self (by simp) hi
  have ks : ContDiffAt ℝ ∞ k y := hs.contDiffAt_implicitFunction (by simp) hi
  have toGraph : Tendsto (fun v => (v,k v)) (𝓝 y) (𝓝 (y,h y)) := by
    simpa only [ky,id_eq] using (continuousAt_id.prodMk ks.continuousAt).tendsto
  apply ks.congr_of_eventuallyEq
  filter_upwards [toGraph.eventually hr, hs.eventually_apply_implicitFunction (by simp) hi] with v iff eq
  exact iff.mp (eq.trans zero)

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.exists_rim_sublevel_height
