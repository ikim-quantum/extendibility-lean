import ExtendibilityPaper.SectionNine.BridgeFrameOrientedGerm
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Match two attaching disk charts in a common occupied physical cap.
The surrounding cap and exterior remain fixed throughout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An incoming physical attachment chart and a target affine chart
cutting out the same occupied side on a neighborhood can be made exactly
equal on a smaller full material disk, with the cap invariant as a set. -/
theorem match_oriented_port (e : (ℝ × V) ≃ₘ[ℝ] E) (B : E ≃L[ℝ] (ℝ × V)) (he : e 0=0)
    (S O : Set E) (ho : IsOpen O) (h₀ : (0:E)∈O)
    (hcap : ∀ᶠ x in 𝓝 (0:E), x∈S ↔ (B x).1≤0)
    (hport : ∀ᶠ z in 𝓝 (0:ℝ × V), e z∈S ↔ z.1≤0)
    (hdet : 0<LinearMap.det (fderiv ℝ (B.symm ∘ e.symm) 0).toLinearMap) :
    ∃ r>0, ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t∈Icc (0:ℝ) 1, A t '' S=S) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉O, A t x=x) ∧ ∀ z∈closedBall 0 r, A 1 (e z)=B.symm z := by
  let f := e.symm.trans B.symm.toDiffeomorph
  have he' : e.symm 0=0 := e.injective (by simp [he])
  have hf : f 0=0 := by change B.symm (e.symm 0)=0; rw [he',map_zero]
  have hphys : ∀ᶠ x in 𝓝 (0:E), x∈S ↔ (e.symm x).1≤0 := by
    have h' := (show ContinuousAt e.symm (0:E) from e.symm.continuous.continuousAt)
      (show {z | e z∈S ↔ z.1≤0}∈𝓝 (e.symm 0) by rwa [he'])
    filter_upwards [h'] with x hx
    simpa only [mem_preimage,mem_setOf_eq,Diffeomorph.apply_symm_apply] using hx
  have hN := inter_mem (ho.mem_nhds h₀) (hcap.and hphys)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hN
  let U := ball (0:E) r
  have h0U : (0:E)∈U := mem_ball_self hr
  have hside (x : E) (hx : x∈U) : (B (f x)).1≤0 ↔ (B x).1≤0 := by
    have h := hsub hx
    change (B (B.symm (e.symm x))).1≤0 ↔ (B x).1≤0
    rw [B.apply_symm_apply]
    exact h.2.2.symm.trans h.2.1
  let L := f.mfderivToContinuousLinearEquiv (by simp) 0
  have hd : L.toContinuousLinearMap=fderiv ℝ f 0 := by
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f 0=_
    rw [mfderiv_eq_fderiv]
    rfl
  obtain ⟨s,hs,A,hA,hA₀,hAS,hAf,hA₁⟩ := realize_oriented_cap_germ B isOpen_ball h0U
    (fun x hx => (hsub hx).2.1) f.contDiff.contDiffOn hf hside L
    (hd ▸ (f.contDiff.differentiable (by simp) 0).hasFDerivAt)
    (by change 0<LinearMap.det L.toContinuousLinearMap.toLinearMap; rw [hd]; exact hdet)
  have hv : e ⁻¹' ball 0 s∈𝓝 (0:ℝ × V) := e.continuous.continuousAt (by rw [he]; exact ball_mem_nhds _ hs)
  obtain ⟨a,ha,hmem⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨a/2,half_pos ha,A,hA,hA₀,hAS,fun t ht x hx => hAf t ht x (fun h => hx (hsub h).1),?_⟩
  intro z hz
  rw [hA₁ _ (ball_subset_closedBall (hmem (closedBall_subset_ball (half_lt_self ha) hz)))]
  change B.symm (e.symm (e z))=B.symm z
  rw [e.symm_apply_apply]

end ExtendibilityPaper.SectionNine.BridgeFrame
