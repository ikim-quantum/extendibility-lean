import ExtendibilityPaper.SectionNine.BridgeFrameAffinePorts
import ExtendibilityPaper.SectionNine.BridgeFramePorts

/-! Obtain the affine port data used by the tube homotopy from the
unmodified material chart at the two endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem normalize_tube_ports {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g)
    (h₀ : (materialFrame g 0).IsInvertible) (h₁ : (materialFrame g 1).IsInvertible)
    {F L : Set E} (hd : Disjoint (interior F) L) (hd' : Disjoint (interior L) F)
    (hleft : g (0,0)∈interior F) (hright : g (1,0)∈interior L) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t, H t '' F=F ∧ H t '' L=L) ∧
      Nonempty (AffinePorts (H 1 ∘ g)) := by
  obtain ⟨B,hB⟩ := h₀
  obtain ⟨D,hD⟩ := h₁
  let a : ℝ × V := (1,0)
  let shift (z : ℝ × V) := z+a
  have hshift : ContDiff ℝ ∞ shift := contDiff_id.add contDiff_const
  have hDb : HasFDerivAt g B.toContinuousLinearMap 0 := hB ▸ (hg.differentiable (by simp) _).hasFDerivAt
  have hDd : HasFDerivAt (g ∘ shift) D.toContinuousLinearMap 0 := by
    have h := ((hg.differentiable (by simp) (shift 0)).hasFDerivAt.comp 0
      ((hasFDerivAt_id (𝕜:=ℝ) 0).add_const a))
    simpa [shift,a,hD,materialFrame] using h
  obtain ⟨r,hr,H,hH,hH₀,hfix,hnear,hfar⟩ := straighten_both_ports hg (hg.comp hshift)
    B D hDb hDd hd hd' hleft (by simpa [shift,a] using hright)
  have hl := hnear 0 (mem_ball_self hr)
  have hf := hfar 0 (mem_ball_self hr)
  have h0 : H 1 (g 0)=g 0 := by simpa using hl
  have h1 : H 1 (g a)=g a := by simpa [shift] using hf
  refine ⟨H,hH,hH₀,hfix,⟨⟨r,hr,B,D,?_,?_⟩⟩⟩
  · intro z hz
    simpa [Function.comp_def,h0] using hnear z hz
  · intro z hz
    have hz' : z-a∈ball 0 r := by simpa [mem_ball,dist_eq_norm,a] using hz
    have h := hfar (z-a) hz'
    simpa [Function.comp_def,shift,a] using (show H 1 (g z)=H 1 (g a)+D (z-a) by
      rw [h1]; simpa [shift] using h)

end ExtendibilityPaper.SectionNine.BridgeFrame
