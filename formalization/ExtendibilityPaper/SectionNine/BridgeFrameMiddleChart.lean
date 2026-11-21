import ExtendibilityPaper.SectionNine.BridgeFramePreparedPorts

/-! A single interior straight chart suffices to separate two compact
filled ends, even if they initially coincide. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def capTranslation (v : E) : E ≃ₘ[ℝ] E where
  toFun x := x+v
  invFun x := x-v
  left_inv _ := by simp
  right_inv _ := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

def conjugateShift (A : E ≃ₘ[ℝ] E) (w : E) := (A.trans (capTranslation w)).trans A.symm

theorem middle_chart {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g) (h : (materialFrame g (1/2)).IsInvertible) :
    ∃ (A : E ≃ₘ[ℝ] E) (B : (ℝ × V) ≃L[ℝ] E) (p : E) (r : ℝ), 0<r ∧
      ∀ z∈ball ((1/2,0) : ℝ × V) r, A (g z)=p+B z := by
  let c : ℝ × V := (1/2,0)
  obtain ⟨B,hB⟩ := h
  let shift (z : ℝ × V) := z+c
  have hs : ContDiff ℝ ∞ shift := contDiff_id.add contDiff_const
  have hd : HasFDerivAt (g ∘ shift) B.toContinuousLinearMap 0 := by
    have h := ((hg.differentiable (by simp) (shift 0)).hasFDerivAt.comp 0 ((hasFDerivAt_id (𝕜:=ℝ) 0).add_const c))
    simpa [shift,c,hB,materialFrame] using h
  obtain ⟨r,hr,A,_,_,ha,_,_⟩ := straighten_port (hg.comp hs) B hd isOpen_univ (mem_univ _)
  refine ⟨A 1,B,g c-B c,r,hr,fun z hz => ?_⟩
  have h0 : z-c∈ball (0:ℝ × V) r := by simpa [mem_ball,dist_eq_norm,c] using hz
  simpa [shift,Function.comp_def,map_sub,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using ha (z-c) h0

theorem travel_far [Nontrivial V] (A : E ≃ₘ[ℝ] E) (B : (ℝ × V) ≃L[ℝ] E) {F D : Set E}
    (hF : IsCompact F) (hD : IsCompact D) :
    ∃ (v : V) (T : ℝ), Disjoint (conjugateShift A (T • B (0,v)) '' F) D := by
  obtain ⟨r,hr⟩ := (hF.image A.contDiff.continuous).isBounded.subset_closedBall 0
  obtain ⟨s,hs⟩ := (hD.image A.contDiff.continuous).isBounded.subset_closedBall 0
  obtain ⟨v,T,hT,_,hd⟩ := exists_transverse_lead B.toContinuousLinearMap B.injective (0:E) 0 0 (r+s+1)
  refine ⟨v,T,disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hy
  have h₁ : ‖A x‖≤r := by simpa [mem_closedBall] using hr (mem_image_of_mem _ hx)
  have h₂ : ‖A x+T • B (0,v)‖ ≤ s := by
    have h := hs (mem_image_of_mem _ hy)
    change A (A.symm (A x+T • B (0,v)))∈closedBall 0 s at h
    simpa [mem_closedBall] using h
  have h₃ : r+s+1≤‖T • B (0,v)‖ := by simpa using hd
  have hh := norm_sub_le (A x+T • B (0,v)) (A x)
  rw [add_sub_cancel_left] at hh
  linarith

end ExtendibilityPaper.SectionNine.BridgeFrame
