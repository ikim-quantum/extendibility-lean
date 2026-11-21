import ExtendibilityPaper.SectionNine.BridgeFrameLead

/-! Exact affine transport of all distal material during frame contraction,
with collar equations valid on arbitrarily short normalized port charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The ambient affine change between two complete port frames. -/
def affineTransport (p q : E) (L B : (ℝ × V) ≃L[ℝ] E) : E ≃ₘ[ℝ] E where
  toFun x := q+L (B.symm (x-p))
  invFun x := p+B (L.symm (x-q))
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := (contDiff_const.add (L.contDiff.comp (B.symm.contDiff.comp
    (contDiff_id.sub contDiff_const)))).contMDiff
  contMDiff_invFun := (contDiff_const.add (B.contDiff.comp (L.symm.contDiff.comp
    (contDiff_id.sub contDiff_const)))).contMDiff

/-- The whole distal cap follows the moving integrated core and complete
linear frame; the time-zero physical map is the identity. -/
theorem exists_cap_transport {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (B : (ℝ × V) ≃L[ℝ] E) (hB : materialFrame g 1=B.toContinuousLinearMap) :
    ∃ J : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 z.2) ∧
      (∀ x, J 0 x=x) ∧ ∀ t x, J t x=integratedCore (materialFrame g) (g (0,0)) t 1+
        materialFrame g (endTime t) (B.symm (x-g (1,0))) := by
  have he (t : ℝ) : endTime t∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  choose L hL using fun t => hreg _ (he t)
  let q := integratedCore (materialFrame g) (g (0,0))
  let J (t : ℝ) := affineTransport (g (1,0)) (q t 1) (L t) B
  have hj (t : ℝ) (x : E) : J t x=q t 1+materialFrame g (endTime t) (B.symm (x-g (1,0))) := by
    change _ + (L t).toContinuousLinearMap _=_
    rw [hL t]
  have hc : ContDiff ℝ ∞ (fun t : ℝ => q t 1) := by
    have hs := (smooth_straightTube (materialFrame g) (g (0,0)) (smooth_materialFrame hg)).comp
      (contDiff_id.prodMk (contDiff_const (c:=((1:ℝ),(0:V)))))
    change ContDiff ℝ ∞ (fun t : ℝ => straightTube (materialFrame g) (g (0,0)) t (1,0)) at hs
    simpa only [straightTube_core,q] using hs
  have hq : q 0 1=g (1,0) := by
    have h := straightTube_of_jet hg 1 (0:V)
    rw [straightTube_core,transverseJet_core] at h
    exact h
  refine ⟨J,?_,?_,hj⟩
  · simp only [hj]
    have ht : ContDiff ℝ ∞ endTime := by unfold endTime; fun_prop
    exact (hc.comp contDiff_fst).add (((smooth_materialFrame hg).comp (ht.comp contDiff_fst)).clm_apply
      (B.symm.contDiff.comp (contDiff_snd.sub contDiff_const)))
  · intro x
    rw [hj,hq,show endTime 0=1 by norm_num [endTime,Real.smoothTransition.zero_of_nonpos],hB]
    simp

omit [CompleteSpace E] in
/-- On an open affine port chart the material frame and the transverse jet
are computed in the original material coordinates. -/
theorem affine_chart_frame {g : ℝ × V → E} (p : E) (B : ℝ × V →L[ℝ] E) (s₀ s : ℝ)
    (h : g=ᶠ[𝓝 (s,0)] fun z => p+B (z- (s₀,0))) : materialFrame g s=B := by
  change fderiv ℝ g (s,0)=B
  rw [h.fderiv_eq]
  have hd := ((B.hasFDerivAt.comp (s,0) ((hasFDerivAt_id _).sub_const ((s₀,(0:V))))).const_add p).fderiv
  simpa using hd

omit [CompleteSpace E] in
theorem affine_chart_jet {g : ℝ × V → E} (p : E) (B : ℝ × V →L[ℝ] E) (s₀ s : ℝ) (y : V)
    (h : g=ᶠ[𝓝 (s,0)] fun z => p+B (z-(s₀,0))) (hy : g (s,y)=p+B ((s,y)-(s₀,0))) :
    transverseJet g (s,y)=g (s,y) := by
  change g (s,0)+materialFrame g s (0,y)=_
  rw [affine_chart_frame p B _ _ h,h.self_of_nhds,hy,add_assoc,←map_add]
  congr 2
  ext <;> simp

end ExtendibilityPaper.SectionNine.BridgeFrame
