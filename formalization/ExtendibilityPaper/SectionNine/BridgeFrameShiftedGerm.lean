import ExtendibilityPaper.SectionNine.BridgeFrameTwoGerms

/-! Supported matching at the actual material and physical port centers.
A linear change of axial coorientation accommodates either end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def shiftFrom (p : E) : E ≃ₘ[ℝ] E where
  toFun x := x-p
  invFun x := x+p
  left_inv _ := sub_add_cancel ..
  right_inv _ := add_sub_cancel_right ..
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

theorem match_curved_port_at {g h : ℝ × V → E} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (c : ℝ × V) (p : E) (hg₀ : g c=p) (hh₀ : h c=p)
    (Q : (ℝ × V) ≃L[ℝ] (ℝ × V)) (L B : (ℝ × V) ≃L[ℝ] E)
    (hdg : HasFDerivAt g L.toContinuousLinearMap c) (hdh : HasFDerivAt h B.toContinuousLinearMap c)
    {S O : Set E} (hO : IsOpen O) (hp : p∈O)
    (hs : ∀ᶠ z in 𝓝 c, g z∈S ↔ (Q.symm (z-c)).1≤0)
    (ht : ∀ᶠ z in 𝓝 c, h z∈S ↔ (Q.symm (z-c)).1≤0)
    (hdet : 0<LinearMap.det (L.symm.trans B).toLinearMap) :
    ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t∈Icc (0:ℝ) 1, A t '' S=S) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉O, A t x=x) ∧
      ∀ᶠ z in 𝓝 c, A 1 (g z)=h z := by
  let I := shiftFrom p
  let coord (z : ℝ × V) := c+Q z
  have cs : ContDiff ℝ ∞ coord := contDiff_const.add Q.contDiff
  have cz : coord 0=c := by simp [coord]
  have cd : HasFDerivAt coord Q.toContinuousLinearMap 0 := Q.toContinuousLinearMap.hasFDerivAt.const_add c
  have im : I p=0 := sub_self p
  have ii : Injective (I : E → E) := I.injective
  have deriv (k : ℝ × V → E) (A : (ℝ × V) ≃L[ℝ] E) (hd : HasFDerivAt k A.toContinuousLinearMap c) :
      HasFDerivAt (I ∘ k ∘ coord) (Q.trans A).toContinuousLinearMap 0 :=
    ((show HasFDerivAt k A.toContinuousLinearMap (coord 0) from cz ▸ hd).comp 0 cd).sub_const p
  have side (k : ℝ × V → E) (hk : ∀ᶠ z in 𝓝 c, k z∈S ↔ (Q.symm (z-c)).1≤0) :
      ∀ᶠ z in 𝓝 (0:ℝ × V), (I ∘ k ∘ coord) z∈I '' S ↔ z.1≤0 := by
    have hc := cs.continuous.continuousAt (x:=0) |>.tendsto
    rw [cz] at hc
    filter_upwards [hc.eventually hk] with z hz
    exact ii.mem_set_image.trans (by simpa [coord] using hz)
  have eq : ((Q.trans L).symm.trans (Q.trans B)).toLinearMap=(L.symm.trans B).toLinearMap := by ext x; simp
  obtain ⟨r,hr,J,hJ,hJ₀,hJS,hJF,hJ₁⟩ := match_two_curved_ports (I.contDiff.comp (hg.comp cs))
    (I.contDiff.comp (hh.comp cs)) (by simp [cz,hg₀,im]) (by simp [cz,hh₀,im]) (Q.trans L) (Q.trans B)
    (deriv g L hdg) (deriv h B hdh) (I.toHomeomorph.isOpenMap _ hO) (im ▸ mem_image_of_mem I hp)
    (side g hs) (side h ht) (eq ▸ hdet)
  let A (t : ℝ) := I.trans ((J t).trans I.symm)
  refine ⟨A,I.symm.contDiff.comp (hJ.comp (contDiff_fst.prodMk (I.contDiff.comp contDiff_snd))),?_,?_,?_,?_⟩
  · intro x; change I.symm (J 0 (I x))=x; rw [hJ₀,I.symm_apply_apply]
  · intro t ht
    change (I.symm ∘ (J t ∘ I)) '' S=S
    rw [image_comp,image_comp,hJS t ht,←image_comp,show (I.symm ∘ I : E → E)=id from funext I.symm_apply_apply,image_id]
  · intro t ht x hx
    change I.symm (J t (I x))=x
    rw [hJF _ ht _ (fun hm => hx (ii.mem_set_image.mp hm)),I.symm_apply_apply]
  · have hm : Tendsto (fun z : ℝ × V => Q.symm (z-c)) (𝓝 c) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ × V => Q.symm (z-c)) := Q.symm.continuous.comp (continuous_id.sub continuous_const)
      have ht := hc.tendsto c
      simpa only [sub_self,map_zero] using ht
    filter_upwards [hm.eventually (closedBall_mem_nhds (0:ℝ × V) hr)] with z hz
    have he := hJ₁ _ hz
    have hz' : coord (Q.symm (z-c))=z := by simp [coord]
    simp only [Function.comp_apply,hz'] at he
    change I.symm (J 1 (I (g z)))=h z
    rw [he,I.symm_apply_apply]

end ExtendibilityPaper.SectionNine.BridgeFrame
