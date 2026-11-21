import ExtendibilityPaper.SectionNine.BridgeFrameRawGerm

/-! Match two arbitrary nonlinear material germs in the same occupied
cap by a supported smooth ambient isotopy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem match_two_curved_ports {g h : ℝ × V → E} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hg₀ : g 0=0) (hh₀ : h 0=0) (L B : (ℝ × V) ≃L[ℝ] E)
    (hdg : HasFDerivAt g L.toContinuousLinearMap 0) (hdh : HasFDerivAt h B.toContinuousLinearMap 0)
    {S O : Set E} (hO : IsOpen O) (h₀ : (0:E)∈O)
    (hsource : ∀ᶠ z in 𝓝 (0:ℝ × V), g z∈S ↔ z.1≤0)
    (htarget : ∀ᶠ z in 𝓝 (0:ℝ × V), h z∈S ↔ z.1≤0)
    (hdet : 0<LinearMap.det (L.symm.trans B).toLinearMap) :
    ∃ r>0, ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t∈Icc (0:ℝ) 1, A t '' S=S) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉O, A t x=x) ∧ ∀ z∈closedBall 0 r, A 1 (g z)=h z := by
  obtain ⟨e,he,he₀,hi⟩ := global_representative_of_germ hh hh₀ B hdh
  let U := e.symm.trans B.toDiffeomorph
  have hUi : Injective (U : E → E) := U.injective
  have he₀' : e.symm 0=0 := e.injective ((e.apply_symm_apply _).trans he₀.symm)
  have hU₀ : U 0=0 := by change B (e.symm 0)=0; rw [he₀',map_zero]
  have dU : HasFDerivAt U (ContinuousLinearMap.id ℝ E) 0 := by
    have hd : HasFDerivAt U (B.toContinuousLinearMap.comp B.symm.toContinuousLinearMap) 0 :=
      B.toContinuousLinearMap.hasFDerivAt.comp _ hi
    exact hd.congr_fderiv (by ext x; simp)
  have dh : HasFDerivAt (U ∘ g) L.toContinuousLinearMap 0 := by
    have hd := (hg₀ ▸ dU).comp 0 hdg
    exact hd.congr_fderiv (ContinuousLinearMap.ext (fun _ => rfl))
  have hsrc : ∀ᶠ z in 𝓝 (0:ℝ × V), (U ∘ g) z∈U '' S ↔ z.1≤0 := by
    filter_upwards [hsource] with z hz using hUi.mem_set_image.trans hz
  have hind : ∀ᶠ z in 𝓝 (0:ℝ × V), e z∈S ↔ z.1≤0 := by
    filter_upwards [he,htarget] with z hz hs using hz ▸ hs
  have hY : ∀ᶠ x in 𝓝 (0:E), x∈U '' S ↔ (B.symm x).1≤0 := by
    have hb := (show ContinuousAt B.symm (0:E) from B.symm.continuous.continuousAt).tendsto
    rw [B.symm.map_zero] at hb
    filter_upwards [hb.eventually hind] with x hx
    have heq : U (e (B.symm x))=x := by change B (e.symm (e (B.symm x)))=x; simp
    calc x∈U '' S ↔ U (e (B.symm x))∈U '' S := by rw [heq]
         _ ↔ e (B.symm x)∈S := hUi.mem_set_image
         _ ↔ _ := hx
  have hopen : IsOpen (U '' O) := U.toHomeomorph.isOpenMap _ hO
  obtain ⟨r,hr,J,hJ,hJ₀,hJS,hJfix,hJend⟩ := match_raw_affine_port (U.contDiff.comp hg)
    (by simp [hg₀,hU₀]) L dh B.symm hopen
    (hU₀ ▸ mem_image_of_mem U h₀) hY hsrc hdet
  obtain ⟨a,ha,hnear⟩ := Metric.mem_nhds_iff.mp he
  let A (t : ℝ) := U.trans ((J t).trans U.symm)
  have hA (t : ℝ) (x : E) : A t x=U.symm (J t (U x)) := rfl
  refine ⟨min r (a/2),lt_min hr (half_pos ha),A,?_,?_,?_,?_,?_⟩
  · exact U.symm.contDiff.comp (hJ.comp (contDiff_fst.prodMk (U.contDiff.comp contDiff_snd)))
  · intro x; simp [hA,hJ₀]
  · intro t ht
    change (U.symm ∘ (J t ∘ U)) '' S=S
    rw [image_comp,image_comp,hJS t ht,←image_comp]
    rw [show (U.symm ∘ U : E → E)=id from funext U.symm_apply_apply,image_id]
  · intro t ht x hx
    rw [hA,hJfix _ ht _ (fun hm => hx (hUi.mem_set_image.mp hm)),U.symm_apply_apply]
  · intro x hx
    rw [hA]; change U.symm (J 1 ((U ∘ g) x))=_
    rw [hJend _ (closedBall_subset_closedBall (min_le_left ..) hx)]
    change e (B.symm (B x))=h x
    rw [B.symm_apply_apply]
    exact hnear (closedBall_subset_ball ((min_le_right r (a/2)).trans_lt (half_lt_self ha)) hx)

end ExtendibilityPaper.SectionNine.BridgeFrame
