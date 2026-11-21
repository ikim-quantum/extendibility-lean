import ExtendibilityPaper.SectionNine.BridgeFrameFlatWidth

/-! Transport a compactly supported isotopy through a selected sheet of
an immersed Euclidean chart, even in the presence of other sheets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Conjugation in a smooth embedded neighborhood of a selected compact
sheet extends by the identity to an ambient diffeomorphism isotopy. -/
theorem transport_chart_motion {g : X → E} (hg : ContDiff ℝ ∞ g)
    {C K : Set X} (hC : IsCompact C) (hi : InjOn g C)
    (hr : ∀ z∈C, (fderiv ℝ g z).IsInvertible) (hK : IsCompact K) (hsub : K⊆interior C)
    (G : ℝ → X ≃ₘ[ℝ] X) (hG : ContDiff ℝ ∞ (fun z : ℝ × X => G z.1 z.2))
    (hfix : ∀ t x, x∉K → G t x=x) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ t x, x∉g '' K → H t x=x) ∧ ∀ t z, z∈C → H t (g z)=g (G t z) := by
  classical
  obtain ⟨j,hj,hjg⟩ := compact_sheet_inverse hg hC hi hr
  let U := g '' interior C
  have openU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,hA⟩ := hr x (interior_subset hx)
    have hd : HasFDerivAt g A.toContinuousLinearMap x := hA ▸ (hg.differentiable (by simp) x).hasFDerivAt
    let e := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
    exact e.image_mem_nhds (hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp))
      (isOpen_interior.mem_nhds hx)
  let K' := g '' K
  let extend (a : X → X) (x : E) := if x∈K' then g (a (j x)) else x
  have subC := hsub.trans interior_subset
  have outside (a : X → X) (x : E) (hx : x∉K') : extend a x=x := ite_eq_right hx
  have inside (a : X → X) (ha : ∀ x∉K, a x=x) (z : X) (hz : z∈C) :
      extend a (g z)=g (a z) := by
    by_cases hm : g z∈K'
    · simp only [extend,ite_eq_left hm,hjg _ hz]
    · rw [outside _ _ hm,ha z (fun h => hm (mem_image_of_mem _ h))]
  have smooth (a : ℝ → X → X) (ha : ContDiff ℝ ∞ (fun z : ℝ × X => a z.1 z.2))
      (af : ∀ t x, x∉K → a t x=x) : ContDiff ℝ ∞ (fun z : ℝ × E => extend (a z.1) z.2) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hx : z.2∈U
    · apply (hg.comp (ha.comp (contDiff_fst.prodMk (hj.comp contDiff_snd)))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [(openU.preimage continuous_snd).mem_nhds hx] with p hp
      obtain ⟨w,hw,hew⟩ := hp
      change extend (a p.1) p.2=g (a p.1 (j p.2))
      rw [←hew,hjg w (interior_subset hw),inside _ (af p.1) w (interior_subset hw)]
    · apply contDiff_snd.contDiffAt.congr_of_eventuallyEq
      have hclosed := (hK.image hg.continuous).isClosed
      have ho : z.2∉K' := fun h => hx (image_mono hsub h)
      filter_upwards [(hclosed.isOpen_compl.preimage continuous_snd).mem_nhds ho] with w hw
      exact outside _ _ hw
  have hif (t : ℝ) (x : X) (hx : x∉K) : (G t).symm x=x :=
    (G t).injective (((G t).apply_symm_apply x).trans (hfix _ _ hx).symm)
  have hf := smooth (fun t => G t) hG hfix
  have hb := smooth (fun t => (G t).symm)
    (ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family G hG) hif
  have comp (a : X ≃ₘ[ℝ] X) (b : X → X) (af : ∀ x∉K, a x=x) (bf : ∀ x∉K, b x=x)
      (hc : LeftInverse b a) (y : E) : extend b (extend a y)=y := by
    by_cases hy : y∈K'
    · obtain ⟨x,hx,rfl⟩ := hy
      have hmem : a x∈K := image_eq_of_fixed_exterior (Subset.rfl (s:=K)) a af ▸ mem_image_of_mem a hx
      rw [inside _ af _ (subC hx),inside _ bf _ (subC hmem),hc]
    · rw [outside _ _ hy,outside _ _ hy]
  let H (t : ℝ) : E ≃ₘ[ℝ] E := {
    toFun := extend (G t)
    invFun := extend (G t).symm
    left_inv := comp (G t) _ (hfix t) (hif t) (G t).symm_apply_apply
    right_inv := comp (G t).symm _ (hif t) (hfix t) (G t).apply_symm_apply
    contMDiff_toFun := (hf.comp (contDiff_const (c:=t) |>.prodMk contDiff_id)).contMDiff
    contMDiff_invFun := (hb.comp (contDiff_const (c:=t) |>.prodMk contDiff_id)).contMDiff }
  exact ⟨H,hf,fun t x => outside (G t) x,fun t z => inside _ (hfix t) z⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
