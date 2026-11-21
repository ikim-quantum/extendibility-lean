import ExtendibilityPaper.SectionNine.BridgeFrameCurvedWidth
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialWidth

/-! Arbitrarily thin the original material tube while preserving the
two occupied annuli and their actual filled balls. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

structure LabelledPortSheet (g : ℝ × V → Ambient d) (F Cap : Set (Ambient d)) extends PortSheet g F where
  heights : Set ℝ
  model : Set (ℝ × V)
  open_model : IsOpen model
  sheet_in_model : sheet⊆model
  side : ∀ z∈model, g z∈Cap ↔ z.1∈heights

/-- Shrink from the whole marked material cylinder to any prescribed
positive fraction of its width. Both filled ends stay exactly fixed as
sets and all cross-sectional motion agrees on the actual material joins. -/
theorem thin_material_handle_with_fixed_caps_tracked (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    (g : ℝ × V → Ambient d) (hg : ContDiff ℝ ∞ g)
    (hg₀ : ∀ x∈C.neck, f.map x=g (C.chart x))
    (hr : ∀ k∈Icc (0:ℝ) 1, 0<k → ∀ x∈C.neck,
      Injective (fderiv ℝ g (compress k (C.chart x))))
    {F L Cap Cap' : Set (Ambient d)} (P : LabelledPortSheet g F Cap) (Q : LabelledPortSheet g L Cap')
    (hp : MapsTo C.chart (C.left∩C.neck) P.sheet)
    (hq : MapsTo C.chart (C.right∩C.neck) Q.sheet)
    (k : ℝ) (hk : 0<k) (hk' : k≤1) :
    ∃ (q : ℝ → ImmersedRegion d M N) (H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d),
      (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ x, (q 0).map x=f.map x) ∧
      (∀ t x, x∈C.left → (q t).map x=H t (f.map x)) ∧
      (∀ t x, x∈C.right → (q t).map x=J t (f.map x)) ∧
      (∀ t, H t '' F=F ∧ J t '' L=L ∧ H t '' Cap=Cap ∧ J t '' Cap'=Cap') ∧
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ x, J 0 x=x) ∧
      (∀ x∈C.neck, (q 1).map x=g (compress k (C.chart x))) ∧
      ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, 0<u t ∧ u t≤1) ∧ u 0=1 ∧ u 1=k ∧
        ∀ t x, x∈C.neck → (q t).map x=g (compress (u t) (C.chart x)) := by
  let l (t : ℝ) := 1-(1-k)*Real.smoothTransition t
  have hl : ContDiff ℝ ∞ l := contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hl₀ : l 0=1 := by simp [l]
  have hlpos (t : ℝ) : 0<l t := by
    dsimp [l]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (Real.smoothTransition.le_one t))]
  have hle (t : ℝ) : l t≤1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hk') (Real.smoothTransition.nonneg _))
  obtain ⟨H,hH,hH₀,hHt⟩ := thin_labelled_curved_cap P.heights hg P.compact P.embedded P.regular P.fiberwise
    P.open_model P.sheet_in_model isOpen_interior interior_subset P.inside P.side l hl hlpos hl₀ (fun t _ => hle t)
  obtain ⟨J,hJ,hJ₀,hJt⟩ := thin_labelled_curved_cap Q.heights hg Q.compact Q.embedded Q.regular Q.fiberwise
    Q.open_model Q.sheet_in_model isOpen_interior interior_subset Q.inside Q.side l hl hlpos hl₀ (fun t _ => hle t)
  let u (t : ℝ) := l (Real.smoothTransition t)
  have hu : ContDiff ℝ ∞ u := hl.comp Real.smoothTransition.contDiff
  let G (t : ℝ) := g ∘ compress (u t)
  have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
    hg.comp (smooth_compress.comp ((hu.comp contDiff_fst).prodMk contDiff_snd))
  have hreg (t : ℝ) (_ : t∈Icc (0:ℝ) 1) (x : M) (hx : x∈C.neck) :
      Injective (fderiv ℝ (G t) (C.chart x)) := by
    have hsm : ContDiff ℝ ∞ (compress (u t) : ℝ × V → ℝ × V) :=
      smooth_compress.comp (contDiff_const.prodMk contDiff_id)
    change Injective (fderiv ℝ (g ∘ compress (u t)) (C.chart x))
    rw [fderiv_comp _ (hg.differentiable (by simp) _) (hsm.differentiable (by simp) _)]
    exact (hr _ ⟨(hlpos (Real.smoothTransition t)).le,hle (Real.smoothTransition t)⟩ (hlpos (Real.smoothTransition t)) x hx).comp (regular_compress _ (hlpos (Real.smoothTransition t)).ne' _)
  obtain ⟨q,hb,hs,hleft,hright,hneck⟩ := glue_chart_motion f C G hG hreg H J hH hJ
    (fun t ht x hx => by rw [hg₀ _ hx.2]; exact ((hHt _).1 _ (hp hx)).symm)
    (fun t ht x hx => by rw [hg₀ _ hx.2]; exact ((hJt _).1 _ (hq hx)).symm)
  refine ⟨q,fun t => H (Real.smoothTransition t),fun t => J (Real.smoothTransition t),
    hb,hs,?_,hleft,hright,fun t => ⟨(hHt _).2.1,(hJt _).2.1,(hHt _).2.2.1,(hJt _).2.2.1⟩,
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    hJ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    by simpa using hH₀,by simpa using hJ₀,?_,?_⟩
  · intro x
    rcases C.cover x with hx|hx|hx
    · simpa using (hleft 0 x hx).trans (by simpa using hH₀ (f.map x))
    · simpa using (hright 0 x hx).trans (by simpa using hJ₀ (f.map x))
    · simpa [G,u,l,compress] using (hneck 0 x hx).trans (by simpa [G,u,l,compress] using (hg₀ x hx).symm)
  · intro x hx
    simpa [G,u,l] using hneck 1 x hx
  · exact ⟨fun t => u (Real.smoothTransition t),hu.comp Real.smoothTransition.contDiff,
      fun t => ⟨hlpos _,hle _⟩,by simp [u,l],by simp [u,l],hneck⟩

/-- Shrink from the whole marked material cylinder to any prescribed
positive fraction of its width. Both filled ends stay exactly fixed as
sets and all cross-sectional motion agrees on the actual material joins. -/
theorem thin_material_handle_with_fixed_caps (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    (g : ℝ × V → Ambient d) (hg : ContDiff ℝ ∞ g)
    (hg₀ : ∀ x∈C.neck, f.map x=g (C.chart x))
    (hr : ∀ k∈Icc (0:ℝ) 1, 0<k → ∀ x∈C.neck,
      Injective (fderiv ℝ g (compress k (C.chart x))))
    {F L Cap Cap' : Set (Ambient d)} (P : LabelledPortSheet g F Cap) (Q : LabelledPortSheet g L Cap')
    (hp : MapsTo C.chart (C.left∩C.neck) P.sheet)
    (hq : MapsTo C.chart (C.right∩C.neck) Q.sheet)
    (k : ℝ) (hk : 0<k) (hk' : k≤1) :
    ∃ (q : ℝ → ImmersedRegion d M N) (H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d),
      (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ x, (q 0).map x=f.map x) ∧
      (∀ t x, x∈C.left → (q t).map x=H t (f.map x)) ∧
      (∀ t x, x∈C.right → (q t).map x=J t (f.map x)) ∧
      (∀ t, H t '' F=F ∧ J t '' L=L ∧ H t '' Cap=Cap ∧ J t '' Cap'=Cap') ∧
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ x, J 0 x=x) ∧
      ∀ x∈C.neck, (q 1).map x=g (compress k (C.chart x)) := by
  obtain ⟨q,H,J,hb,hs,hz,hl,hr',hfix,hH,hJ,hH₀,hJ₀,hend,_⟩ :=
    thin_material_handle_with_fixed_caps_tracked f C g hg hg₀ hr P Q hp hq k hk hk'
  exact ⟨q,H,J,hb,hs,hz,hl,hr',hfix,hH,hJ,hH₀,hJ₀,hend⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
