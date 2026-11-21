import ExtendibilityPaper.SectionNine.BridgeFrameMaterialChart

/-! Transverse shrinkage of a collared handle on its original material
manifold, with the two filled annular ends invariant as occupied sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The marked overlap is a single compact collared sheet inside the
filled end. Fiberwise star-shapedness holds for product disk collars. -/
structure PortSheet (g : ℝ × V → Ambient d) (F : Set (Ambient d)) where
  sheet : Set (ℝ × V)
  compact : IsCompact sheet
  embedded : InjOn g sheet
  regular : ∀ x∈sheet, (fderiv ℝ g x).IsInvertible
  fiberwise : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) sheet sheet
  inside : g '' sheet⊆interior F

omit [CompleteSpace V] in
theorem regular_compress (k : ℝ) (hk : k≠0) (x : ℝ × V) :
    Injective (fderiv ℝ (compress k) x) := by
  let B := (ContinuousLinearMap.fst ℝ ℝ V).prod (k • ContinuousLinearMap.snd ℝ ℝ V)
  have he : (B : ℝ × V → ℝ × V)=compress k := rfl
  rw [←he,B.fderiv]
  intro u v h
  change (u.1,k • u.2)=(v.1,k • v.2) at h
  exact Prod.ext (Prod.mk.inj h).1 ((smul_right_injective _ hk) (Prod.mk.inj h).2)

/-- Shrink from the whole marked material cylinder to any prescribed
positive fraction of its width. Both filled ends stay exactly fixed as
sets and all cross-sectional motion agrees on the actual material joins. -/
theorem thin_material_handle (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    (g : ℝ × V → Ambient d) (hg : ContDiff ℝ ∞ g)
    (hg₀ : ∀ x∈C.neck, f.map x=g (C.chart x))
    (hr : ∀ k∈Icc (0:ℝ) 1, 0<k → ∀ x∈C.neck,
      Injective (fderiv ℝ g (compress k (C.chart x))))
    {F L : Set (Ambient d)} (P : PortSheet g F) (Q : PortSheet g L)
    (hp : MapsTo C.chart (C.left∩C.neck) P.sheet)
    (hq : MapsTo C.chart (C.right∩C.neck) Q.sheet)
    (k : ℝ) (hk : 0<k) (hk' : k≤1) :
    ∃ (q : ℝ → ImmersedRegion d M N) (H J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d),
      (∀ t, (q t).boundary=f.boundary) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (q z.1).map z.2) ∧
      (∀ x, (q 0).map x=f.map x) ∧
      (∀ t x, x∈C.left → (q t).map x=H t (f.map x)) ∧
      (∀ t x, x∈C.right → (q t).map x=J t (f.map x)) ∧
      (∀ t, H t '' F=F ∧ J t '' L=L) ∧
      ∀ x∈C.neck, (q 1).map x=g (compress k (C.chart x)) := by
  let l (t : ℝ) := 1-(1-k)*Real.smoothTransition t
  have hl : ContDiff ℝ ∞ l := contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hl₀ : l 0=1 := by simp [l]
  have hlpos (t : ℝ) : 0<l t := by
    dsimp [l]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (Real.smoothTransition.le_one t))]
  have hle (t : ℝ) : l t≤1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hk') (Real.smoothTransition.nonneg _))
  obtain ⟨H,hH,hH₀,hHt⟩ := thin_port hg P.compact P.embedded P.regular P.fiberwise isOpen_interior
    P.inside l hl hlpos hl₀ (fun t _ => hle t)
  obtain ⟨J,hJ,hJ₀,hJt⟩ := thin_port hg Q.compact Q.embedded Q.regular Q.fiberwise isOpen_interior
    Q.inside l hl hlpos hl₀ (fun t _ => hle t)
  let G (t : ℝ) := g ∘ compress (l t)
  have hG : ContDiff ℝ ∞ (Function.uncurry G) :=
    hg.comp (smooth_compress.comp ((hl.comp contDiff_fst).prodMk contDiff_snd))
  have hreg (t : ℝ) (_ : t∈Icc (0:ℝ) 1) (x : M) (hx : x∈C.neck) :
      Injective (fderiv ℝ (G t) (C.chart x)) := by
    have hsm : ContDiff ℝ ∞ (compress (l t) : ℝ × V → ℝ × V) :=
      smooth_compress.comp (contDiff_const.prodMk contDiff_id)
    change Injective (fderiv ℝ (g ∘ compress (l t)) (C.chart x))
    rw [fderiv_comp _ (hg.differentiable (by simp) _) (hsm.differentiable (by simp) _)]
    exact (hr _ ⟨(hlpos t).le,hle t⟩ (hlpos t) x hx).comp (regular_compress _ (hlpos t).ne' _)
  obtain ⟨q,hb,hs,hleft,hright,hneck⟩ := glue_chart_motion f C G hG hreg H J hH hJ
    (fun t ht x hx => by rw [hg₀ _ hx.2]; exact ((hHt _ ht).1 _ (hp hx)).symm)
    (fun t ht x hx => by rw [hg₀ _ hx.2]; exact ((hJt _ ht).1 _ (hq hx)).symm)
  have hmem (t : ℝ) : Real.smoothTransition t∈Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  refine ⟨q,fun t => H (Real.smoothTransition t),fun t => J (Real.smoothTransition t),
    hb,hs,?_,hleft,hright,fun t => ⟨image_eq_of_fixed_exterior interior_subset _ (hHt _ (hmem t)).2,
      image_eq_of_fixed_exterior interior_subset _ (hJt _ (hmem t)).2⟩,?_⟩
  · intro x
    rcases C.cover x with hx|hx|hx
    · simpa using (hleft 0 x hx).trans (by simpa using hH₀ (f.map x))
    · simpa using (hright 0 x hx).trans (by simpa using hJ₀ (f.map x))
    · simpa [G,l,compress] using (hneck 0 x hx).trans (by simpa [G,l,compress] using (hg₀ x hx).symm)
  · intro x hx
    simpa [G,l] using hneck 1 x hx

end ExtendibilityPaper.SectionNine.BridgeFrame
