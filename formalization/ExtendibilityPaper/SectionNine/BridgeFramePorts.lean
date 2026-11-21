import ExtendibilityPaper.Geometry.SmoothLocalAffineStraightening
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! Make both material attachment charts exactly affine on positive disks by
ambient diffeomorphisms supported strictly inside their own filled balls.
The two filled balls are invariant as physical sets throughout. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An ambient diffeomorphism supported inside a set preserves that set. -/
theorem image_eq_of_fixed_exterior {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S U : Set Y} (hU : U⊆S) (e : Y ≃ₘ[ℝ] Y) (h : ∀ x∉U, e x=x) : e '' S = S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra hh
    have he : e x=x := e.injective (h (e x) (fun hu => hh (hU hu)))
    exact hh (he.symm ▸ hx)
  · intro hy
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨x,?_,rfl⟩
    by_contra hh
    change e x∈S at hy
    rw [h x (fun hu => hh (hU hu))] at hy
    exact hh hy

/-- Straighten any material chart in its actual source coordinates. Its
support may be chosen inside any given neighborhood of the physical port. -/
theorem straighten_port {g : X → E} (hg : ContDiff ℝ ∞ g)
    (L : X ≃L[ℝ] E) (hD : HasFDerivAt g L.toContinuousLinearMap 0)
    {W : Set E} (hW : IsOpen W) (hport : g 0∈W) :
    ∃ r>0, ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ y, H 0 y=y) ∧ (∀ x∈ball 0 r, H 1 (g x)=g 0+L x) ∧
      (∀ t y, y∉W → H t y=y) ∧ (∀ x∈ball 0 r, g x∈W) := by
  let f := g ∘ L.symm
  have hsm : ContDiff ℝ ∞ f := hg.comp L.symm.contDiff
  have hD' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap 0 := by
    have h := (show HasFDerivAt g L.toContinuousLinearMap (L.symm 0) by simpa using hD).comp 0
      L.symm.toContinuousLinearMap.hasFDerivAt
    exact h.congr_fderiv (by ext x; simp)
  obtain ⟨r,hr,H,hH,_,h₀,h₁,hfix⟩ :=
    Geometry.SmoothLocalAffineStraightening.exists_straightening_in_open isOpen_univ (mem_univ _) hsm.contDiffOn
      (ContinuousLinearEquiv.refl ℝ E) hD' hW (by simpa [f] using hport)
  have hn : L ⁻¹' ball (0:E) r ∈ 𝓝 (0:X) := L.continuous.continuousAt (by
    rw [map_zero]; exact ball_mem_nhds _ hr)
  have hnear : {x : X | L x∈ball 0 r ∧ g x∈W}∈𝓝 0 :=
    inter_mem hn
      (hg.continuous.continuousAt (hW.mem_nhds hport))
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ρ,hρ,H,hH,h₀,?_,hfix,fun x hx => (hsub hx).2⟩
  intro x hx
  simpa [f] using h₁ (L x) (hsub hx).1

/-- A single ambient isotopy simultaneously straightens both ports.
All other sheets of the bridge can be postcomposed with the very same
family. Fixing the filled sets preserves their original distance exactly. -/
theorem straighten_both_ports {g₁ g₂ : X → E}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (L₁ L₂ : X ≃L[ℝ] E) (hD₁ : HasFDerivAt g₁ L₁.toContinuousLinearMap 0)
    (hD₂ : HasFDerivAt g₂ L₂.toContinuousLinearMap 0)
    {F₁ F₂ : Set E} (hd : Disjoint (interior F₁) F₂) (hd' : Disjoint (interior F₂) F₁)
    (h₁ : g₁ 0∈interior F₁) (h₂ : g₂ 0∈interior F₂) :
    ∃ r>0, ∃ H : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t, H t '' F₁=F₁ ∧ H t '' F₂=F₂) ∧
      (∀ x∈ball 0 r, H 1 (g₁ x)=g₁ 0+L₁ x) ∧
      (∀ x∈ball 0 r, H 1 (g₂ x)=g₂ 0+L₂ x) := by
  obtain ⟨r,hr,H,hH,hH₀,hHa,hHf,hHm⟩ := straighten_port hg₁ L₁ hD₁ isOpen_interior h₁
  obtain ⟨s,hs,J,hJ,hJ₀,hJa,hJf,hJm⟩ := straighten_port hg₂ L₂ hD₂ isOpen_interior h₂
  let K (t : ℝ) := (H t).trans (J t)
  have hK : ContDiff ℝ ∞ (fun z : ℝ × E => K z.1 z.2) :=
    hJ.comp (contDiff_fst.prodMk hH)
  have hHi (t) : H t '' F₁=F₁ := image_eq_of_fixed_exterior interior_subset (H t) (hHf t)
  have hJi (t) : J t '' F₂=F₂ := image_eq_of_fixed_exterior interior_subset (J t) (hJf t)
  have hH₂ (t) : EqOn (H t) id F₂ := fun x hx => hHf t x (fun hi => Set.disjoint_left.mp hd hi hx)
  have hJ₁ (t) : EqOn (J t) id F₁ := fun x hx => hJf t x (fun hi => Set.disjoint_left.mp hd' hi hx)
  refine ⟨min r s,lt_min hr hs,K,hK,fun x => (congrArg (J 0) (hH₀ x)).trans (hJ₀ x),?_,?_,?_⟩
  · intro t
    change (J t ∘ H t) '' F₁ = F₁ ∧ (J t ∘ H t) '' F₂=F₂
    simp only [image_comp,hHi]
    rw [(hJ₁ t).image_eq,(hH₂ t).image_eq]
    simp [hJi]
  · intro x hx
    have hx' := ball_subset_ball (min_le_left r s) hx
    have hmem : H 1 (g₁ x)∈F₁ := by
      rw [←hHi 1]
      exact mem_image_of_mem _ (interior_subset (hHm x hx'))
    exact (hJ₁ 1 hmem).trans (hHa x hx')
  · intro x hx
    have hx' := ball_subset_ball (min_le_right r s) hx
    exact (congrArg (J 1) (hH₂ 1 (interior_subset (hJm x hx')))).trans (hJa x hx')

end ExtendibilityPaper.SectionNine.BridgeFrame
