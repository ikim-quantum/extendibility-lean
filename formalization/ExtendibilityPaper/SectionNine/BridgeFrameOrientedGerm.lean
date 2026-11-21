import ExtendibilityPaper.SectionNine.BridgeFrameSidePath

/-! Match a positively oriented material attaching germ by ambient isotopy
inside a flat cap collar, preserving the full cap set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The orientation of the full spatial derivative and the physical
one-sided cap condition suffice to localize an arbitrary nonlinear germ.
The complete path of normalized tangential frames is constructed. -/
theorem realize_oriented_cap_germ (B : E ≃L[ℝ] (ℝ × V)) {U S : Set E}
    (hU : IsOpen U) (h₀ : (0:E)∈U) (hcap : ∀ x∈U, x∈S ↔ (B x).1≤0)
    {g : E → E} (hg : ContDiffOn ℝ ∞ g U) (hg₀ : g 0=0)
    (hside : ∀ x∈U, (B (g x)).1≤0 ↔ (B x).1≤0)
    (L : E ≃L[ℝ] E) (hD : HasFDerivAt g L.toContinuousLinearMap 0)
    (hdet : 0<LinearMap.det L.toLinearMap) :
    ∃ r>0, ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t∈Icc (0:ℝ) 1, A t '' S=S) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉U, A t x=x) ∧ ∀ x∈closedBall 0 r, A 1 x=g x := by
  let L' := (B.symm.trans L).trans B
  let g' := B ∘ g ∘ B.symm
  have hd' : HasFDerivAt g' L'.toContinuousLinearMap 0 :=
    B.toContinuousLinearMap.hasFDerivAt.comp _ ((show HasFDerivAt g L.toContinuousLinearMap (B.symm 0)
      by simpa using hD).comp 0 B.symm.toContinuousLinearMap.hasFDerivAt)
  have hdet' : 0<LinearMap.det L'.toLinearMap := by
    change 0<LinearMap.det (B.toLinearMap.comp (L.toLinearMap.comp B.symm.toLinearMap))
    exact (LinearMap.det_conj L.toLinearMap B.toLinearEquiv).symm ▸ hdet
  have hn : ∀ᶠ x in 𝓝 (0:ℝ × V), x.1≤0 → (g' x).1≤0 := by
    have hu : B.symm ⁻¹' U ∈ 𝓝 (0:ℝ × V) := B.symm.continuous.continuousAt (by rw [map_zero]; exact hU.mem_nhds h₀)
    filter_upwards [hu] with z hz
    simpa [g'] using (hside (B.symm z) hz).mpr
  obtain ⟨F,hF,hF₀,hF₁,hsign⟩ := smooth_side_linear_path L' hd' (by simp [g',hg₀]) hn hdet'
  let J (t : ℝ) := (B.trans (F t)).trans B.symm
  have hJ : ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 z.2) :=
    B.symm.contDiff.comp (hF.comp (contDiff_fst.prodMk (B.contDiff.comp contDiff_snd)))
  have hJ₁ : J 1=L := by ext x; simp [J,hF₁,L']
  let height := (ContinuousLinearMap.fst ℝ ℝ V).comp B.toContinuousLinearMap
  have hJside (t : ℝ) (x : E) : height (J t x)≤0 ↔ height x≤0 := by
    simpa [height,J] using hsign t (B x)
  obtain ⟨r,hr,A,hA,hA₀,hAh,hAf,hA₁⟩ := realize_germ_with_linear_path hU h₀ hg hg₀ height hside
    J hJ (fun x => by simp [J,hF₀]) (hJ₁ ▸ hD) (fun t _ => hJside t)
  exact ⟨r,hr,A,hA,hA₀,fun t ht => image_cap_of_local_side (A t) height hcap (hAh t) (hAf _ ht),
    hAf,hA₁⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
