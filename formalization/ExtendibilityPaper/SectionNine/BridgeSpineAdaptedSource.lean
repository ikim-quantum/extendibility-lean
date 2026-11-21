import ExtendibilityPaper.SectionNine.BridgeSpineNeckComparison

/-! Absorb the common change of neck coordinates into the auxiliary
source immersion before compressing onto the straight spine. -/
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem adapt_source_to_neck (j : ImmersedRegion d M N) (ij : Injective j.map)
    (p : Ambient d) (B : (ℝ × V) ≃L[ℝ] Ambient d) (D : (ℝ × V) ≃ₘ[ℝ] (ℝ × V))
    (caps fixed : Set (Ambient d))
    (keep : ∀ z, (p+B z∉caps ∨ p+B z∈fixed ∨ p+B z∉range j.map) → D z=z) :
    ∃ J : ImmersedRegion d M N, Injective J.map ∧ range J.map=range j.map ∧
      EqOn J.map j.map (j.map ⁻¹' fixed) ∧ (∀ x, J.map x∈caps → j.map x∈caps) ∧
      let z (x : M) := B.symm (J.map x-p)
      (∀ x, j.map x=p+B (D (z x))) ∧ ContMDiff (𝓡∂ d) 𝓘(ℝ,ℝ × V) ∞ z ∧
      ∀ x, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,ℝ × V) z x) := by
  let A : (ℝ × V) ≃ₘ[ℝ] Ambient d := {
    toFun := fun z => p+B z, invFun := fun x => B.symm (x-p)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
    contMDiff_toFun := (contDiff_const.add B.contDiff).contMDiff
    contMDiff_invFun := (B.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff }
  let E := A.symm.trans (D.symm.trans A)
  let J := j.postcompose E
  have fixes (x : Ambient d) (out : x∉caps ∨ x∈fixed ∨ x∉range j.map) : E x=x := by
    have eq := keep (A.symm x) (by change A (A.symm x)∉caps ∨ A (A.symm x)∈fixed ∨ A (A.symm x)∉range j.map; rwa [A.apply_symm_apply])
    change A (D.symm (A.symm x))=x
    rw [show D.symm (A.symm x)=A.symm x from D.injective ((D.apply_symm_apply _).trans eq.symm),A.apply_symm_apply]
  have zreg (x : M) :
      Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,ℝ × V) (A.symm ∘ J.map) x) := by
    rw [mfderiv_comp x (A.symm.contMDiff.mdifferentiableAt (by simp)) (J.map.contMDiff.mdifferentiableAt (by simp))]
    exact (A.symm.mfderivToContinuousLinearEquiv (by simp) (J.map x)).injective.comp (J.differential_injective x)
  refine ⟨J,E.injective.comp ij,?_,fun x hx => fixes _ (Or.inr (Or.inl hx)),?_,?_,
    A.symm.contMDiff.comp J.map.contMDiff,zreg⟩
  · rw [show range J.map=E '' range j.map from j.postcompose_range E]
    exact image_eq_of_fixed_exterior Subset.rfl E (fun x hx => fixes x (Or.inr (Or.inr hx)))
  · intro x hx
    by_contra outside
    exact outside ((fixes (j.map x) (Or.inl outside)) ▸ (show E (j.map x)∈caps from hx))
  · intro x
    change j.map x=A (D (A.symm (A (D.symm (A.symm (j.map x)))))); simp

end ExtendibilityPaper.SectionNine.BridgeSpine
