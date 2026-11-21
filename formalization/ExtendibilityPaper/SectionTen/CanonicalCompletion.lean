import ExtendibilityPaper.SectionTen.LargeCompletion

/-! Realize the auxiliary register of a spherical completion by a copy
of the finite physical Hilbert space, using its canonical purification. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open Matrix FiniteSystem LocalPurifiabilityEntropy
open scoped ComplexOrder

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {A B : Finset Ω}

/-- Any disjoint block with the basis of the original region can hold
the canonical purification, including when the physical state is singular. -/
theorem exists_pure_region_extension (hd : Disjoint B A) (e : Basis H B ≃ Basis H A)
    (ρ : QState (Basis H A)) : ∃ ψ : QState (Basis H (B ∪ A)),
      IsPure ψ ∧ restrictState Finset.subset_union_right ψ = ρ := by
  let g := e.symm.prodCongr (Equiv.refl (Basis H A))
  let φ := (QChannel.reindex g).mapState ρ.purification
  let ψ := (QChannel.reindex (unionSplit hd).symm).mapState φ
  have hp : IsPure ρ.purification :=
    ⟨purificationVector (ρ.positive.isHermitian.cfc Real.sqrt), rfl⟩
  refine ⟨ψ, (hp.relabel g).relabel _, ?_⟩
  rw [restrictState_union_right hd]
  have hs : (QChannel.reindex (unionSplit hd)).mapState ψ = φ :=
    QState.ext (reindex_inverse_apply _ φ.val)
  rw [hs]
  apply QState.ext
  change (QChannel.traceLeft _ _).toLinearMap φ.val = _
  rw [QChannel.traceLeft_apply]
  ext i j
  change (∑ b, (canonicalPurification ρ) (e b, i) (e b, j)) = ρ.val i j
  exact (e.sum_comp (fun b => (canonicalPurification ρ) (b,i) (b,j))).trans
    (congrFun (congrFun (canonicalPurification_marginal ρ) i) j)

/-- The nested completion requires only a zero-energy physical state:
choose the auxiliary block isomorphic to the physical basis. -/
theorem nested_ltqo_canonical_completion [Fintype ι] (K : LocalHamiltonian H ι)
    {A₀ A₁ A₂ : Finset Ω} (hd : Disjoint B A) (e : Basis H B ≃ Basis H A)
    (h₀ : A₀ ⊆ A₁) (h₁ : A₁ ⊆ A₂) (h₂ : A₂ ⊆ A)
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (ρ : QState (Basis H A)) (hz : K.ZeroEnergy ρ) :
    ∃ c : K.SphericalCompletion A B (A \ A₀),
      (K.addCap A (B ∪ (A \ A₀)) c.cap c.cap_projection).LTQO
        (Finset.union_subset_union (Finset.Subset.refl B) (Finset.sdiff_subset_sdiff_right A h₀)) := by
  obtain ⟨ψ, hp, he⟩ := exists_pure_region_extension hd e ρ
  obtain ⟨c, _, hlt⟩ := nested_ltqo_spherical_completion K hd h₀ h₁ h₂ q₀ q₁ q₂ ψ hp (he ▸ hz)
  exact ⟨c, hlt⟩

end ExtendibilityPaper.SectionTen
