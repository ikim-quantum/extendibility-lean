import ExtendibilityPaper.SectionTen.CanonicalCompletion
import ExtendibilityPaper.SectionTen.RegionalUpgrade
import ExtendibilityPaper.SectionTen.InteractionRange

/-! Commuting spherical completions and enlargement of their outer cap
as in the two corollaries preceding the recovery construction. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable [Fintype ι]

local macro "region_sets" : tactic => `(tactic|
  ((try apply Finset.ext) <;> simp only [Finset.disjoint_left, Finset.subset_iff,
    Finset.mem_union, Finset.mem_sdiff] at * <;> grind))

/-- Corollaries `corollary:commuting_case` and
`corollary:spherical_completion_consolidated`, for finite interaction
supports. The enlarged cap lies on `B ∪ (A ∖ Z)`. The input `hreach` is
the interaction range bound for the old cap. One may take `D' = D`, or
move its inner boundary farther out as in the consolidated corollary. -/
theorem commuting_spherical_completion [DecidableEq ι] (K : LocalHamiltonian H ι)
    {S D D' Z I₀ I₁ W A B : Finset Ω} (hd : Disjoint B A) (hne : B.Nonempty)
    (e : Basis H B ≃ Basis H A) (hc : K.CommutingOn A)
    (hSD : S ⊆ D) (hDD' : D ⊆ D') (hDI : D ⊆ I₀) (hSZ : S ⊆ Z) (hZI : Z ⊆ I₀)
    (h₀ : I₀ ⊆ I₁) (h₁ : I₁ ⊆ W) (h₂ : W ⊆ A)
    (hreach : K.canonicalExpansion (A \ I₀) ∩ (A : Set Ω) ⊆ (A \ Z : Finset Ω))
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (qs : SphericalLTQO K (show W \ I₁ ⊆ W \ D by region_sets)
      (show W \ D ⊆ W \ S by region_sets) Finset.sdiff_subset h₂)
    (ρ : QState (Basis H A)) (hz : K.ZeroEnergy ρ) :
    ∃ c : K.SphericalCompletion A B (A \ Z), c.IsCommuting K ∧
      (K.addCap A (B ∪ (A \ Z)) c.cap c.cap_projection).LTQO
        (show B ∪ (A \ D') ⊆ B ∪ (A \ S) by region_sets) := by
  obtain ⟨ψ, hp, he⟩ := exists_pure_region_extension hd e ρ
  obtain ⟨c, hl⟩ := spherical_completion_large_ltqo K hd hne hSD hDI h₀ h₁ h₂
    q₀ q₁ q₂ qs ψ hp (he ▸ hz)
  have hR (i : ι) (hi : K.support i ⊆ A) (hqi : K.Q i ≠ 1)
      (ht : ¬ Disjoint (K.support i) (A \ I₀)) : K.support i ⊆ A \ Z := by
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp ht
    intro y hy
    apply hreach
    refine ⟨Or.inr ?_, hi hy⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨hqi, x, hx', hx⟩, hy⟩⟩
  obtain ⟨c', hcomm, hmatch⟩ := K.upgrade_spherical_completion c hc
    (show A \ I₀ ⊆ A \ Z by region_sets) Finset.sdiff_subset hR
  have ho := LocalHamiltonian.LTQO.mono _ hl
    (show B ∪ (A \ D') ⊆ B ∪ (A \ D) by region_sets) (Finset.Subset.refl _)
  refine ⟨c', hcomm, ?_⟩
  intro σ τ hσ hτ
  have hcap : B ∪ (A \ Z) ⊆ B ∪ (A \ S) := by region_sets
  exact ho σ τ ((hmatch _ hcap σ).mp hσ) ((hmatch _ hcap τ).mp hτ)

end ExtendibilityPaper.SectionTen
