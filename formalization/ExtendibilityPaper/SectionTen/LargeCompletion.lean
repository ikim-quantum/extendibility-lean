import ExtendibilityPaper.SectionTen.NestedCompletion
import ExtendibilityPaper.SectionTen.ComplementaryLTQO

/-! Enlarging the LTQO region of an actual spherical completion by applying
spherical LTQO on its original physical patch. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem LocalPurifiabilityEntropy

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

local macro "region_sets" : tactic => `(tactic|
  ((try apply Finset.ext) <;> simp only [Finset.disjoint_left, Finset.subset_iff,
    Finset.mem_union, Finset.mem_sdiff] at * <;> grind))

/-- Adding a cap that reaches outside the ground-state window leaves the
spherical test unchanged. -/
theorem sphericalLTQO_addCap (K : LocalHamiltonian H ι) {O M C W X A V : Finset Ω}
    {hOM : O ⊆ M} {hMC : M ⊆ C} {hCW : C ⊆ W} {hWX : W ⊆ X}
    (hXA : X ⊆ A) (hV : ¬ V ⊆ X) (P : Operator (Basis H V)) (hp : IsStarProjection P)
    (hs : SphericalLTQO K hOM hMC hCW hWX) :
    SphericalLTQO (K.addCap A V P hp) hOM hMC hCW hWX := by
  intro ρ hρ Y _ _ ψ hψ he σ hσ hm
  apply hs ρ ((K.addCap_inside_iff hXA hV P hp _).mp hρ) Y ψ hψ he σ _ hm
  exact (K.addCap_inside_iff ((hCW.trans hWX).trans hXA)
    (fun h => hV ((h.trans hCW).trans hWX)) P hp _).mp hσ

private theorem ltqo_region_congr (K : LocalHamiltonian H ι) {M C N D : Finset Ω}
    (hm : M = N) (hc : C = D) {hMC : M ⊆ C} {hND : N ⊆ D} (h : K.LTQO hMC) :
    K.LTQO hND := by
  subst N
  subst D
  exact h

private theorem enlarge_with_world (K : LocalHamiltonian H ι)
    {O M C W X T Y V : Finset Ω} (hT : Y ∪ W = T) (hd : Disjoint Y W)
    (hOM : O ⊆ M) (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X)
    (hXT : X ⊆ T) (hOV : Y ∪ O ⊆ V) (hVC : V ⊆ Y ∪ C)
    (ψ : QState (Basis H T)) (hp : IsPure ψ) (hz : K.ZeroEnergy ψ)
    (hs : SphericalLTQO K hOM hMC hCW hWX) (ho : K.LTQO hOV) :
    K.LTQO (Finset.union_subset_union (Finset.Subset.refl Y) hMC) := by
  subst T
  exact sphericalLTQO_to_larger_ltqo K hd hOM hMC hCW hWX hXT hOV hVC ψ hp hz hs ho

/-- Proposition `prop:spherical_completion_large_ltqo` for finite physical
regions with a specified purification. The radii determine the nested
regions: `I₀, I₁, W, A` correspond to expansions by `L-2ℓ, L-ℓ, L, L+ℓ`.
The core is `S` and its first expansion is `D`. -/
theorem spherical_completion_large_ltqo [Fintype ι] (K : LocalHamiltonian H ι)
    {S D I₀ I₁ W A B : Finset Ω} (hd : Disjoint B A) (hne : B.Nonempty)
    (hSD : S ⊆ D) (hDI : D ⊆ I₀) (h₀ : I₀ ⊆ I₁) (h₁ : I₁ ⊆ W) (h₂ : W ⊆ A)
    (q₀ : K.LTQO h₀) (q₁ : K.LTQO h₁) (q₂ : K.LTQO h₂)
    (qs : SphericalLTQO K (show W \ I₁ ⊆ W \ D by region_sets)
      (show W \ D ⊆ W \ S by region_sets) Finset.sdiff_subset h₂)
    (ψ : QState (Basis H (B ∪ A))) (hp : IsPure ψ)
    (hz : K.ZeroEnergy (restrictState Finset.subset_union_right ψ)) :
    ∃ c : K.SphericalCompletion A B (A \ I₀),
      (K.addCap A (B ∪ (A \ I₀)) c.cap c.cap_projection).LTQO
        (show B ∪ (A \ D) ⊆ B ∪ (A \ S) by region_sets) := by
  obtain ⟨c, hzψ, ho⟩ := nested_ltqo_spherical_completion K hd h₀ h₁ h₂ q₀ q₁ q₂ ψ hp hz
  let K' := K.addCap A (B ∪ (A \ I₀)) c.cap c.cap_projection
  let Y := B ∪ (A \ W)
  have hmiss : ¬ B ∪ (A \ I₀) ⊆ A := by
    obtain ⟨b, hb⟩ := hne
    exact fun h => Finset.disjoint_left.mp hd hb (h (Finset.mem_union_left _ hb))
  have hs := sphericalLTQO_addCap K (Finset.Subset.refl A) hmiss c.cap c.cap_projection qs
  have hO : Y ∪ (W \ I₁) = B ∪ (A \ I₁) := by dsimp [Y]; region_sets
  have hM : Y ∪ (W \ D) = B ∪ (A \ D) := by dsimp [Y]; region_sets
  have hC : Y ∪ (W \ S) = B ∪ (A \ S) := by dsimp [Y]; region_sets
  refine ⟨c, ltqo_region_congr K' hM hC (hMC := by region_sets) ?_⟩
  apply enlarge_with_world K' (Y := Y) (V := B ∪ (A \ I₀))
    (by dsimp [Y]; region_sets) (by dsimp [Y]; region_sets)
    _ _ _ _ Finset.subset_union_right (by dsimp [Y]; region_sets)
    (by dsimp [Y]; region_sets) ψ hp hzψ hs
  exact ltqo_region_congr K' hO.symm rfl ho

end ExtendibilityPaper.SectionTen
