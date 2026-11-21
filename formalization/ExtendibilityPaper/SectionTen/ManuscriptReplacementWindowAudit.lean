import ExtendibilityPaper.SectionTen.ManuscriptReplacementWindowPreparation
import ExtendibilityPaper.SectionTen.ManuscriptReplacementWindowExtendibility
import ExtendibilityPaper.SectionTen.RadialSphericalLTQO
import ExtendibilityPaper.SectionEleven.Mobility

/-! Audit of the numbered statements of Section 10 and of Proposition 11.1.

Lemmas `lemma:ltqo_to_sltqo` and `lemma:sltqo_to_larger_ltqo` are proved in
`ComplementaryLTQO` from a pure ground state of the whole region. The
manuscript assumes only frustration-freeness there. A finite zero-energy
state contains a pure one in its support, so any zero-energy state suffices;
the two statements below record this.

The command at the end checks the axioms of every declaration that the
coverage document cites for Section 10 and Section 11. -/

noncomputable section
universe u
namespace ExtendibilityPaper.SectionTen
open FiniteSystem

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω] [Fintype ι]
variable {H : Ω → Type u} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι) {Y O M C W X : Finset Ω}

/-- Lemma `lemma:ltqo_to_sltqo` from frustration-freeness of the whole
region: any zero-energy state on `Y ∪ W` suffices. -/
theorem ltqo_to_sphericalLTQO_of_zeroEnergy (hd : Disjoint Y W) (hOM : O ⊆ M)
    (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X) (hX : X ⊆ Y ∪ W)
    (ρ : QState (Basis H (Y ∪ W))) (hz : K.ZeroEnergy ρ)
    (hin : K.LTQO hWX)
    (hout : K.LTQO (Finset.union_subset_union (Finset.Subset.refl Y) hMC))
    (cover : ∀ i, K.Q i ≠ 1 → K.support i ⊆ Y ∪ C → K.support i ⊆ C ∨ K.support i ⊆ Y ∪ O) :
    SphericalLTQO K hOM hMC hCW hWX := by
  obtain ⟨ψ, hp, hzψ⟩ := K.exists_pure_zeroEnergy hz
  exact ltqo_to_sphericalLTQO_nontrivial K hd hOM hMC hCW hWX hX ψ hp hzψ hin hout cover

/-- Lemma `lemma:sltqo_to_larger_ltqo` from frustration-freeness of the whole
region. The `(A^{+L}, ℓ)`-LTQO hypothesis of the manuscript is not used. -/
theorem sphericalLTQO_to_larger_ltqo_of_zeroEnergy {V : Finset Ω} (hd : Disjoint Y W)
    (hOM : O ⊆ M) (hMC : M ⊆ C) (hCW : C ⊆ W) (hWX : W ⊆ X)
    (hX : X ⊆ Y ∪ W) (hOV : Y ∪ O ⊆ V) (hV : V ⊆ Y ∪ C)
    (ρ : QState (Basis H (Y ∪ W))) (hz : K.ZeroEnergy ρ)
    (hs : SphericalLTQO K hOM hMC hCW hWX) (ho : K.LTQO hOV) :
    K.LTQO (Finset.union_subset_union (Finset.Subset.refl Y) hMC) := by
  obtain ⟨ψ, hp, hzψ⟩ := K.exists_pure_zeroEnergy hz
  exact sphericalLTQO_to_larger_ltqo K hd hOM hMC hCW hWX hX hOV hV ψ hp hzψ hs ho

open Geometry Geometry.MicroRecipe in
/-- The microscopic hypothesis of `round_preparation_sequential` is local
extendibility of the standard pairs in the scheduled family. This is the
link from the per-pair conclusions of Theorem 10.16 to the preparation of
the reduced density matrix (second item after Lemma 10.17). -/
theorem microExtendible_of_standard_pairs {n : ℕ}
    (S : AmbientSpinSystem.{0,0} (Ambient (n+1))) (g : GlobalState S.siteBasis) {micro r : ℝ}
    (h : ∀ f : HalfLipschitzPair n r,
      f.configuration micro ∈ standardScheduledConfigurations (n+1) micro r →
      ((f.configuration micro).ambientConfiguration S (f.configuration_isBounded micro)).Extendible
        S.siteBasis (g.state
          ((f.configuration micro).ambientConfiguration S (f.configuration_isBounded micro)).support)) :
    MicroExtendible S g micro r := by
  intro q hq hb
  obtain ⟨f, rfl⟩ :=
    standardScheduledConfigurations_subset_halfLipschitzConfigurations n micro r hq
  exact h f hq

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      -- 10.3, 10.4, 10.5
      ``ExtendibilityPaper.SectionTen.SphericalLTQO.mono,
      ``ExtendibilityPaper.SectionTen.ltqo_to_sphericalLTQO_nontrivial,
      ``ExtendibilityPaper.SectionTen.radial_ltqo_to_spherical,
      ``ExtendibilityPaper.SectionTen.sphericalLTQO_to_larger_ltqo,
      ``ExtendibilityPaper.SectionTen.ltqo_to_sphericalLTQO_of_zeroEnergy,
      ``ExtendibilityPaper.SectionTen.sphericalLTQO_to_larger_ltqo_of_zeroEnergy,
      -- 10.7, 10.8
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.upgrade_spherical_completion,
      ``ExtendibilityPaper.SectionTen.nested_ltqo_spherical_completion,
      ``ExtendibilityPaper.SectionTen.nested_ltqo_canonical_completion,
      -- 10.9, 10.10
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.LTQO.locallyPurifiable,
      ``ExtendibilityPaper.LocallyPurifiable.supportHamiltonian_ltqo,
      -- 10.11, 10.12, 10.13, 10.14
      ``ExtendibilityPaper.SectionTen.spherical_completion_large_ltqo,
      ``ExtendibilityPaper.SectionTen.commuting_spherical_completion,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.LTQO.mono,
      -- 10.15
      ``ExtendibilityPaper.SectionTen.petz_recovers_commuting_constraints,
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.sitePetz_zeroEnergy,
      -- 10.16
      ``ExtendibilityPaper.SectionTen.ltqo_local_extendibility,
      ``ExtendibilityPaper.SectionTen.ltqo_global_extendibility,
      ``ExtendibilityPaper.SectionTen.standard_configuration_extendible,
      ``ExtendibilityPaper.SectionTen.hemisphere_pair_extendible,
      ``ExtendibilityPaper.SectionTen.hemisphere_topological_windows,
      ``ExtendibilityPaper.SectionTen.replacement_hemisphere_window_ground_state,
      ``ExtendibilityPaper.SectionTen.configuration_extendible_of_radial_windows,
      ``ExtendibilityPaper.SectionTen.replacement_pair_extendible,
      ``ExtendibilityPaper.SectionTen.IsSmoothReplacement.upper_windows_are_balls,
      -- 10.17 and the preparation statements after it
      ``ExtendibilityPaper.SectionTen.LocalHamiltonian.ground_state_growth,
      ``ExtendibilityPaper.SectionTen.ground_window_preparation,
      ``ExtendibilityPaper.SectionTen.ground_weak_support_preparation,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation,
      ``ExtendibilityPaper.SectionTen.ground_replacement_weak_support_preparation,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation_upper,
      ``ExtendibilityPaper.SectionTen.ground_replacement_preparation_upper_fixed_buffers,
      ``ExtendibilityPaper.SectionTen.scheduled_replacement_exists,
      ``ExtendibilityPaper.SectionTen.microExtendible_of_standard_pairs,
      -- 11.1
      ``ExtendibilityPaper.SectionEleven.mobility,
      ``ExtendibilityPaper.SectionEleven.mobility_positive_terms] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
