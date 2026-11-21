import ExtendibilityPaper.Quantum.GeometricGlobalSource
import ExtendibilityPaper.Quantum.MicroRecipeWindow

/-!
# Geometric monotonicity for unchanged physical references

The actual four region inclusions transfer recovery to the target's complete
reference density, for finite sources and existing global states. In
particular a thinner intermediate recipe can prove the original target; no
target region or state is replaced in the conclusion.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable {p q : FiniteLocalAxioms.Configuration Ω} (h : p.Stronger q)
variable (K : Ω → Type*) [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]

/-- Reference-bundled version of the same genuine monotonicity channel. -/
theorem referenceExtendible {V : Finset Ω} (hq : q.support ⊆ V)
    (σ : QState (Basis K V))
    (hp : p.ReferenceExtendible K σ (h.support_subset.trans hq)) :
    q.ReferenceExtendible K σ hq :=
  h.extendible_reference K hq σ hp

end ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger

namespace ExtendibilityPaper.Geometry.MicroRecipe
open FiniteSystem
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}

namespace Configuration.Stronger
variable {p q : Configuration E} (h : p.Stronger q)

set_option maxHeartbeats 1000000 in
/-- Global consistency supplies exactly the stronger configuration's
reference. The result is the original target-support state. -/
theorem extendible_globalSource (ρ : GlobalState H.siteBasis)
    (hq : Bornology.IsBounded q.support)
    (hp : (p.ambientConfiguration H (hq.subset h.support_subset)).Extendible H.siteBasis
      (ρ.state (p.ambientConfiguration H (hq.subset h.support_subset)).support)) :
    (q.ambientConfiguration H hq).Extendible H.siteBasis
      (ρ.state (q.ambientConfiguration H hq).support) := by
  apply (h.ambientConfiguration H (hq.subset h.support_subset) hq).extendible
    H.siteBasis (ρ.state (q.ambientConfiguration H hq).support)
  simpa only [FiniteLocalAxioms.Configuration.reference,ρ.consistent] using hp

end Configuration.Stronger

namespace FiniteSource.IsExtendible
variable {U : Set E} {hU : Bornology.IsBounded U} {σ : H.RegionState U hU}
variable {Γ Δ : Set (Configuration E)}

/-- Only admitted target supports are tested. Each stronger support is
automatically in the same finite source by its genuine geometric inclusion. -/
theorem of_stronger_family (hσ : FiniteSource.IsExtendible hU σ Γ)
    (hΔ : ∀ q ∈ Δ, ∃ p ∈ Γ, p.Stronger q) :
    FiniteSource.IsExtendible hU σ Δ := by
  apply (FiniteSource.isExtendible_iff_finitePatchA1 hU σ Δ).mpr
  apply FiniteLocalAxioms.FinitePatchA1.of_stronger_family
    ((FiniteSource.isExtendible_iff_finitePatchA1 hU σ Γ).mp hσ)
  intro q hq
  obtain ⟨q₀,hq₀,hqU,rfl⟩ := hq
  obtain ⟨p,hp,hpq⟩ := hΔ q₀ hq₀
  refine ⟨p.ambientConfiguration H (hU.subset (hpq.support_subset.trans hqU)),
    ⟨p,hp,hpq.support_subset.trans hqU,rfl⟩,?_⟩
  exact hpq.ambientConfiguration H _ _

end FiniteSource.IsExtendible

namespace GlobalSource.IsExtendible
variable {ρ : GlobalState H.siteBasis} {Γ Δ : Set (Configuration E)}

/-- Geometric domination of test families preserves the given global state. -/
theorem of_stronger_family (hρ : GlobalSource.IsExtendible ρ Γ)
    (hΔ : ∀ q ∈ Δ, ∃ p ∈ Γ, p.Stronger q) :
    GlobalSource.IsExtendible ρ Δ := by
  intro q hq hbounded
  obtain ⟨p,hp,hpq⟩ := hΔ q hq
  exact hpq.extendible_globalSource ρ hbounded
    (hρ p hp (hbounded.subset hpq.support_subset))

end GlobalSource.IsExtendible
end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.Stronger.referenceExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.Stronger.extendible_globalSource,
      ``ExtendibilityPaper.Geometry.MicroRecipe.FiniteSource.IsExtendible.of_stronger_family,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.IsExtendible.of_stronger_family] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
