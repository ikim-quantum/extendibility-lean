import ExtendibilityPaper.Quantum.MicroRecipeAmbient
import ExtendibilityPaper.Quantum.GlobalState

/-!
# A containing physical window retains the entire configuration

When a bounded window contains the whole geometric support, selecting its
physical sites gives exactly the ambient configuration, including all four
regions. Actual finite-reference and global-reference extendibility therefore
have the same meaning without a change of configuration or explicit casts.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

namespace ExtendibilityPaper.FiniteLocalAxioms.Configuration
open FiniteSystem
variable {Ω : Type*} [DecidableEq Ω]
variable (p : FiniteLocalAxioms.Configuration Ω)
variable (K : Ω → Type*) [∀i,Fintype (K i)] [∀i,DecidableEq (K i)]

/-- Recoverability of the actual reference marginal from a specified finite
source. This is the ordinary Extendible predicate with its reference bundled. -/
def ReferenceExtendible {V : Finset Ω} (σ : QState (Basis K V)) (h : p.support⊆V) : Prop :=
  p.Extendible K (p.reference K h σ)

/-- Recoverability of the original support marginal of a global state. -/
def GlobalReferenceExtendible (σ : GlobalState K) : Prop :=
  p.Extendible K (σ.state p.support)

theorem referenceExtendible_global_iff (σ : GlobalState K) {V : Finset Ω} (h : p.support⊆V) :
    p.ReferenceExtendible K (σ.state V) h ↔ p.GlobalReferenceExtendible K σ := by
  unfold ReferenceExtendible GlobalReferenceExtendible reference
  rw [σ.consistent]

/-- Equal configurations have identical actual finite-reference recovery tests.
Proof arguments for the support inclusion do not affect the predicate. -/
theorem referenceExtendible_congr {q : FiniteLocalAxioms.Configuration Ω}
    (h : p=q) {V : Finset Ω} (hp : p.support⊆V) (hq : q.support⊆V)
    (σ : QState (Basis K V)) :
    p.ReferenceExtendible K σ hp ↔ q.ReferenceExtendible K σ hq := by
  subst q
  rfl

end ExtendibilityPaper.FiniteLocalAxioms.Configuration

namespace ExtendibilityPaper.Geometry.MicroRecipe.Configuration
open FiniteSystem
universe u v
variable {X : Type u} [MetricSpace X] [ProperSpace X]
variable (q : Configuration X) (H : AmbientSpinSystem.{u,v} X)
variable {W : Set X} (hW : Bornology.IsBounded W) (hfull : q.support ⊆ W)

private theorem finiteConfiguration_ext {Ω : Type*} [DecidableEq Ω]
    {p q : FiniteLocalAxioms.Configuration Ω}
    (hB : p.B=q.B) (hC : p.C=q.C) (hD : p.D=q.D) (hE : p.E=q.E) : p=q := by
  cases p
  cases q
  cases hB
  cases hC
  cases hD
  cases hE
  rfl

/-- All four finite regions agree literally with the original ambient
configuration once the entire support fits in the physical window. -/
theorem toFinite_regionSites_eq_ambientConfiguration :
    q.toFinite (H.regionSites W hW) H.position =
      q.ambientConfiguration H (hW.subset hfull) := by
  apply finiteConfiguration_ext
  · ext i
    simp only [toFinite_B,mem_sites,H.mem_regionSites,mem_ambientConfiguration_B]
    exact ⟨And.right,fun hi => ⟨hfull (q.B_subset_support hi),hi⟩⟩
  · ext i
    simp only [toFinite_C,mem_sites,H.mem_regionSites,mem_ambientConfiguration_C]
    exact ⟨And.right,fun hi => ⟨hfull (q.C_subset_support hi),hi⟩⟩
  · ext i
    simp only [toFinite_D,mem_sites,H.mem_regionSites,mem_ambientConfiguration_D]
    exact ⟨And.right,fun hi => ⟨hfull (q.D_subset_support hi),hi⟩⟩
  · ext i
    simp only [toFinite_E,mem_sites,H.mem_regionSites,mem_ambientConfiguration_E]
    exact ⟨And.right,fun hi => ⟨hfull (q.E_subset_support hi),hi⟩⟩

include hfull in
/-- The same full configuration is selected in any two containing bounded
windows; only the available reference density may differ. -/
theorem toFinite_regionSites_window_independent {V : Set X}
    (hV : Bornology.IsBounded V) (hVfull : q.support ⊆ V) :
    q.toFinite (H.regionSites W hW) H.position =
      q.toFinite (H.regionSites V hV) H.position := by
  rw [toFinite_regionSites_eq_ambientConfiguration q H hW hfull,
    toFinite_regionSites_eq_ambientConfiguration q H hV hVfull]

end ExtendibilityPaper.Geometry.MicroRecipe.Configuration

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteLocalAxioms.Configuration.ReferenceExtendible,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.GlobalReferenceExtendible,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.referenceExtendible_global_iff,
      ``ExtendibilityPaper.FiniteLocalAxioms.Configuration.referenceExtendible_congr,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.toFinite_regionSites_eq_ambientConfiguration,
      ``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.toFinite_regionSites_window_independent] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
