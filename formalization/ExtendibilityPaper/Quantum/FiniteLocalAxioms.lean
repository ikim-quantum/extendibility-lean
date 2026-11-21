import ExtendibilityPaper.Quantum.FiniteSystem
import ExtendibilityPaper.Quantum.LocalRecovery
import Lean.Util.CollectAxioms

/-!
# Finite-source local extendibility

Every reference is the actual BCDE marginal of the supplied finite state.
A configuration is tested only if its full support lies in the supplied
source. Restricting that source preserves every still-admitted test by
composition of genuine partial traces. No global extension is required.
-/

noncomputable section

namespace ExtendibilityPaper.FiniteLocalAxioms

open FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]

/-- Four genuinely disjoint physical regions. -/
structure Configuration (Ω : Type*) [DecidableEq Ω] where
  B : Finset Ω
  C : Finset Ω
  D : Finset Ω
  E : Finset Ω
  disjoint_BC : Disjoint B C
  disjoint_BD : Disjoint B D
  disjoint_BE : Disjoint B E
  disjoint_CD : Disjoint C D
  disjoint_CE : Disjoint C E
  disjoint_DE : Disjoint D E

namespace Configuration

def support (p : Configuration Ω) : Finset Ω := p.B ∪ (p.C ∪ (p.D ∪ p.E))
def input (p : Configuration Ω) : Finset Ω := p.B ∪ p.E
def output (p : Configuration Ω) : Finset Ω := p.B ∪ p.C

theorem input_subset (p : Configuration Ω) : p.input ⊆ p.support := by
  simp only [input, support, Finset.union_subset_iff]
  exact ⟨Finset.subset_union_left,
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)⟩

theorem output_subset (p : Configuration Ω) : p.output ⊆ p.support := by
  simp only [output, support, Finset.union_subset_iff]
  exact ⟨Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_right⟩

variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- The actual BE partial trace of the full BCDE system. -/
def inputReadout (p : Configuration Ω) : QChannel (Basis H p.support) (Basis H p.input) :=
  restriction (H := H) p.input_subset

/-- The actual BC partial trace of the full BCDE system. -/
def outputReadout (p : Configuration Ω) : QChannel (Basis H p.support) (Basis H p.output) :=
  restriction (H := H) p.output_subset

/-- Testing one actual configuration reference, including its D and E factors. -/
def Extendible (p : Configuration Ω) (σ : QState (Basis H p.support)) : Prop :=
  LocallyRecoverable σ (p.inputReadout H) (p.outputReadout H)

/-- Extract a configuration's reference from a finite physical source. -/
def reference (p : Configuration Ω) {V : Finset Ω} (h : p.support ⊆ V)
    (σ : QState (Basis H V)) : QState (Basis H p.support) := restrictState h σ

theorem reference_restrict (p : Configuration Ω) {V W : Finset Ω} (hWV : W ⊆ V)
    (hpW : p.support ⊆ W) (σ : QState (Basis H V)) :
    p.reference H hpW (restrictState hWV σ) = p.reference H (hpW.trans hWV) σ :=
  restrictState_trans hWV hpW σ

end Configuration

variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Finite-source A1′: every allowed configuration whose full support is
available is recoverable for the actual marginal of the supplied state. -/
def FinitePatchA1 (V : Finset Ω) (σ : QState (Basis H V))
    (Λ : Set (Configuration Ω)) : Prop :=
  ∀ p ∈ Λ, ∀ h : p.support ⊆ V, p.Extendible H (p.reference H h σ)

namespace FinitePatchA1

variable {H} {V W : Finset Ω} {σ : QState (Basis H V)}
variable {Λ Λ' : Set (Configuration Ω)}

/-- Restriction preserves all configuration tests remaining inside the source. -/
theorem restrict (hσ : FinitePatchA1 H V σ Λ) (hWV : W ⊆ V) :
    FinitePatchA1 H W (restrictState hWV σ) Λ := by
  intro p hp hpW
  rw [Configuration.reference_restrict]
  exact hσ p hp (hpW.trans hWV)

/-- Removing allowed configurations weakens the axiom. -/
theorem mono_family (hσ : FinitePatchA1 H V σ Λ) (hΛ : Λ' ⊆ Λ) :
    FinitePatchA1 H V σ Λ' := fun p hp hs => hσ p (hΛ hp) hs

/-- Only configurations with available full support affect the finite axiom. -/
theorem congr_admitted (h : ∀ p, p.support ⊆ V → (p ∈ Λ ↔ p ∈ Λ')) :
    FinitePatchA1 H V σ Λ ↔ FinitePatchA1 H V σ Λ' := by
  constructor
  · intro hσ p hp hs
    exact hσ p ((h p hs).mpr hp) hs
  · intro hσ p hp hs
    exact hσ p ((h p hs).mp hp) hs

/-- The chosen map works with every correlated extension of the admitted reference.
The spectator is arbitrary; no extension outside V is assumed to exist. -/
theorem exists_recovery (hσ : FinitePatchA1 H V σ Λ) (p : Configuration Ω)
    (hp : p ∈ Λ) (hs : p.support ⊆ V) :
    ∃ R : QChannel (Basis H p.input) (Basis H p.output),
      RecoveryFor (p.reference H hs σ) (p.inputReadout H) (p.outputReadout H) R :=
  hσ p hp hs

theorem recover_extension (hσ : FinitePatchA1 H V σ Λ) (p : Configuration Ω)
    (hp : p ∈ Λ) (hs : p.support ⊆ V) :
    ∃ R : QChannel (Basis H p.input) (Basis H p.output),
      ∀ (A : Type*) [Fintype A] [DecidableEq A]
        (ρ : QState (A × Basis H p.support)),
        Matrix.partialTraceLeft ρ.val = (p.reference H hs σ).val →
        (R.ancilla A).mapState ((p.inputReadout H).ancilla A |>.mapState ρ) =
          ((p.outputReadout H).ancilla A).mapState ρ := by
  obtain ⟨R, hR⟩ := hσ.exists_recovery p hp hs
  exact ⟨R, fun A _ _ ρ hρ => hR.on_state ρ hρ⟩

end FinitePatchA1

end ExtendibilityPaper.FiniteLocalAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.FiniteLocalAxioms.Configuration.reference_restrict,
      ``ExtendibilityPaper.FiniteLocalAxioms.FinitePatchA1.restrict,
      ``ExtendibilityPaper.FiniteLocalAxioms.FinitePatchA1.mono_family,
      ``ExtendibilityPaper.FiniteLocalAxioms.FinitePatchA1.recover_extension] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
