import ExtendibilityPaper.Quantum.GeometricFiniteSource
import ExtendibilityPaper.Geometry.TameGrowthScheduleProvenance

/-! One geometric microscopic axiom for an existing global state. Every
configuration is tested on its complete finite BCDE marginal, with the
purification-based recovery predicate unchanged. The adapters only restrict
this supplied state; they do not extend finite data to a global state. -/
noncomputable section
namespace ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource
open FiniteSystem
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}

/-- Full-reference geometric extendibility for the given compatible family
of finite positive density matrices. -/
def IsExtendible (g : GlobalState H.siteBasis) (Γ : Set (Configuration E)) : Prop :=
  ∀ q ∈ Γ, ∀ hq : Bornology.IsBounded q.support,
    (q.ambientConfiguration H hq).Extendible H.siteBasis
      (g.state (q.ambientConfiguration H hq).support)

namespace IsExtendible
variable {g : GlobalState H.siteBasis} {Γ Δ : Set (Configuration E)}

theorem mono (h : IsExtendible g Γ) (hΔ : Δ ⊆ Γ) : IsExtendible g Δ :=
  fun q hq hbounded => h q (hΔ hq) hbounded

/-- The supplied global state restricted to any bounded physical source
satisfies exactly the still-admitted finite-source tests. -/
theorem finiteSource (h : IsExtendible g Γ) {V : Set E} (hV : Bornology.IsBounded V) :
    FiniteSource.IsExtendible hV (g.state (H.regionSites V hV)) Γ := by
  intro q hq hgeom
  dsimp only [FiniteSource.reference]
  rw [g.consistent]
  exact h q hq (hV.subset hgeom)

/-- Only data balls wholly admitted by U are used, at any specified radius.
All their microscopic references remain literal marginals of the same g. -/
theorem ofGlobalState (h : IsExtendible g Γ) (R : ℝ) (U : Set E) :
    Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U:=U) (R:=R) g) Γ := by
  intro q hq c hc hgeom
  dsimp only [Admission.reference,Configuration.ambientReference]
  rw [BallDataOn.ofGlobalState_finiteMarginal]
  exact h q hq (Admission.supportBounded hgeom)

end IsExtendible
end ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource

namespace ExtendibilityPaper
open Geometry Geometry.MicroRecipe
universe u
variable {d : ℕ} (H : AmbientSpinSystem.{0,u} (Ambient d))

/-- The shared scheduled microscopic hypothesis in every ambient dimension.
Its exact full-configuration recovery test is `GlobalSource.IsExtendible`. -/
abbrev MicroExtendible (g : GlobalState H.siteBasis) (micro r : ℝ) : Prop :=
  GlobalSource.IsExtendible g (standardScheduledConfigurations d micro r)

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.IsExtendible.mono,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.IsExtendible.finiteSource,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.IsExtendible.ofGlobalState,
      ``ExtendibilityPaper.MicroExtendible] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
