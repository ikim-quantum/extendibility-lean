import ExtendibilityPaper.Quantum.BallConstraints
import Lean.Util.CollectAxioms

/-!
# Local ball data from a finite physical source

Only original-radius balls geometrically contained in the supplied bounded
domain are admitted. The resulting data and extendibility tests are literal
restrictions of the finite density matrix; no global extension is introduced.
-/
noncomputable section
namespace ExtendibilityPaper
open FiniteSystem FiniteLocalAxioms
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U V : Set E} {R : ℝ}

namespace BallDataOn

/-- A finite source supplies exactly the local data balls lying in its domain. -/
def ofFiniteState (hV : Bornology.IsBounded V) (σ : H.RegionState V hV) :
    BallDataOn H V R where
  state c hc := (H.restriction Metric.isBounded_ball hV hc).mapState σ
  overlap c d hc hd := by
    rw [H.restriction_trans, H.restriction_trans]

theorem ofFiniteState_finiteMarginal (hV : Bornology.IsBounded V)
    (σ : H.RegionState V hV) (t : Finset H.Site) (c : E)
    (hc : Metric.ball c R ⊆ V)
    (ht : t ⊆ H.regionSites (Metric.ball c R) Metric.isBounded_ball) :
    (ofFiniteState (H := H) (V := V) (R := R) hV σ).finiteMarginal t c hc ht =
      restrictState (H := H.siteBasis)
        (ht.trans (H.regionSites_mono Metric.isBounded_ball hV hc)) σ := by
  simpa only [finiteMarginal, ofFiniteState, AmbientSpinSystem.restriction, restrictState]
    using restrictState_trans (H := H.siteBasis)
    (s := H.regionSites V hV)
    (t := H.regionSites (Metric.ball c R) Metric.isBounded_ball) (u := t)
    (H.regionSites_mono Metric.isBounded_ball hV hc) ht σ

/-- Finite-source A1 supplies admitted local extendibility, without extending
the finite state or enlarging the domain of its supplied ball data. -/
theorem ofFiniteState_isExtendible (hV : Bornology.IsBounded V)
    (σ : H.RegionState V hV) {Λ : Set (Configuration H.Site)}
    (hσ : FinitePatchA1 H.siteBasis (H.regionSites V hV) σ Λ) :
    (ofFiniteState (H := H) (V := V) (R := R) hV σ).IsExtendible Λ := by
  intro p hp c hc hs
  rw [ofFiniteState_finiteMarginal]
  exact hσ p hp _

/-- Restricting the physical domain preserves every still-admitted test. -/
theorem isExtendible_restrictDomain (data : BallDataOn H U R)
    {Λ : Set (Configuration H.Site)} (hdata : data.IsExtendible Λ)
    (hVU : V ⊆ U) : (data.restrictDomain V hVU).IsExtendible Λ := by
  intro p hp c hc hs
  exact hdata p hp c (hc.trans hVU) hs

/-- Reducing the family of microscopic tests preserves extendibility. -/
theorem IsExtendible.mono_family {data : BallDataOn H U R}
    {Λ Λ' : Set (Configuration H.Site)} (hdata : data.IsExtendible Λ)
    (hΛ : Λ' ⊆ Λ) : data.IsExtendible Λ' := by
  intro p hp c hc hs
  exact hdata p (hΛ hp) c hc hs

end BallDataOn
end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.BallDataOn.ofFiniteState,
      ``ExtendibilityPaper.BallDataOn.ofFiniteState_finiteMarginal,
      ``ExtendibilityPaper.BallDataOn.ofFiniteState_isExtendible,
      ``ExtendibilityPaper.BallDataOn.isExtendible_restrictDomain] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
