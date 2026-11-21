import ExtendibilityPaper.SectionEleven.Mobility
import ExtendibilityPaper.SectionTen.InteractionRangeInfimum

/-! Proposition 11.1 at the interaction range of the physical Hamiltonian.
Identity constraints on arbitrarily distant sites do not affect either
local topological quantum order or zero energy outside an excitation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Topology
namespace ExtendibilityPaper.SectionEleven
open Geometry TameParameterSpace TameRelative RoundAnnulus WorkingCollar
open FiniteSystem SectionTen TameStateFamily Geometry.MicroRecipe

universe u
variable {d : ℕ} [NeZero d] {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {ι : Type*} (K : LocalHamiltonian H.siteBasis ι)
variable {σ ρ : GlobalState H.siteBasis} {micro r R : ℝ}

/-- The canonical expansion range of Section 10 suffices in Proposition
11.1, even if the distances within the nonzero terms have no maximum. -/
theorem mobility_of_interactionRange (c₀ c₁ : Ambient d) (radius buffer : ℝ) (hRad : R ≤ radius)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hdata : Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U := univ) (R := R) σ)
      (standardScheduledConfigurations d micro r))
    (hfinite : (K.expansionRadii H.position).Nonempty)
    (hrange : sInf (K.expansionRadii H.position) < r)
    (hrb : r ≤ buffer) (hltqo : ∀ c : Ambient d, K.LTQO
      (H.regionSites_mono isBounded_ball isBounded_ball (ball_subset_ball (x := c) hrb)))
    (hσ : ZeroOutside K ∅ σ)
    (hρ : ZeroOutside K (H.regionSites (closedBall c₀ radius) isBounded_closedBall) ρ) :
    ∃ L : ℝ, closedBall c₀ radius ⊆ closedBall c₀ L ∧
      closedBall c₁ radius ⊆ closedBall c₀ L ∧
      ∃ Φ : QChannel (H.RegionBasis (closedBall c₀ L) isBounded_closedBall)
          (H.RegionBasis (closedBall c₀ L) isBounded_closedBall),
        ZeroOutside K (H.regionSites (closedBall c₁ radius) isBounded_closedBall) (applyLocal Φ ρ) := by
  let active : LocalHamiltonian H.siteBasis {j : ι // K.Q j ≠ 1} := {
    support := fun j => K.support j.val
    Q := fun j => K.Q j.val
    projection := fun j => K.projection j.val }
  have inside {W : Finset H.Site} (τ : QState (Basis H.siteBasis W)) :
      active.ZeroEnergy τ → K.ZeroEnergy τ := by
    intro ground j hj
    by_cases one : K.Q j = 1
    · rw [one,one_mul]
    · exact ground ⟨j,one⟩ hj
  have outside (X : Finset H.Site) (τ : GlobalState H.siteBasis) :
      ZeroOutside active X τ ↔ ZeroOutside K X τ := by
    constructor
    · intro ground j hj
      by_cases one : K.Q j = 1
      · rw [one,one_mul]
      · exact ground ⟨j,one⟩ hj
    · exact fun ground j hj => ground j.val hj
  have bound := (K.infimum_expansionRadii_isLeast H.position hfinite).1.2
  obtain ⟨L,hX,hY,channel,ground⟩ := mobility active c₀ c₁ radius buffer hRad hr hmicro
    hsmall hscale hdata (fun j x hx y hy => (bound j.val j.property x hx y hy).trans_lt hrange)
    hrb (fun c τ τ' hτ hτ' => hltqo c τ τ' (inside τ hτ) (inside τ' hτ'))
    ((outside _ σ).mpr hσ) ((outside _ ρ).mpr hρ)
  exact ⟨L,hX,hY,channel,(outside _ _).mp ground⟩

end ExtendibilityPaper.SectionEleven
#print axioms ExtendibilityPaper.SectionEleven.mobility_of_interactionRange
