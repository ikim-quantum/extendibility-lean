import ExtendibilityPaper.MainLargeSmoothScales
import ExtendibilityPaper.Quantum.GeometricGlobalSource

/-!
# Restricting the global state to a finite recovery guard

These are reduction lemmas, not an independent recovery theorem.  Their
finite recovery callback is explicit.  Applying that callback to a literal
marginal of the supplied global state produces the original full BCDE
reference, by the defining consistency equation of `GlobalState`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace ExtendibilityPaper.MainLargeSmoothGlobalReduction
open Geometry Geometry.MicroRecipe

universe u v

section Metric
variable {E : Type u} [MetricSpace E] [ProperSpace E]

/-- A recovery theorem for one bounded finite source applies to the literal
restriction of an existing global state.  The target is its unchanged full
configuration marginal, with any supplied proof of boundedness. -/
theorem extendible_of_finite_source
    (H : AmbientSpinSystem.{u,v} E) (g : GlobalState H.siteBasis)
    (Γ : Set (Configuration E)) (q : Configuration E)
    (hq : Bornology.IsBounded q.support)
    {V : Set E} (hV : Bornology.IsBounded V) (hqV : q.support ⊆ V)
    (hglobal : GlobalSource.IsExtendible g Γ)
    (hfinite : ∀ σ : H.RegionState V hV,
      FiniteSource.IsExtendible hV σ Γ →
        (q.ambientConfiguration H (hV.subset hqV)).Extendible H.siteBasis
          (FiniteSource.reference hV σ q hqV)) :
    (q.ambientConfiguration H hq).Extendible H.siteBasis
      (g.state (q.ambientConfiguration H hq).support) := by
  have h := hfinite (g.state (H.regionSites V hV)) (hglobal.finiteSource hV)
  dsimp only [FiniteSource.reference] at h
  rw [g.consistent] at h
  exact h

end Metric

section Ambient
variable {d : ℕ}

/-- A finite guard may be chosen from the geometry before the state.  The
global adapter uses that guard itself as its finite data domain. -/
theorem extendible_of_finite_guard
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
    (Γ : Set (Configuration (Ambient d))) (q : Configuration (Ambient d))
    (hq : Bornology.IsBounded q.support)
    (hglobal : GlobalSource.IsExtendible g Γ)
    (hfinite : ∃ G : ℝ, 0 < G ∧ ∃ hsupport : q.support ⊆ Metric.closedBall 0 G,
      ∀ (U : Set (Ambient d)) (hU : Bornology.IsBounded U)
        (hguard : Metric.closedBall 0 G ⊆ U) (σ : H.RegionState U hU),
        FiniteSource.IsExtendible hU σ Γ →
          (q.ambientConfiguration H (hU.subset (hsupport.trans hguard))).Extendible
            H.siteBasis (FiniteSource.reference hU σ q (hsupport.trans hguard))) :
    (q.ambientConfiguration H hq).Extendible H.siteBasis
      (g.state (q.ambientConfiguration H hq).support) := by
  obtain ⟨G, _hG, hsupport, hfinite⟩ := hfinite
  exact extendible_of_finite_source H g Γ q hq Metric.isBounded_closedBall hsupport
    hglobal (hfinite _ Metric.isBounded_closedBall (Set.Subset.refl _))

/-- The large-smooth dimension-only hypotheses imply exactly the scales
accepted by the finite guarded theorem.  The latter remains an explicit
callback, to be supplied by the actual geometric and quantum construction.
Its guard is chosen before the microscopic scales and all spin systems. -/
theorem extendible_of_finite_guard_at_scales
    (q : Configuration (Ambient d)) (hq : Bornology.IsBounded q.support)
    {a R r micro : ℝ} (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ MainLargeSmoothScales.microscopic d * r)
    (hthick : MainLargeSmoothScales.thicknessMultiplier d * r ≤ a)
    (hreach : MainLargeSmoothScales.reachMultiplier d * a ≤ R)
    (hfinite : 0 < a → a ≤ R / 4 →
      ∃ G : ℝ, 0 < G ∧ ∃ hsupport : q.support ⊆ Metric.closedBall 0 G,
        ∀ (r : ℝ) (_hr : 0 < r)
          (_hscale : r ≤ (MainScales.constants d).macroscopic *
            regularCompatibleTameRadius d a)
          (micro : ℝ) (_hmicro : 0 < micro)
          (_hsmall : micro ≤ (MainScales.constants d).microscopic * r)
          (H : AmbientSpinSystem.{0,u} (Ambient d))
          (U : Set (Ambient d)) (hU : Bornology.IsBounded U)
          (hguard : Metric.closedBall 0 G ⊆ U) (σ : H.RegionState U hU),
          FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
            (q.ambientConfiguration H (hU.subset (hsupport.trans hguard))).Extendible
              H.siteBasis (FiniteSource.reference hU σ q (hsupport.trans hguard)))
    (H : AmbientSpinSystem.{0,u} (Ambient d)) (g : GlobalState H.siteBasis)
    (hglobal : MicroExtendible H g micro r) :
    (q.ambientConfiguration H hq).Extendible H.siteBasis
      (g.state (q.ambientConfiguration H hq).support) := by
  obtain ⟨G, hG, hsupport, hfinite⟩ := hfinite
    (MainLargeSmoothScales.thickness_pos hr hthick)
    (MainLargeSmoothScales.thickness_le_quarter hreach)
  apply extendible_of_finite_guard H g (standardScheduledConfigurations d micro r)
    q hq hglobal
  exact ⟨G, hG, hsupport, hfinite r hr
    (MainLargeSmoothScales.macroscopic_bound hr hthick) micro hmicro hsmall H⟩

end Ambient
end ExtendibilityPaper.MainLargeSmoothGlobalReduction

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.MainLargeSmoothGlobalReduction.extendible_of_finite_source,
      ``ExtendibilityPaper.MainLargeSmoothGlobalReduction.extendible_of_finite_guard,
      ``ExtendibilityPaper.MainLargeSmoothGlobalReduction.extendible_of_finite_guard_at_scales] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
