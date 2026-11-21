import ExtendibilityPaper.Quantum.MicroRecipeAdmission

/-!
# Restricting the radius of everywhere-defined ball data

Every smaller data ball is an actual marginal of the original concentric
data ball. Full overlap consistency, all smaller reference densities, and
extendibility of every geometrically enclosed recipe are retained. This
construction is restricted to data on the entire ambient space; it does
not introduce new admitted centers for data on a finite physical domain.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.BallData

open FiniteSystem Geometry.MicroRecipe

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {R Q : ℝ}
variable (data : BallData H R)

/-- Smaller-radius data are literal partial traces of the supplied data. -/
def restrictRadius (hQR : Q ≤ R) : BallData H Q where
  state c _ := data.reference Q hQR c (subset_univ _)
  overlap c d _ _ := data.reference_overlap hQR hQR c d (subset_univ _) (subset_univ _)

/-- Finite marginals below the new radius retain their original values. -/
theorem restrictRadius_finiteMarginal (hQR : Q ≤ R) (t : Finset H.Site) (c : E)
    (hc : ball c Q ⊆ Set.univ)
    (ht : t ⊆ H.regionSites (ball c Q) Metric.isBounded_ball) :
    (data.restrictRadius hQR).finiteMarginal t c hc ht =
      data.finiteMarginal t c (subset_univ _)
        (ht.trans (H.regionSites_mono _ _ (ball_subset_ball hQR))) := by
  apply QState.ext
  exact restriction_comp (H := H.siteBasis)
    (s := H.regionSites (ball c R) Metric.isBounded_ball)
    (t := H.regionSites (ball c Q) Metric.isBounded_ball) (u := t)
    (H.regionSites_mono _ _ (ball_subset_ball hQR)) ht (data.state c (subset_univ _)).val

/-- All bounded-region references enclosed in the new data ball agree. -/
theorem restrictRadius_regionReference (hQR : Q ≤ R) (V : Set E)
    (hV : Bornology.IsBounded V) (c : E) (hc : ball c Q ⊆ Set.univ)
    (hVc : V ⊆ ball c Q) :
    (data.restrictRadius hQR).regionReference V hV c hc hVc =
      data.regionReference V hV c (subset_univ _) (hVc.trans (ball_subset_ball hQR)) :=
  restrictRadius_finiteMarginal data hQR _ c hc (H.regionSites_mono _ _ hVc)

/-- In particular, the prescribed small reference states are unchanged. -/
theorem restrictRadius_reference (hQR : Q ≤ R) {r : ℝ} (hrQ : r ≤ Q)
    (c : E) (hc : ball c Q ⊆ Set.univ) :
    (data.restrictRadius hQR).reference r hrQ c hc =
      data.reference r (hrQ.trans hQR) c (subset_univ _) :=
  restrictRadius_regionReference data hQR _ Metric.isBounded_ball c hc (ball_subset_ball hrQ)

/-- Complete recipe-support references are preserved, including all joint
correlations; only the chosen enclosing data ball has changed radius. -/
theorem restrictRadius_recipeReference (hQR : Q ≤ R)
    (q : Configuration E) (c : E) (hc : ball c Q ⊆ Set.univ)
    (hgeom : q.support ⊆ ball c Q) :
    Admission.reference (data.restrictRadius hQR) q c hc hgeom =
      Admission.reference data q c (subset_univ _) (hgeom.trans (ball_subset_ball hQR)) :=
  restrictRadius_finiteMarginal data hQR _ c hc
    (q.ambientConfiguration_support_subset H (Admission.supportBounded hgeom)
      Metric.isBounded_ball hgeom)

set_option backward.isDefEq.respectTransparency false in
/-- Original geometric extendibility implies geometric extendibility of
the smaller data, with its complete unchanged physical support reference. -/
theorem restrictRadius_extendible (hQR : Q ≤ R) {Γ : Set (Configuration E)}
    (hdata : Admission.IsReferenceExtendible data Γ) :
    Admission.IsReferenceExtendible (data.restrictRadius hQR) Γ := by
  dsimp only [Admission.IsReferenceExtendible] at hdata ⊢
  intro q hq c hc hgeom
  let cfg := q.ambientConfiguration H (Admission.supportBounded hgeom)
  have href := restrictRadius_recipeReference data hQR q c hc hgeom
  have h : cfg.Extendible H.siteBasis
      (Admission.reference data q c (subset_univ _) (hgeom.trans (ball_subset_ball hQR))) :=
    hdata q hq c (subset_univ _) (hgeom.trans (ball_subset_ball hQR))
  exact (congrArg (cfg.Extendible H.siteBasis) href).mpr h

end ExtendibilityPaper.BallData

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.BallData.restrictRadius,
      ``ExtendibilityPaper.BallData.restrictRadius_finiteMarginal,
      ``ExtendibilityPaper.BallData.restrictRadius_regionReference,
      ``ExtendibilityPaper.BallData.restrictRadius_reference,
      ``ExtendibilityPaper.BallData.restrictRadius_recipeReference,
      ``ExtendibilityPaper.BallData.restrictRadius_extendible] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
