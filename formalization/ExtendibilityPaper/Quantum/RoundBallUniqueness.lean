import ExtendibilityPaper.Quantum.RoundBallStateFamily
import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit
import ExtendibilityPaper.Quantum.ImmersedBranchSeed
import ExtendibilityPaper.Quantum.RoundBallCircuit
import ExtendibilityPaper.Geometry.RoundBallGrowthTranslated

/-!
# A reference seed determines an actual round-ball information convex

The initial closed ball is strictly smaller than the tested open reference
ball. The completed source includes all boundary sites, and the outer
witness retains exactly the strict two-reference-radius convention.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.RoundBallUniqueness

open Geometry Geometry.MicroRecipe ImmersedConstraints RoundBallStateFamily

universe u
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {U : Set (Ambient d)} {dataR : ℝ} (data : BallDataOn H U dataR)
variable (center : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)

/-- The original radius-r reference is genuinely among the tests on the
strict outer witness, also at the smallest visible radius S=r. -/
def seedQuery (hadmit : ball center dataR ⊆ U) :
    ReferenceQuery (source H center S r hr hrS) U (witness r) dataR r where
  center := center
  branch := RoundBallSource.ballSection H center S (hr.trans_le hrS) (3*r)
    (by linarith) center r (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  patch_subset := by
    rw [RoundBallSource.ballSection_patch, witness_eq_physical H center S r hr hrS]
    exact preimage_mono (ball_subset_ball (by linarith))
  data_admitted := hadmit

/-- A closed seed lying strictly inside the reference radius has its
entire marginal fixed, including any spins on its own boundary. -/
theorem seedRegion_subset_queryPatch (hadmit : ball center dataR ⊆ U)
    {t : ℝ} (htr : t < r) :
    (source H center S r hr hrS).map ⁻¹' closedBall center t ⊆
      (seedQuery (H := H) center S r hr hrS hadmit).branch.patch := by
  change _ ⊆ (RoundBallSource.ballSection H center S (hr.trans_le hrS) (3*r)
    _ center r _).patch
  rw [RoundBallSource.ballSection_patch]
  exact preimage_mono (closedBall_subset_ball htr)

/-- The actual compiled source circuit suffices for round uniqueness. This
lemma isolates the remaining geometric construction from the quantum proof. -/
theorem rawSet_subsingleton_of_sourceCircuit {Γ : Set (Configuration (Ambient d))}
    {t : ℝ} (htr : t < r) (hadmit : ball center dataR ⊆ U) (hrR : r ≤ dataR)
    (hdata : Admission.IsReferenceExtendible data Γ)
    (c : (admittedRecipeFamily (source H center S r hr hrS) data (witness r) r Γ).SourceLayerCircuit
      ((source H center S r hr hrS).map ⁻¹' closedBall center t) (visible r)) :
    (rawSet data center S r hr hrS hrR).Subsingleton :=
  c.seed_output_subsingleton (seedQuery (H := H) center S r hr hrS hadmit)
    (seedRegion_subset_queryPatch (H := H) center S r hr hrS hadmit htr) hrR hdata

/-- The same uniqueness statement in the original manuscript occurrence
coordinates; the reindexing channels are exact inverses. -/
theorem stateSet_subsingleton_of_sourceCircuit {Γ : Set (Configuration (Ambient d))}
    {t : ℝ} (htr : t < r) (hadmit : ball center dataR ⊆ U) (hrR : r ≤ dataR)
    (hdata : Admission.IsReferenceExtendible data Γ)
    (c : (admittedRecipeFamily (source H center S r hr hrS) data (witness r) r Γ).SourceLayerCircuit
      ((source H center S r hr hrS).map ⁻¹' closedBall center t) (visible r)) :
    (stateSet data center S r hr hrS hrR).Subsingleton := by
  intro ρ hρ σ hσ
  have he := rawSet_subsingleton_of_sourceCircuit data center S r hr hrS htr hadmit hrR hdata c hρ hσ
  have h := congrArg (toOriginal H center S r hr hrS).mapState he
  simpa only [toOriginal_fromOriginal] using h

/-- A physical reconstruction circuit with actual canonical recipes on
admitted reference balls compiles directly into the round uniqueness proof. -/
theorem stateSet_subsingleton_of_physicalCircuit {Γ : Set (Configuration (Ambient d))}
    {t : ℝ} (htr : t < r) (hadmit : ball center dataR ⊆ U) (hrR : r ≤ dataR)
    (hdata : Admission.IsReferenceExtendible data Γ)
    {C : Geometry.Circuit (Ambient d)}
    (hC : C.Transforms (closedBall center t) (closedBall center S))
    (hp : RoundBallSource.HasPhysicalRecipeProvenance U (ball center (S+2*r))
      dataR r Γ C) :
    (stateSet data center S r hr hrS hrR).Subsingleton := by
  let c : (admittedRecipeFamily (source H center S r hr hrS) data (witness r) r Γ).SourceLayerCircuit
      ((source H center S r hr hrS).map ⁻¹' closedBall center t) (visible r) := by
    rw [witness_eq_physical H center S r hr hrS, visible_eq_physical H center S r hr hrS]
    exact RoundBallSource.compilePhysicalCircuit H center S (hr.trans_le hrS) (3*r)
      (by linarith) data
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hC hp
      (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith))
  exact stateSet_subsingleton_of_sourceCircuit data center S r hr hrS htr hadmit hrR hdata c

/-- Actual round uniqueness at the origin: the geometric circuit is
constructed from the dimension-only microscopic budget, rather than
assumed. In a restricted data domain the full reference-data buffer is
required throughout the strict outer witness. -/
theorem stateSet_subsingleton_zero (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ ball (0 : Ambient d) (S+2*r), ball x dataR ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    (stateSet data 0 S r hr hrS hrR).Subsingleton := by
  obtain ⟨_,hseed,_,C,_,hC,hgate⟩ :=
    Geometry.RoundBall.exists_standard_growth_circuit hr hrS hmicro hmicroMax
  apply stateSet_subsingleton_of_physicalCircuit data 0 S r hr hrS hseed
    (hbuffer 0 (mem_ball_self (by linarith))) hrR hdata hC
  intro L hL i
  obtain ⟨cfg,hcfg,he,q,_,hsupport,hball⟩ := hgate L hL i
  exact ⟨cfg,hcfg,he.symm,q,hsupport,hball,hbuffer q (hball (mem_ball_self hr))⟩

/-- Round-ball uniqueness with buffered domain-local data, at every center
and every visible radius at least the reference radius. All geometric and
quantum reconstruction ingredients are constructed from the stated inputs. -/
theorem stateSet_subsingleton_on (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ ball center (S+2*r), ball x dataR ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    (stateSet data center S r hr hrS hrR).Subsingleton := by
  obtain ⟨_,hseed,_,C,_,hC,hgate⟩ :=
    Geometry.RoundBall.exists_standard_growth_circuit_center center hr hrS hmicro hmicroMax
  apply stateSet_subsingleton_of_physicalCircuit data center S r hr hrS hseed
    (hbuffer center (mem_ball_self (by linarith))) hrR hdata hC
  intro L hL i
  obtain ⟨cfg,hcfg,he,q,_,hsupport,hball⟩ := hgate L hL i
  exact ⟨cfg,hcfg,he.symm,q,hsupport,hball,hbuffer q (hball (mem_ball_self hr))⟩

/-- Unrestricted local data: a round ball has at most one information-convex
state. No existence of a consistent outer witness is assumed. -/
theorem stateSet_subsingleton (data : BallData H dataR) (center : Ambient d)
    (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S) (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    (stateSet data center S r hr hrS hrR).Subsingleton :=
  stateSet_subsingleton_on data center S r hr hrS hrR hmicro hmicroMax
    (fun _ _ => subset_univ _) hdata

/-- The uniqueness theorem in the completed source's literal visible
coordinates, for restricting witnesses on larger immersed sources. -/
theorem rawSet_subsingleton_on (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ ball center (S+2*r), ball x dataR ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    (rawSet data center S r hr hrS hrR).Subsingleton := by
  intro ρ hρ σ hσ
  let iso := coordinateIso data center S r hr hrS hrR
  have he := stateSet_subsingleton_on data center S r hr hrS hrR hmicro hmicroMax
    hbuffer hdata (iso.forward_mem ρ hρ) (iso.forward_mem σ hσ)
  have h := congrArg (fromOriginal H center S r hr hrS).mapState he
  exact (iso.backward_forward ρ hρ).symm.trans (h.trans (iso.backward_forward σ hσ))

end ExtendibilityPaper.RoundBallUniqueness

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.RoundBallUniqueness.seedQuery,
      ``ExtendibilityPaper.RoundBallUniqueness.seedRegion_subset_queryPatch,
      ``ExtendibilityPaper.RoundBallUniqueness.rawSet_subsingleton_of_sourceCircuit,
      ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_of_sourceCircuit,
      ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_of_physicalCircuit,
      ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_zero,
      ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton_on,
      ``ExtendibilityPaper.RoundBallUniqueness.stateSet_subsingleton,
      ``ExtendibilityPaper.RoundBallUniqueness.rawSet_subsingleton_on] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
