import ExtendibilityPaper.Quantum.ImmersedBranchSites
import ExtendibilityPaper.Quantum.ImmersedConstraints
import ExtendibilityPaper.Quantum.BallConstraints
import ExtendibilityPaper.Quantum.PatchReplacement

/-!
# Microscopic constraints inherited on immersed branches

Each microscopic configuration lies in one explicitly selected ball branch.
Its reference is the actual partial trace of that branch's supplied state.
A witness satisfying all ball tests therefore satisfies these configuration
tests. This construction assumes neither the existence of such a witness nor
global injectivity of the immersed source.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

open FiniteSystem FiniteLocalAxioms

universe u v w

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable {s : Source H P} {U : Set E} {R r : ℝ} {W : Set P}
variable {data : BallDataOn H U R}

/-- An admitted physical configuration together with its particular source
branch. Two different branches give distinct source configurations. -/
structure ConfigurationFamily (s : Source H P) (data : BallDataOn H U R)
    (W : Set P) (r : ℝ) (Λ : Set (Configuration H.Site)) (ι : Type*) where
  query : ι → ReferenceQuery s U W R r
  configuration : ι → Configuration H.Site
  allowed : ∀ i, configuration i ∈ Λ
  enclosed : ∀ i, (configuration i).support ⊆
    H.regionSites (Metric.ball (query i).center r) Metric.isBounded_ball

namespace ConfigurationFamily

variable {Λ : Set (Configuration H.Site)} {ι : Type*}
variable (F : ConfigurationFamily s data W r Λ ι)

def occurrenceConfiguration (i : ι) : Configuration s.Occurrence :=
  (F.query i).branch.pullConfiguration (F.configuration i)

def patch (i : ι) : Finset s.Occurrence :=
  (F.query i).branch.pullSites (F.configuration i).support

theorem patch_subset_branch (i : ι) : F.patch i ⊆ s.regionSites (F.query i).branch.patch :=
  (F.query i).branch.pullSites_subset _

theorem patch_subset (i : ι) : F.patch i ⊆ s.regionSites W :=
  (F.patch_subset_branch i).trans (s.regionSites_mono (F.query i).patch_subset)

/-- This is a restriction of the supplied ball-branch density matrix. -/
def reference (hr : r ≤ R) (i : ι) : QState (Basis s.localBasis (F.patch i)) :=
  restrictState (H := s.localBasis) (F.patch_subset_branch i)
    ((F.query i).branch.reference data hr (F.query i).data_admitted)

def constraints (hr : r ≤ R) : LocalConstraints s.localBasis (s.regionSites W) ι where
  patch := F.patch
  patch_subset := F.patch_subset
  reference := F.reference hr

@[simp] theorem occurrenceConfiguration_support (i : ι) :
    (F.occurrenceConfiguration i).support = F.patch i :=
  (F.query i).branch.pullConfiguration_support _

@[simp] theorem occurrenceConfiguration_input (i : ι) :
    (F.occurrenceConfiguration i).input =
      (F.query i).branch.pullSites (F.configuration i).input :=
  (F.query i).branch.pullConfiguration_input _

@[simp] theorem occurrenceConfiguration_output (i : ι) :
    (F.occurrenceConfiguration i).output =
      (F.query i).branch.pullSites (F.configuration i).output :=
  (F.query i).branch.pullConfiguration_output _

/-- Every actual ball-consistent witness passes all of these microscopic
tests by composition of literal partial traces. -/
theorem consistent_of_ball_consistent (hr : r ≤ R) (ρ : s.RegionState W)
    (hρ : IsConsistentOn s data W r hr ρ) : (F.constraints hr).IsConsistent ρ := by
  intro i
  have hq := hρ (F.query i)
  have hh := congrArg (restrictState (H := s.localBasis) (F.patch_subset_branch i)) hq
  apply QState.ext
  exact (restriction_comp (H := s.localBasis) (s := s.regionSites W)
    (t := s.regionSites (F.query i).branch.patch) (u := F.patch i)
    (s.regionSites_mono (F.query i).patch_subset) (F.patch_subset_branch i) ρ.val).symm.trans
      (congrArg QState.val hh)

theorem witnessStates_subset (hr : r ≤ R) :
    (ImmersedConstraints.constraints s data W r hr).witnessStates ⊆
      (F.constraints hr).witnessStates :=
  fun ρ hρ => F.consistent_of_ball_consistent hr ρ hρ

theorem informationConvex_subset (V : Set P) (hVW : V ⊆ W) (hr : r ≤ R) :
    informationConvexOn s data V W hVW r hr ⊆
      (F.constraints hr).informationConvex (s.regionSites_mono hVW) := by
  rintro ρ ⟨σ, hσ, hread⟩
  exact ⟨σ, F.consistent_of_ball_consistent hr σ hσ, hread⟩

end ConfigurationFamily

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.reference,
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.consistent_of_ball_consistent,
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.witnessStates_subset,
      ``ExtendibilityPaper.ImmersedConstraints.ConfigurationFamily.informationConvex_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
