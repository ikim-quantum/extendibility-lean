import ExtendibilityPaper.Quantum.BallData
import ExtendibilityPaper.Quantum.FiniteLocalAxioms
import ExtendibilityPaper.Quantum.LocalConstraints

/-!
# From admitted ball data to finite witness constraints

The radius-R data host remains explicit for every local reference. A family
of reference balls or microscopic patches can be constrained simultaneously,
but the construction does not assert that a positive witness exists.
-/
noncomputable section
namespace ExtendibilityPaper
open FiniteSystem FiniteLocalAxioms
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {U : Set E} {R r : ℝ}

namespace BallDataOn
variable (data : BallDataOn H U R)

/-- Microscopic extendibility is tested on the actual supplied local reference,
only when its full support fits an admitted original data ball. -/
def IsExtendible (Λ : Set (Configuration H.Site)) : Prop :=
  ∀ p ∈ Λ, ∀ (c : E) (hc : Metric.ball c R ⊆ U)
    (hp : p.support ⊆ H.regionSites (Metric.ball c R) Metric.isBounded_ball),
      p.Extendible H.siteBasis (data.finiteMarginal p.support c hc hp)

/-- An explicitly admitted finite family of smaller reference balls. Geometry
must supply the admissible query family; site containment alone is not used
to assert geometric ball containment. -/
structure ReferenceBallFamily (data : BallDataOn H U R)
    (W : Finset H.Site) (r : ℝ) (ι : Type*) where
  center : ι → E
  data_admitted : ∀ i, Metric.ball (center i) R ⊆ U
  sites_available : ∀ i, H.regionSites (Metric.ball (center i) r) Metric.isBounded_ball ⊆ W

def referenceConstraints {W : Finset H.Site} {ι : Type*}
    (F : data.ReferenceBallFamily W r ι) (hr : r ≤ R) : LocalConstraints H.siteBasis W ι where
  patch i := H.regionSites (Metric.ball (F.center i) r) Metric.isBounded_ball
  patch_subset := F.sites_available
  reference i := data.reference r hr (F.center i) (F.data_admitted i)

/-- A family of actual configuration references inside one finite witness host. -/
structure ConfigurationFamily (data : BallDataOn H U R)
    (W : Finset H.Site) (Λ : Set (Configuration H.Site))
    (ι : Type*) where
  configuration : ι → Configuration H.Site
  allowed : ∀ i, configuration i ∈ Λ
  available : ∀ i, (configuration i).support ⊆ W
  center : ι → E
  data_admitted : ∀ i, Metric.ball (center i) R ⊆ U
  enclosed : ∀ i, (configuration i).support ⊆
    H.regionSites (Metric.ball (center i) R) Metric.isBounded_ball

def configurationConstraints {W : Finset H.Site} {Λ : Set (Configuration H.Site)}
    {ι : Type*} (F : data.ConfigurationFamily W Λ ι) : LocalConstraints H.siteBasis W ι where
  patch i := (F.configuration i).support
  patch_subset := F.available
  reference i := data.finiteMarginal (F.configuration i).support
    (F.center i) (F.data_admitted i) (F.enclosed i)

/-- The local recovery input needed by patch circuits follows from admitted
extendible data, without assuming a common constrained witness already exists. -/
theorem configurationConstraints_recoverable {W : Finset H.Site}
    {Λ : Set (Configuration H.Site)} {ι : Type*}
    (F : data.ConfigurationFamily W Λ ι) (hdata : data.IsExtendible Λ) (i : ι) :
    LocallyRecoverable ((data.configurationConstraints F).reference i)
      ((F.configuration i).inputReadout H.siteBasis)
      ((F.configuration i).outputReadout H.siteBasis) :=
  hdata (F.configuration i) (F.allowed i) (F.center i) (F.data_admitted i) (F.enclosed i)

end BallDataOn
end ExtendibilityPaper
