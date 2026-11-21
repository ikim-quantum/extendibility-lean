import ExtendibilityPaper.Quantum.MicroRecipeAdmission
import ExtendibilityPaper.Quantum.BallFiniteSource

/-!
# Finite-source A1 with genuine geometric support admission

The finite matrix axiom is applied only to configurations whose entire
geometric support lies in the supplied source. Empty space between occupied
sites cannot admit a boundary-crossing recipe.
-/
noncomputable section
namespace ExtendibilityPaper.Geometry.MicroRecipe.FiniteSource
open FiniteSystem
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {V : Set E}

def reference (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
    (q : Configuration E) (hgeom : q.support ⊆ V) :
    QState (Basis H.siteBasis (q.ambientConfiguration H (hV.subset hgeom)).support) :=
  restrictState (H := H.siteBasis)
    (q.ambientConfiguration_support_subset H (hV.subset hgeom) hV hgeom) σ

/-- Geometric finite-source A1: each test uses its own full BCDE marginal. -/
def IsExtendible (hV : Bornology.IsBounded V) (σ : H.RegionState V hV)
    (Γ : Set (Configuration E)) : Prop :=
  ∀ q ∈ Γ, ∀ hgeom : q.support ⊆ V,
    (q.ambientConfiguration H (hV.subset hgeom)).Extendible H.siteBasis
      (reference hV σ q hgeom)

/-- Localize the geometric family before taking its image in finite spin labels. -/
def admittedConfigurations (H : AmbientSpinSystem.{u,v} E)
    (V : Set E) (hV : Bornology.IsBounded V) (Γ : Set (Configuration E)) :
    Set (FiniteLocalAxioms.Configuration H.Site) :=
  {p | ∃ q ∈ Γ, ∃ hgeom : q.support ⊆ V,
    q.ambientConfiguration H (hV.subset hgeom) = p}

theorem isExtendible_iff_finitePatchA1 (hV : Bornology.IsBounded V)
    (σ : H.RegionState V hV) (Γ : Set (Configuration E)) :
    IsExtendible hV σ Γ ↔
      FiniteLocalAxioms.FinitePatchA1 H.siteBasis (H.regionSites V hV) σ
        (admittedConfigurations H V hV Γ) := by
  constructor
  · intro h p hp hsites
    obtain ⟨q, hq, hgeom, rfl⟩ := hp
    exact h q hq hgeom
  · intro h q hq hgeom
    exact h (q.ambientConfiguration H (hV.subset hgeom)) ⟨q, hq, hgeom, rfl⟩
      (q.ambientConfiguration_support_subset H (hV.subset hgeom) hV hgeom)

/-- A finite geometrically extendible source yields exactly the admitted
local ball-data tests, without any state extension outside the finite source. -/
theorem IsExtendible.ofFiniteState {hV : Bornology.IsBounded V}
    {σ : H.RegionState V hV} {Γ : Set (Configuration E)}
    (hσ : IsExtendible hV σ Γ) (R : ℝ) :
    Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (H := H) (R := R) hV σ) Γ := by
  intro q hq c hc hgeom
  dsimp only [Admission.reference, Configuration.ambientReference]
  rw [BallDataOn.ofFiniteState_finiteMarginal]
  exact hσ q hq (hgeom.trans hc)

end ExtendibilityPaper.Geometry.MicroRecipe.FiniteSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.FiniteSource.isExtendible_iff_finitePatchA1,
      ``ExtendibilityPaper.Geometry.MicroRecipe.FiniteSource.IsExtendible.ofFiniteState] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
