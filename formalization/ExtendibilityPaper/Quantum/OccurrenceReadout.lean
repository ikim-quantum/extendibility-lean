import ExtendibilityPaper.Quantum.AmbientSystem
import ExtendibilityPaper.Quantum.FiniteSystemGates
import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy

/-!
# Embedded occurrence coordinates and physical readouts

For an injective source map, every physical site in its image has exactly one
source occurrence. The resulting dependent tensor-basis equivalence preserves
the entire state, and tracing its discarded coordinates is literally the
physical partial trace. The injectivity premise is essential: no identification
of distinct immersed sheets is performed by these constructions.
-/

noncomputable section
namespace ExtendibilityPaper.OccurrenceReadout
open FiniteSystem
universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable (H : AmbientSpinSystem.{u,v} E)
variable {M : Type w} (f : M → E) (hf : Function.Injective f)
variable (hbounded : Bornology.IsBounded (Set.range f))

/-- Physical labels in the image correspond to unique source occurrences. -/
def siteEquiv : H.Occurrence f ≃ H.regionSites (Set.range f) hbounded where
  toFun p := ⟨p.val.1, (H.mem_regionSites _ _ _).mpr ⟨p.val.2, p.property⟩⟩
  invFun i :=
    let hi := (H.mem_regionSites _ _ _).mp i.property
    ⟨(i.val, hi.choose), hi.choose_spec⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply hf
      have hh : H.position p.val.1 ∈ Set.range f := ⟨p.val.2, p.property⟩
      exact hh.choose_spec.trans p.property.symm
  right_inv i := by apply Subtype.ext; rfl

@[simp] theorem siteEquiv_label (p : H.Occurrence f) :
    (siteEquiv H f hf hbounded p).val = p.val.1 := rfl

@[simp] theorem siteEquiv_symm_label (i : H.regionSites (Set.range f) hbounded) :
    ((siteEquiv H f hf hbounded).symm i).val.1 = i.val := rfl

/-- Dependent tensor coordinates are relabeled without changing any spin basis. -/
def basisEquiv : H.ImmersedBasis f ≃ H.RegionBasis (Set.range f) hbounded :=
  Equiv.piCongrLeft' (fun p : H.Occurrence f => H.siteBasis p.val.1) (siteEquiv H f hf hbounded)

include hf hbounded in
/-- Finiteness for an embedded bounded source follows from physical local
finiteness, even without a compactness hypothesis on its parametrization. -/
theorem finite_occurrences : Finite (H.Occurrence f) :=
  Finite.of_equiv (H.regionSites (Set.range f) hbounded) (siteEquiv H f hf hbounded).symm

@[instance_reducible] def occurrenceFintype : Fintype (H.Occurrence f) :=
  Fintype.ofEquiv (H.regionSites (Set.range f) hbounded) (siteEquiv H f hf hbounded).symm

@[instance_reducible] def basisFintype : Fintype (H.ImmersedBasis f) :=
  Fintype.ofEquiv (H.RegionBasis (Set.range f) hbounded) (basisEquiv H f hf hbounded).symm

variable [Fintype (H.ImmersedBasis f)] [DecidableEq (H.ImmersedBasis f)]

def toPhysical : QChannel (H.ImmersedBasis f) (H.RegionBasis (Set.range f) hbounded) :=
  QChannel.reindex (basisEquiv H f hf hbounded)

def fromPhysical : QChannel (H.RegionBasis (Set.range f) hbounded) (H.ImmersedBasis f) :=
  QChannel.reindex (basisEquiv H f hf hbounded).symm

theorem fromPhysical_toPhysical (ρ : QState (H.ImmersedBasis f)) :
    (fromPhysical H f hf hbounded).mapState ((toPhysical H f hf hbounded).mapState ρ) = ρ := by
  apply QState.ext
  exact reindex_inverse_apply (basisEquiv H f hf hbounded).symm ρ.val

theorem toPhysical_fromPhysical (ρ : H.RegionState (Set.range f) hbounded) :
    (toPhysical H f hf hbounded).mapState ((fromPhysical H f hf hbounded).mapState ρ) = ρ := by
  apply QState.ext
  exact reindex_inverse_apply (basisEquiv H f hf hbounded) ρ.val

theorem toPhysical_preserves_purity (ρ : QState (H.ImmersedBasis f))
    (hρ : LocalPurifiabilityEntropy.IsPure ρ) :
    LocalPurifiabilityEntropy.IsPure ((toPhysical H f hf hbounded).mapState ρ) :=
  hρ.relabel (basisEquiv H f hf hbounded)

theorem joint_toPhysical_reindex (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.ImmersedBasis f)) :
    ((toPhysical H f hf hbounded).ancilla A).mapState ρ =
      (QChannel.reindex (Equiv.prodCongr (Equiv.refl A) (basisEquiv H f hf hbounded))).mapState ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  rfl

theorem joint_toPhysical_preserves_purity (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.ImmersedBasis f)) (hρ : LocalPurifiabilityEntropy.IsPure ρ) :
    LocalPurifiabilityEntropy.IsPure (((toPhysical H f hf hbounded).ancilla A).mapState ρ) := by
  rw [joint_toPhysical_reindex]
  exact hρ.relabel _

variable {t : Finset H.Site}

/-- Separate the occurrences of retained physical labels from all other occurrences. -/
def splitCoordinates (ht : t ⊆ H.regionSites (Set.range f) hbounded) :
    H.ImmersedBasis f ≃ Basis H.siteBasis t ×
      Basis H.siteBasis (H.regionSites (Set.range f) hbounded \ t) :=
  (basisEquiv H f hf hbounded).trans (split ht)

omit [Fintype (H.ImmersedBasis f)] [DecidableEq (H.ImmersedBasis f)] in
theorem splitCoordinates_first (ht : t ⊆ H.regionSites (Set.range f) hbounded)
    (ψ : H.ImmersedBasis f) (i : t) :
    (splitCoordinates H f hf hbounded ht ψ).1 i =
      ψ ((siteEquiv H f hf hbounded).symm ⟨i.val, ht i.property⟩) := rfl

/-- Ordinary tensor-factor partial trace after separating occurrence coordinates. -/
def readout (ht : t ⊆ H.regionSites (Set.range f) hbounded) :
    QChannel (H.ImmersedBasis f) (Basis H.siteBasis t) :=
  (QChannel.traceRight (Basis H.siteBasis t)
    (Basis H.siteBasis (H.regionSites (Set.range f) hbounded \ t))).comp
      (QChannel.reindex (splitCoordinates H f hf hbounded ht))

/-- This occurrence partial trace is exactly physical restriction, not merely
an abstract channel with the same codomain. -/
theorem readout_eq_physical (ht : t ⊆ H.regionSites (Set.range f) hbounded)
    (X : Operator (H.ImmersedBasis f)) :
    (readout H f hf hbounded ht).toLinearMap X =
      (restriction (H := H.siteBasis) ht).toLinearMap ((toPhysical H f hf hbounded).toLinearMap X) := by
  ext x y
  rfl

/-- The identity preserves the full joint density with any external system. -/
theorem joint_readout_eq_physical (ht : t ⊆ H.regionSites (Set.range f) hbounded)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.ImmersedBasis f)) :
    ((readout H f hf hbounded ht).ancilla A).mapState ρ =
      ((restriction (H := H.siteBasis) ht).ancilla A).mapState
        (((toPhysical H f hf hbounded).ancilla A).mapState ρ) := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  rfl

end ExtendibilityPaper.OccurrenceReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.OccurrenceReadout.siteEquiv,
      ``ExtendibilityPaper.OccurrenceReadout.basisEquiv,
      ``ExtendibilityPaper.OccurrenceReadout.fromPhysical_toPhysical,
      ``ExtendibilityPaper.OccurrenceReadout.toPhysical_preserves_purity,
      ``ExtendibilityPaper.OccurrenceReadout.joint_toPhysical_preserves_purity,
      ``ExtendibilityPaper.OccurrenceReadout.joint_readout_eq_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
