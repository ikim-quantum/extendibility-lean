import ExtendibilityPaper.Quantum.AmbientSystem
import ExtendibilityPaper.Quantum.LocalConstraints

/-!
# Finite quantum systems on a compact immersed source

The tensor factors are physical-site/source-point occurrences. Two different
source points remain different factors even when their physical images agree.
Finiteness follows from compactness and local injectivity, not from a global
injectivity or a global state hypothesis.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

universe u v w

variable {E : Type u} [MetricSpace E]

/-- A continuous locally injective source map; no quantum witness is included. -/
structure Source (H : AmbientSpinSystem.{u,v} E) (P : Type w) [TopologicalSpace P] where
  map : P → E
  continuous_map : Continuous map
  locally_injective : IsLocallyInjective map

namespace Source

variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P]

abbrev Occurrence (s : Source H P) := H.Occurrence s.map

/-- The local basis depends on the physical spin label, while its tensor
factor is indexed by the full occurrence including its source point. -/
abbrev localBasis (s : Source H P) (p : s.Occurrence) := H.siteBasis p.val.1

instance occurrenceDecidableEq (s : Source H P) : DecidableEq s.Occurrence :=
  Classical.decEq _

variable [CompactSpace P]

instance occurrenceFintype (s : Source H P) : Fintype s.Occurrence :=
  H.occurrenceFintype s.continuous_map s.locally_injective

/-- Every occurrence in the compact source is retained in the outer system. -/
def allSites (s : Source H P) : Finset s.Occurrence := Finset.univ

/-- A source region selects occurrences by their actual source point. -/
def regionSites (s : Source H P) (V : Set P) : Finset s.Occurrence := by
  classical
  exact Finset.univ.filter (fun p => p.val.2 ∈ V)

@[simp] theorem mem_regionSites (s : Source H P) (V : Set P) (p : s.Occurrence) :
    p ∈ s.regionSites V ↔ p.val.2 ∈ V := by
  simp [regionSites]

@[simp] theorem mem_allSites (s : Source H P) (p : s.Occurrence) : p ∈ s.allSites :=
  Finset.mem_univ p

theorem regionSites_subset_all (s : Source H P) (V : Set P) :
    s.regionSites V ⊆ s.allSites := fun p _ => s.mem_allSites p

theorem regionSites_mono (s : Source H P) {V W : Set P} (h : V ⊆ W) :
    s.regionSites V ⊆ s.regionSites W := by
  intro p hp
  exact (s.mem_regionSites W p).mpr (h ((s.mem_regionSites V p).mp hp))

@[simp] theorem regionSites_univ (s : Source H P) : s.regionSites Set.univ = s.allSites := by
  ext p
  simp

@[simp] theorem regionSites_empty (s : Source H P) : s.regionSites ∅ = ∅ := by
  ext p
  simp

@[simp] theorem regionSites_union (s : Source H P) (V W : Set P) :
    s.regionSites (V ∪ W) = s.regionSites V ∪ s.regionSites W := by
  ext p
  simp

@[simp] theorem regionSites_inter (s : Source H P) (V W : Set P) :
    s.regionSites (V ∩ W) = s.regionSites V ∩ s.regionSites W := by
  ext p
  simp

@[simp] theorem regionSites_sdiff (s : Source H P) (V W : Set P) :
    s.regionSites (V \ W) = s.regionSites V \ s.regionSites W := by
  ext p
  simp

abbrev RegionBasis (s : Source H P) (V : Set P) :=
  FiniteSystem.Basis s.localBasis (s.regionSites V)

abbrev RegionState (s : Source H P) (V : Set P) := QState (s.RegionBasis V)

abbrev FullBasis (s : Source H P) := FiniteSystem.Basis s.localBasis s.allSites

abbrev State (s : Source H P) := QState s.FullBasis

/-- The full finite-set coordinates are exactly the original occurrence-indexed
dependent product, with each source occurrence retained. -/
def fullBasisEquiv (s : Source H P) : s.FullBasis ≃ H.ImmersedBasis s.map where
  toFun ψ p := ψ ⟨p, Finset.mem_univ p⟩
  invFun ψ p := ψ p.val
  left_inv ψ := by funext p; rfl
  right_inv ψ := by funext p; rfl

/-- Literal partial trace between nested source regions. -/
def restriction (s : Source H P) {V W : Set P} (h : V ⊆ W) :
    QChannel (s.RegionBasis W) (s.RegionBasis V) :=
  FiniteSystem.restriction (H := s.localBasis) (s.regionSites_mono h)

/-- Reading a source region from the full positive outer witness. -/
def readout (s : Source H P) (V : Set P) : QChannel s.FullBasis (s.RegionBasis V) :=
  FiniteSystem.restriction (H := s.localBasis) (s.regionSites_subset_all V)

theorem restriction_trans (s : Source H P) {V W Z : Set P}
    (hVW : V ⊆ W) (hWZ : W ⊆ Z) (ρ : s.RegionState Z) :
    (s.restriction hVW).mapState ((s.restriction hWZ).mapState ρ) =
      (s.restriction (hVW.trans hWZ)).mapState ρ := by
  apply QState.ext
  exact FiniteSystem.restriction_comp (H := s.localBasis)
    (s := s.regionSites Z) (t := s.regionSites W) (u := s.regionSites V)
    (s.regionSites_mono hWZ) (s.regionSites_mono hVW) ρ.val

theorem restriction_readout (s : Source H P) {V W : Set P}
    (h : V ⊆ W) (ρ : s.State) :
    (s.restriction h).mapState ((s.readout W).mapState ρ) = (s.readout V).mapState ρ := by
  apply QState.ext
  exact FiniteSystem.restriction_comp (H := s.localBasis)
    (s := s.allSites) (t := s.regionSites W) (u := s.regionSites V)
    (s.regionSites_subset_all W) (s.regionSites_mono h) ρ.val

end Source

end ExtendibilityPaper.ImmersedConstraints
