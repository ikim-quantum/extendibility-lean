import ExtendibilityPaper.SectionNine.Reverse
import ExtendibilityPaper.Quantum.MicroMonotonicity
import ExtendibilityPaper.Quantum.FiniteConfigurationCoordinates

/-! # Geometric monotonicity of reverse recovery

Work on the finite sites of a common pure host V, including its purifier.
For either configuration the new output region is V ∖ BCDE. Its old
spectator C becomes the complement of the support of the dual configuration.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
open Matrix
namespace ExtendibilityPaper.SectionNine
open FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.Configuration
open MarkovTensor LocalPurifiabilityEntropy

variable {Ω : Type*} [DecidableEq Ω] {V : Finset Ω}

/-- Replace the interior by the common host complement of the configuration. -/
def dual (V : Finset Ω) (p : Configuration Ω) : Configuration Ω where
  B := p.B
  C := V \ p.support
  D := p.D
  E := p.E
  disjoint_BC := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hx)
  disjoint_BD := p.disjoint_BD
  disjoint_BE := p.disjoint_BE
  disjoint_CD := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ hy)))
  disjoint_CE := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ hy)))
  disjoint_DE := p.disjoint_DE

theorem dual_support (p : Configuration Ω) (hp : p.support ⊆ V) :
    (dual V p).support = V \ p.C := by
  ext x
  have hbc : x ∈ p.B → x ∉ p.C := fun hx => Finset.disjoint_left.mp p.disjoint_BC hx
  have hcd : x ∈ p.C → x ∉ p.D := fun hx => Finset.disjoint_left.mp p.disjoint_CD hx
  have hce : x ∈ p.C → x ∉ p.E := fun hx => Finset.disjoint_left.mp p.disjoint_CE hx
  have hv : x ∈ p.B ∨ x ∈ p.C ∨ x ∈ p.D ∨ x ∈ p.E → x ∈ V := by
    intro h
    apply hp
    simpa only [support, Finset.mem_union] using h
  simp only [dual, support, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem dual_support_subset (p : Configuration Ω) (hp : p.support ⊆ V) :
    (dual V p).support ⊆ V := by
  rw [dual_support p hp]
  exact Finset.sdiff_subset

/-- The spectator in the dual configuration comprises precisely the original C sites. -/
theorem dual_spectator (p : Configuration Ω) (hp : p.support ⊆ V) :
    V \ (dual V p).support = p.C := by
  rw [dual_support p hp]
  have hc : p.C ⊆ V := (show p.C ⊆ p.support from
    Finset.subset_union_left.trans Finset.subset_union_right).trans hp
  ext x
  simp only [Finset.mem_sdiff]
  by_cases h : x ∈ p.C
  · simp [h, hc h]
  · simp [h]

theorem dual_stronger {p q : Configuration Ω} (hq : q.support ⊆ V)
    (h : Stronger p q) : Stronger (dual V p) (dual V q) where
  input_subset := h.input_subset
  discarded_subset := h.discarded_subset
  interior_subset := Finset.sdiff_subset_sdiff_right V h.support_subset
  support_subset := by
    rw [dual_support p (h.support_subset.trans hq), dual_support q hq]
    exact Finset.sdiff_subset_sdiff_right V h.interior_subset

variable (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Coordinates in the order spectator, B, interior, D, E, for any configuration. -/
def hostCoordinates (p : Configuration Ω) (hp : p.support ⊆ V) :
    Basis H V ≃ Basis H (V \ p.support) × Basis H p.B × Basis H p.C ×
      Basis H p.D × Basis H p.E :=
  ((FiniteSystem.split hp).trans (Equiv.prodComm _ _)).trans
    (Equiv.prodCongr (Equiv.refl _) (supportCoordinates H p))

private theorem hostCoordinates_marginal (p : Configuration Ω) (hp : p.support ⊆ V)
    (ψ : QState (Basis H V)) :
    partialTraceLeft (relabel (hostCoordinates H p hp) ψ).val =
      ((QChannel.reindex (supportCoordinates H p)).mapState (p.reference H hp ψ)).val := by
  ext x y
  rfl

/-- The actual state on B,C,D,E obtained by tracing out V ∖ BCDE from the pure
host. The spectator factor is indexed by V ∖ (dual V p).support = p.C. -/
def reversePhysicalState (p : Configuration Ω) (hp : p.support ⊆ V)
    (ψ : QState (Basis H V)) :=
  (QChannel.traceLeft (Basis H (V \ p.support)) _).mapState
    (relabel swapAC
      (relabel (hostCoordinates H (dual V p) (dual_support_subset p hp)) ψ))

theorem reversePhysicalState_iff_dual (p : Configuration Ω) (hp : p.support ⊆ V)
    (ψ : QState (Basis H V)) (hψ : IsPure ψ) :
    ReverseExtendible (reversePhysicalState H p hp ψ) ↔
      (dual V p).Extendible H ((dual V p).reference H (dual_support_subset p hp) ψ) := by
  let q := dual V p
  let hq := dual_support_subset p hp
  let φ := relabel (hostCoordinates H q hq) ψ
  have hφ : IsPure φ := hψ.relabel _
  have hm := hostCoordinates_marginal H q hq ψ
  have hr := reverseExtendible_iff_on_purification (reversePhysicalState H p hp ψ)
    (relabel swapAC φ) (hφ.relabel _) (QChannel.traceLeft_apply _).symm
  rw [hr, extendible_iff_coordinates]
  exact (PureReferenceRecovery.locallyRecoverable_iff_on_pure_extension
    _ readBE readBC φ hφ hm).symm

/-- Proposition `prop:reverse-g_mono` on a common finite pure host. Each side
tests the canonical purification of its own physical marginal. -/
theorem reverse_geometric_monotonicity {p q : Configuration Ω}
    (hq : q.support ⊆ V) (h : Stronger p q) (ψ : QState (Basis H V)) (hψ : IsPure ψ)
    (hp : ReverseExtendible (reversePhysicalState H p (h.support_subset.trans hq) ψ)) :
    ReverseExtendible (reversePhysicalState H q hq ψ) := by
  apply (reversePhysicalState_iff_dual H q hq ψ hψ).mpr
  apply (dual_stronger hq h).extendible_reference H (dual_support_subset q hq) ψ
  exact (reversePhysicalState_iff_dual H p (h.support_subset.trans hq) ψ hψ).mp hp

end ExtendibilityPaper.SectionNine
