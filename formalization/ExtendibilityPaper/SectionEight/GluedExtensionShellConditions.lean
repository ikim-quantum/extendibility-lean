import ExtendibilityPaper.SectionEight.GluedExtensionShellHost
import ExtendibilityPaper.SectionEight.GluedExtensionShellFix
/-! Transport of an admitted parent shell circuit to the joint
exterior-and-seam registers of a complete consistent witness. -/
noncomputable section
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
set_option maxHeartbeats 1500000
attribute [local irreducible] ExtendibilityPaper.FiniteSystem.restriction ExtendibilityPaper.QChannel.mapState
  ExtendibilityPaper.QChannel.comp ExtendibilityPaper.QChannel.ancilla
  ExtendibilityPaper.SectionEight.BoundaryQuantum.ShellContext.physical
set_option Elab.async false
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight.BoundaryQuantum.ShellContext
open Set FiniteSystem MarkovTensor ImmersedConstraints ShellReadout
variable {E P X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace X] [CompactSpace P] [CompactSpace X]
  {s : Source H P} {t : Source H X} {e : SourceEmbedding s t}
  {W : Set P} {L R B S : Set X} (q : ShellContext e W L R B) (hS : S = L ∩ R)

variable (hL : L ⊆ e.map '' W)
theorem on_parent {U : Set E} {R₀ r : ℝ} (data : BallDataOn H U R₀) (hr : r ≤ R₀)
    (he : Topology.IsEmbedding e.map) (Φ : QChannel (s.RegionBasis q.I) (s.RegionBasis q.O))
    (rule : q.Admitted data hr Φ (t.RegionBasis (L \ R))) (ρ : t.RegionState (e.map '' W))
    (hρ : IsConsistentOn t data (e.map '' W) r hr ρ) :
    let θ := slice (K := t.localBasis) (ext_sub (e := e) (t := t) (R := R) hL) ((q.kept hS).trans (t.regionSites_mono (image_mono (f := e.map) q.inside)))
      (q.disjoint_sites.mono_right (q.kept hS)) ρ
    ((q.physical hS Φ).ancilla (t.RegionBasis (L \ R))).mapState
      (((t.restriction (hS ▸ q.half : B ⊆ S)).ancilla (t.RegionBasis (L \ R))).mapState θ) = θ := by
  let hj := ext_sub (t := t) (R := R) hL
  let ht := t.regionSites_mono (image_mono (f := e.map) q.inside)
  let hd := q.disjoint_sites
  let z := slice (K := t.localBasis) hj ht hd ρ
  have hz : IsConsistentOn t data (e.map '' q.T) r hr (Source.ptQ (t.RegionBasis (L \ R)) z) := by
    have hm := slice_marginal (K := t.localBasis) hj ht hd ρ
    have hres := IsConsistentOn.restrict t data hρ (image_mono (f := e.map) q.inside)
    dsimp only [z]
    rw [hm]
    exact hres
  have hh := q.on_shell hS data hr he Φ (t.RegionBasis (L \ R)) rule z hz
  exact slice_fixed (K := t.localBasis) hj ht hd (t.regionSites_mono (hS ▸ q.half : B ⊆ S))
    (q.kept hS) (q.physical hS Φ) ρ hh

theorem on_parent_with {U : Set E} {R₀ r : ℝ} (data : BallDataOn H U R₀) (hr : r ≤ R₀)
    (he : Topology.IsEmbedding e.map) (Φ : QChannel (s.RegionBasis q.I) (s.RegionBasis q.O))
    (Z : Type*) [Fintype Z] [DecidableEq Z] (rule : q.Admitted data hr Φ (Z × t.RegionBasis (L \ R)))
    (ρ : QState (Z × t.RegionBasis (e.map '' W)))
    (hρ : IsConsistentOn t data (e.map '' W) r hr (Source.ptQ Z ρ)) :
    let θ := sliceWith (K := t.localBasis) (ext_sub (e := e) (t := t) (R := R) hL) ((q.kept hS).trans (t.regionSites_mono (image_mono (f := e.map) q.inside)))
      (q.disjoint_sites.mono_right (q.kept hS)) Z ρ
    ((q.physical hS Φ).ancilla (Z × t.RegionBasis (L \ R))).mapState
      (((t.restriction (hS ▸ q.half : B ⊆ S)).ancilla (Z × t.RegionBasis (L \ R))).mapState θ) = θ := by
  let hj := ext_sub (t := t) (R := R) hL
  let ht := t.regionSites_mono (image_mono (f := e.map) q.inside)
  let hd := q.disjoint_sites
  let z := sliceWith (K := t.localBasis) hj ht hd Z ρ
  have hz : IsConsistentOn t data (e.map '' q.T) r hr (Source.ptQ (Z × t.RegionBasis (L \ R)) z) := by
    have hm := sliceWith_marginal (K := t.localBasis) hj ht hd Z ρ
    have hres := IsConsistentOn.restrict t data hρ (image_mono (f := e.map) q.inside)
    dsimp only [z]
    rw [hm]
    exact hres
  have hh := q.on_shell hS data hr he Φ (Z × t.RegionBasis (L \ R)) rule z hz
  exact sliceWith_fixed (K := t.localBasis) hj ht hd (t.regionSites_mono (hS ▸ q.half : B ⊆ S))
    (q.kept hS) (q.physical hS Φ) Z ρ hh
end ExtendibilityPaper.SectionEight.BoundaryQuantum.ShellContext
