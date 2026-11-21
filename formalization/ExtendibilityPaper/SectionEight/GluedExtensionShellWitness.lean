import ExtendibilityPaper.SectionEight.GluedExtensionShellConditions
/-! Transport of an admitted parent shell circuit to the joint
exterior-and-seam registers of a complete consistent witness. -/
noncomputable section
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight.BoundaryQuantum.ShellContext
open Set FiniteSystem MarkovTensor ImmersedConstraints ShellReadout
variable {E P X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace X] [CompactSpace P] [CompactSpace X]
  {s : Source H P} {t : Source H X} {e : SourceEmbedding s t}
  {W : Set P} {L R B S : Set X} (q : ShellContext e W L R B) (hS : S = L ∩ R)

variable (hL : L ⊆ e.map '' W)
variable (part : t.regionSites L = t.regionSites (L \ R) ∪ t.regionSites S)
  (sep : Disjoint (t.regionSites (L \ R)) (t.regionSites S))
  {U : Set E} {R₀ r : ℝ} (data : BallDataOn H U R₀) (hr : r ≤ R₀)
  (he : Topology.IsEmbedding e.map) (Φ : QChannel (s.RegionBasis q.I) (s.RegionBasis q.O))

private theorem fixed_congr {Y : Type*} (F : Y → Y) {a b : Y} (h : a = b) (hb : F b = b) : F a = a :=
  (congrArg F h).trans (hb.trans h.symm)

include he in
theorem restricted_parent (rule : q.Admitted data hr Φ (t.RegionBasis (L \ R)))
    (ρ : t.RegionState (e.map '' W)) (hρ : IsConsistentOn t data (e.map '' W) r hr ρ) :
    let θ := relabel (castSplit (H := t.localBasis) part sep) ((t.restriction hL).mapState ρ)
    ((q.physical hS Φ).ancilla (t.RegionBasis (L \ R))).mapState
      (((t.restriction (hS ▸ q.half : B ⊆ S)).ancilla (t.RegionBasis (L \ R))).mapState θ) = θ := by
  have hc := cast_slice (K := t.localBasis) (ext_sub (t := t) (R := R) hL)
    ((q.kept hS).trans (t.regionSites_mono (image_mono (f := e.map) q.inside))) sep part (t.regionSites_mono hL) ρ
  exact fixed_congr (fun x => ((q.physical hS Φ).ancilla (t.RegionBasis (L \ R))).mapState
    (((t.restriction (hS ▸ q.half : B ⊆ S)).ancilla (t.RegionBasis (L \ R))).mapState x)) hc
    (q.on_parent hS hL data hr he Φ rule ρ hρ)

include he in
theorem restricted_parent_with (Z : Type*) [Fintype Z] [DecidableEq Z]
    (rule : q.Admitted data hr Φ (Z × t.RegionBasis (L \ R)))
    (ρ : QState (Z × t.RegionBasis (e.map '' W))) (hρ : IsConsistentOn t data (e.map '' W) r hr (Source.ptQ Z ρ)) :
    let θ := relabel (((Equiv.refl Z).prodCongr (castSplit (H := t.localBasis) part sep)).trans
      (Equiv.prodAssoc _ _ _).symm) (((t.restriction hL).ancilla Z).mapState ρ)
    ((q.physical hS Φ).ancilla (Z × t.RegionBasis (L \ R))).mapState
      (((t.restriction (hS ▸ q.half : B ⊆ S)).ancilla (Z × t.RegionBasis (L \ R))).mapState θ) = θ := by
  have hc := cast_sliceWith (K := t.localBasis) (ext_sub (t := t) (R := R) hL)
    ((q.kept hS).trans (t.regionSites_mono (image_mono (f := e.map) q.inside))) sep Z part (t.regionSites_mono hL) ρ
  exact fixed_congr (fun x => ((q.physical hS Φ).ancilla (Z × t.RegionBasis (L \ R))).mapState
    (((t.restriction (hS ▸ q.half : B ⊆ S)).ancilla (Z × t.RegionBasis (L \ R))).mapState x)) hc
    (q.on_parent_with hS hL data hr he Φ Z rule ρ hρ)
end ExtendibilityPaper.SectionEight.BoundaryQuantum.ShellContext
