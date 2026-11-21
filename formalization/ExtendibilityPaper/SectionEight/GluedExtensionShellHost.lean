import ExtendibilityPaper.SectionEight.GluedExtensionShellContext
import ExtendibilityPaper.SectionEight.GluedExtensionShellSlices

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

def physical (Φ : QChannel (s.RegionBasis q.I) (s.RegionBasis q.O)) :
    QChannel (t.RegionBasis B) (t.RegionBasis S) :=
  narrow (K := t.localBasis) q.input_sites (show t.regionSites S ⊆ t.regionSites (e.map '' q.O) from hS ▸ q.output_sites)
    (transport (I := q.I) (O := q.O) e Φ)

def Admitted {U : Set E} {R₀ r : ℝ} (data : BallDataOn H U R₀) (hr : r ≤ R₀)
    (Φ : QChannel (s.RegionBasis q.I) (s.RegionBasis q.O)) (Z : Type*) [Fintype Z] [DecidableEq Z] : Prop :=
  Realizes ((constraints s data q.T r hr).witnessStatesWithAncilla Z)
    ((s.restriction q.input).ancilla Z) ((s.restriction q.output).ancilla Z) (Φ.ancilla Z)

theorem disjoint_sites : Disjoint (t.regionSites (L \ R)) (t.regionSites (e.map '' q.T)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Set.disjoint_left.mp q.exclusive ((t.mem_regionSites _ i).mp hi) ((t.mem_regionSites _ i).mp hj)

include hS in
theorem kept : t.regionSites S ⊆ t.regionSites (e.map '' q.T) :=
  (show t.regionSites S ⊆ t.regionSites (e.map '' q.O) from hS ▸ q.output_sites).trans
    (t.regionSites_mono (image_mono (f := e.map) q.output))

set_option maxHeartbeats 4500000 in
theorem on_shell {U : Set E} {R₀ r : ℝ} (data : BallDataOn H U R₀) (hr : r ≤ R₀)
    (he : Topology.IsEmbedding e.map) (Φ : QChannel (s.RegionBasis q.I) (s.RegionBasis q.O))
    (Z : Type*) [Fintype Z] [DecidableEq Z] (rule : q.Admitted data hr Φ Z)
    (θ : QState (Z × t.RegionBasis (e.map '' q.T))) (hθ : IsConsistentOn t data (e.map '' q.T) r hr (Source.ptQ Z θ)) :
    ((q.physical hS Φ).ancilla Z).mapState (((restriction (H := t.localBasis)
        (q.input_sites ▸ t.regionSites_mono (image_mono (f := e.map) q.input))).ancilla Z).mapState θ) =
      ((restriction (H := t.localBasis) (q.kept hS)).ancilla Z).mapState θ := by
  have hh := transport_realizes (I := q.I) (O := q.O) (T := q.T) e he data hr q.input q.output Φ Z rule θ hθ
  let ho : t.regionSites S ⊆ t.regionSites (e.map '' q.O) := hS ▸ q.output_sites
  have body := narrow_realizes (K := t.localBasis)
    (B := t.regionSites B) (Iₛ := t.regionSites (e.map '' q.I))
    (Oₛ := t.regionSites (e.map '' q.O)) (Tₛ := t.regionSites (e.map '' q.T)) (Xₛ := t.regionSites S) q.input_sites ho
    (t.regionSites_mono (image_mono (f := e.map) q.input)) (t.regionSites_mono (image_mono (f := e.map) q.output))
    (transport (I := q.I) (O := q.O) e Φ) Z θ hh
  unfold physical
  exact body

local notation "J" => t.regionSites (L \ R)
local notation "Γ" => e.map '' W
local notation "Tₛ" => t.regionSites (e.map '' q.T)
variable (hL : L ⊆ e.map '' W)

include hL in
theorem ext_sub : t.regionSites (L \ R) ⊆ t.regionSites (e.map '' W) :=
  t.regionSites_mono ((diff_subset : L \ R ⊆ L).trans hL)

end ExtendibilityPaper.SectionEight.BoundaryQuantum.ShellContext
