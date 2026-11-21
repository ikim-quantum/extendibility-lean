import ExtendibilityPaper.SectionNine.FiberAnchors
import ExtendibilityPaper.SectionNine.BridgeCompactness
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality
import ExtendibilityPaper.Quantum.ImmersedSourcePullback

/-! Both cuts use the same positive witness of the original separate
bridge sector. Pulling this state back along a marked cut inclusion
preserves its consistency and the vacuum on the signed overlap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ImmersedConstraints FiniteEmbeddedWitness
variable {E X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] (s : Source H X)
variable {U : Set E} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable {r R : ℝ} (hr : r≤R)
variable {V W : Set X} (hVW : V⊆W) (A : Bool → Set X) (hAV : ∀i, A i⊆V)
  (hi : ∀i, InjOn s.map (A i)) (hu : ∀i, s.map '' (A i)⊆U) (hd : Disjoint (A false) (A true))
local notation "data" => (BallDataOn.ofFiniteState (R:=R) hU σ)
local notation "vac" => (fun i => (toSource s (hi i) hU (hu i)).mapState σ)
local notation "anchor" => (exists_separate_anchor s hd (vac false) (vac true)).choose

/-- Choose the positive extension once, before cutting either end, using
only the two required marginals of the separate sector. -/
theorem exists_common_bridge_witness (ω : s.RegionState V)
    (hω : ω∈SigmaSeparate s data hVW hr (hAV false) (hAV true) anchor) :
    ∃ η : s.RegionState W, IsConsistentOn s data W r hr η ∧
      (s.restriction hVW).mapState η=ω ∧
      ∀ i, (s.restriction ((hAV i).trans hVW)).mapState η=vac i := by
  obtain ⟨⟨η,hη,he⟩,hf,ht⟩ := hω
  change (s.restriction hVW).mapState η=ω at he
  have hh := (exists_separate_anchor s hd (vac false) (vac true)).choose_spec
  refine ⟨η,hη,he,fun i => ?_⟩
  rw [←s.restriction_trans (hAV i) hVW,he]
  cases i
  · exact hf.trans hh.1
  · exact ht.trans hh.2

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] {b : Source H B}
variable (e : SourceEmbedding b s) (emb : IsEmbedding e.map)
variable {K C : Set B} (hKC : K⊆C) (hCW : e.map '' C⊆W)
variable {Z : Set X} (hZW : Z⊆W) (hZ : InjOn s.map Z) (hZU : s.map '' Z⊆U)
    (hKZ : e.map '' K⊆Z)

include emb hKZ in
/-- Only the embedded working cut and the inclusion of its signed overlap
in one original annulus are needed. The bridge-side input state is the
literal physical partial trace of the common uncut bridge witness. -/
theorem cut_witness_single_vacuum (η : s.RegionState W) (hη : IsConsistentOn s data W r hr η)
    (hz : (s.restriction hZW).mapState η=(toSource s hZ hU hZU).mapState σ) :
    ∃ (hk : InjOn b.map K) (hku : b.map '' K⊆U),
      IsConsistentOn b data C r hr ((e.pullback hCW).mapState η) ∧
      (b.restriction hKC).mapState ((e.pullback hCW).mapState η)=(toSource b hk hU hku).mapState σ := by
  let hk := FiniteEmbeddedSourceNaturality.source_injOn e K (hZ.mono hKZ)
  let hku := FiniteEmbeddedSourceNaturality.source_image_subset e K ((image_mono hKZ).trans hZU)
  refine ⟨hk,hku,e.pullback_isConsistent emb data hCW hr η hη,?_⟩
  have h := congrArg (s.restriction hKZ).mapState hz
  rw [s.restriction_trans,restriction_toSource] at h
  trans (e.pullback ((image_mono hKC).trans hCW)).mapState η
  · exact QState.ext (e.restriction_pullback hKC hCW η.val)
  unfold SourceEmbedding.pullback
  rw [QChannel.mapState_comp,h]
  exact QState.ext (FiniteEmbeddedSourceNaturality.fromTarget_toSource e K (hZ.mono hKZ) hU
    ((image_mono hKZ).trans hZU) σ.val)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.exists_common_bridge_witness,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.cut_witness_single_vacuum] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
