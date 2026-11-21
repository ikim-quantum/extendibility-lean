import ExtendibilityPaper.Quantum.RoundBallUniqueness
import ExtendibilityPaper.Quantum.ImmersedLocalUniqueness

/-!
# Round-ball uniqueness inside an arbitrary immersed source

An actual consistent positive host state restricts to the entire image of
the round outer witness. The inverse occurrence-coordinate channel turns
this into a positive round witness, and literal partial traces commute with
this pullback. Round uniqueness therefore determines the host marginal in
its original occurrence basis, even for states on different outer hosts.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.RoundBallConsistency

open Geometry Geometry.MicroRecipe ImmersedConstraints RoundBallStateFamily

universe u v
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type v} [TopologicalSpace P] [CompactSpace P]
variable {s : ImmersedConstraints.Source H P}
variable {center : Ambient d} {S r : ℝ} {hr : 0 < r} {hrS : r ≤ S}
variable (e : SourceEmbedding (source H center S r hr hrS) s)

omit [CompactSpace P] in
/-- The visible image is contained in any host containing the full strict
outer witness image. -/
theorem visible_subset_host {W : Set P} (hW : e.map '' witness r ⊆ W) :
    e.map '' visible r ⊆ W := (Set.image_mono (visible_subset_witness hr)).trans hW

/-- An actual positive round witness obtained by literal restriction and
inverse source-coordinate transport. -/
def pulledWitness {W : Set P} (hW : e.map '' witness r ⊆ W) (σ : s.RegionState W) :
    QState (WitnessBasis H center S r hr hrS) :=
  (e.fromTarget (witness r)).mapState ((s.restriction hW).mapState σ)

variable {U : Set (Ambient d)} {dataR : ℝ}

/-- Every original round ball test is satisfied by the pulled-back witness. -/
theorem pulledWitness_isConsistent (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
    {W : Set P} (hW : e.map '' witness r ⊆ W) (σ : s.RegionState W)
    (hσ : IsConsistentOn s data W r hrR σ) :
    IsConsistentOn (source H center S r hr hrS) data (witness r) r hrR
      (pulledWitness e hW σ) :=
  (e.isConsistentOn_fromTarget_iff he data (witness r) hrR _).mp
    (hσ.restrict s data hW)

/-- The visible round readout is precisely the host marginal with its
occurrence coordinates pulled back, including sites on the closed boundary. -/
theorem visibleReadout_pulledWitness {W : Set P}
    (hW : e.map '' witness r ⊆ W) (σ : s.RegionState W) :
    (visibleReadout center S r hr hrS).mapState (pulledWitness e hW σ) =
      (e.fromTarget (visible r)).mapState
        ((s.restriction (visible_subset_host e hW)).mapState σ) := by
  calc
    _ = (e.fromTarget (visible r)).mapState
        ((s.restriction (Set.image_mono (visible_subset_witness hr))).mapState
          ((s.restriction hW).mapState σ)) :=
      e.restriction_fromTarget_state (visible_subset_witness hr) ((s.restriction hW).mapState σ)
    _ = _ := congrArg (e.fromTarget (visible r)).mapState
      (s.restriction_trans (Set.image_mono (visible_subset_witness hr)) hW σ)

/-- Transporting the round readout back gives literal equality in the
original host occurrence basis. -/
theorem toTarget_visibleReadout_pulledWitness {W : Set P}
    (hW : e.map '' witness r ⊆ W) (σ : s.RegionState W) :
    (e.toTarget (visible r)).mapState
      ((visibleReadout center S r hr hrS).mapState (pulledWitness e hW σ)) =
      (s.restriction (visible_subset_host e hW)).mapState σ := by
  rw [visibleReadout_pulledWitness e hW σ, e.toTarget_fromTarget_state]

/-- The pulled-back visible host marginal belongs to the actual round raw
state set because the displayed positive outer witness supplies it. -/
theorem pulled_visible_mem_rawSet (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
    {W : Set P} (hW : e.map '' witness r ⊆ W) (σ : s.RegionState W)
    (hσ : IsConsistentOn s data W r hrR σ) :
    (e.fromTarget (visible r)).mapState
        ((s.restriction (visible_subset_host e hW)).mapState σ) ∈
      rawSet data center S r hr hrS hrR :=
  ⟨pulledWitness e hW σ, pulledWitness_isConsistent e he data hrR hW σ hσ,
    visibleReadout_pulledWitness e hW σ⟩

/-- The same actual positive witness certifies membership in the manuscript's
original round-ball occurrence coordinates. -/
theorem pulled_visible_mem_stateSet (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR)
    {W : Set P} (hW : e.map '' witness r ⊆ W) (σ : s.RegionState W)
    (hσ : IsConsistentOn s data W r hrR σ) :
    (toOriginal H center S r hr hrS).mapState
      ((e.fromTarget (visible r)).mapState
        ((s.restriction (visible_subset_host e hW)).mapState σ)) ∈
      stateSet data center S r hr hrS hrR :=
  (coordinateIso data center S r hr hrS hrR).forward_mem _
    (pulled_visible_mem_rawSet e he data hrR hW σ hσ)

/-- T3 transports to the exact visible and witness images of any physical
source embedding. No global injectivity of the host immersion is required. -/
theorem image_informationConvex_subsingleton_on (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ ball center (S+2*r), ball x dataR ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    (informationConvexOn s data (e.map '' visible r) (e.map '' witness r)
      (Set.image_mono (visible_subset_witness hr)) r hrR).Subsingleton :=
  e.informationConvexOn_image_subsingleton he data (visible r) (witness r)
    (visible_subset_witness hr) hrR
    (RoundBallUniqueness.rawSet_subsingleton_on data center S r hr hrS hrR
      hmicro hmicroMax hbuffer hdata)

/-- Two consistent positive states, possibly on different hosts, have the
same actual occurrence marginal on the embedded closed round ball. -/
theorem host_visible_eq_on (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ ball center (S+2*r), ball x dataR ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {W₁ W₂ : Set P} (hW₁ : e.map '' witness r ⊆ W₁) (hW₂ : e.map '' witness r ⊆ W₂)
    (σ : s.RegionState W₁) (hσ : IsConsistentOn s data W₁ r hrR σ)
    (τ : s.RegionState W₂) (hτ : IsConsistentOn s data W₂ r hrR τ) :
    (s.restriction (visible_subset_host e hW₁)).mapState σ =
      (s.restriction (visible_subset_host e hW₂)).mapState τ :=
  restriction_eq_of_informationConvex_subsingleton s data
    (Set.image_mono (visible_subset_witness hr)) hW₁ hW₂ hrR
    (image_informationConvex_subsingleton_on e he data hrR hmicro hmicroMax hbuffer hdata)
    σ hσ τ hτ

/-- The equality also holds on any finite occurrence readout inside the
visible image, in particular a genuinely enclosed circuit causal base. -/
theorem finite_host_visible_eq_on (he : Topology.IsEmbedding e.map)
    (data : BallDataOn H U dataR) (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : ∀ x ∈ ball center (S+2*r), ball x dataR ⊆ U)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {W₁ W₂ : Set P} (hW₁ : e.map '' witness r ⊆ W₁) (hW₂ : e.map '' witness r ⊆ W₂)
    (σ : s.RegionState W₁) (hσ : IsConsistentOn s data W₁ r hrR σ)
    (τ : s.RegionState W₂) (hτ : IsConsistentOn s data W₂ r hrR τ)
    (Q : Finset s.Occurrence) (hQV : Q ⊆ s.regionSites (e.map '' visible r)) :
    FiniteSystem.restrictState (H := s.localBasis)
        (hQV.trans (s.regionSites_mono (visible_subset_host e hW₁))) σ =
      FiniteSystem.restrictState (H := s.localBasis)
        (hQV.trans (s.regionSites_mono (visible_subset_host e hW₂))) τ :=
  finite_restriction_eq_of_informationConvex_subsingleton s data
    (Set.image_mono (visible_subset_witness hr)) hW₁ hW₂ hrR
    (image_informationConvex_subsingleton_on e he data hrR hmicro hmicroMax hbuffer hdata)
    σ hσ τ hτ Q hQV

/-- Global reference data need no domain-buffer hypothesis. The conclusion
still compares literal marginals of independently supplied positive hosts. -/
theorem host_visible_eq (he : Topology.IsEmbedding e.map)
    (data : BallData H dataR) (hrR : r ≤ dataR) {micro : ℝ}
    (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {W₁ W₂ : Set P} (hW₁ : e.map '' witness r ⊆ W₁) (hW₂ : e.map '' witness r ⊆ W₂)
    (σ : s.RegionState W₁) (hσ : IsConsistentOn s data W₁ r hrR σ)
    (τ : s.RegionState W₂) (hτ : IsConsistentOn s data W₂ r hrR τ) :
    (s.restriction (visible_subset_host e hW₁)).mapState σ =
      (s.restriction (visible_subset_host e hW₂)).mapState τ :=
  host_visible_eq_on e he data hrR hmicro hmicroMax (fun _ _ => subset_univ _) hdata
    hW₁ hW₂ σ hσ τ hτ

end ExtendibilityPaper.RoundBallConsistency

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.RoundBallConsistency.pulledWitness_isConsistent,
      ``ExtendibilityPaper.RoundBallConsistency.visibleReadout_pulledWitness,
      ``ExtendibilityPaper.RoundBallConsistency.toTarget_visibleReadout_pulledWitness,
      ``ExtendibilityPaper.RoundBallConsistency.pulled_visible_mem_stateSet,
      ``ExtendibilityPaper.RoundBallConsistency.image_informationConvex_subsingleton_on,
      ``ExtendibilityPaper.RoundBallConsistency.host_visible_eq_on,
      ``ExtendibilityPaper.RoundBallConsistency.finite_host_visible_eq_on,
      ``ExtendibilityPaper.RoundBallConsistency.host_visible_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
