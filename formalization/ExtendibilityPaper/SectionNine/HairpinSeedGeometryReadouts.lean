import ExtendibilityPaper.SectionNine.HairpinSeedGeometryTracks

/-! The section 7 state transported on the two unjoined fingers has both
of the required correlated physical marginals before cap truncation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry TameParameterSpace WorkingCollar MovingAnnuli TameSelectedQuantumChart
open TameSelectedTransportReadoutPath TameSelectedEmbeddedReferencePath FiniteSystem
open Geometry.MicroRecipe TameStateFamily
universe u
variable {d : ℕ} {W len r R a : ℝ} {hW : 0<W} {hl : 0≤len} (F : Tracks d r hW hl R)
variable (ha : 0<a) (hw : 8*a<R) (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2)))
variable (B : ℝ) (guard : ∀ t, (F.jointHost t).HasDataBuffer (closedBall 0 B) (8*a))

/-- The initial source, the joint annular readout and the joint arm readout
all refer to the same buffered host. The two readouts use their own actual
source manifolds and fix the material occurrence labels. -/
structure Readouts where
  initial : EmbeddedIn (H:=H) (X₀:=closedBall 0 B) ∅ ha hw (F.jointHost 0)
  rings : Family (b:=MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (H:=H)
    (X₀:=closedBall 0 B) (hr:=ha) (hw:=hw) (materialHost F.jointHost 0 guard) ∅
  arms : Family (b:=MaterialSum.boundary (RoundBall.boundary (d+2))) (H:=H)
    (X₀:=closedBall 0 B) (hr:=ha) (hw:=hw) (materialHost F.jointHost 0 guard) ∅
  ring_point : rings.point=F.jointRing
  arm_point : arms.point=F.jointArm
  ring_occurrence : rings.occurrence=pairOccurrence (ringOccurrence d)
  arm_occurrence : arms.occurrence=pairOccurrence (armOccurrence d)

/-- For every prescribed finite hairpin length, two genuine embedded short
hosts with separated outer balls stretch to the two long immersed fingers.
A single finite guard and readout scale work for the whole deformation. -/
theorem exists_seed_geometry (d : ℕ) {W len : ℝ} (r : ℝ) (hW : 0<W) (hl : 0≤len) (hsep : 9*W<r) :
    ∃ R : ℝ, 0<R ∧ ∃ F : Tracks d r hW hl R, ∃ ε : ℝ, 0<ε ∧ ε<R ∧
      ∀ a (ha : 0<a) (_ : 8*a≤ε) (hw : 8*a<R) (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))),
        ∃ B : ℝ, 0<B ∧ ∃ guard : ∀ t, (F.jointHost t).HasDataBuffer (closedBall 0 B) (8*a),
          Nonempty (Readouts F ha hw H B guard) := by
  obtain ⟨R,hR,⟨F⟩⟩ := exists_tracks d r hW hl
  obtain ⟨e,he,heR,hY⟩ := exists_material_readout.{u} F.jointRing F.jointHost F.jointRing_continuous
    F.jointHost_continuous (pairOccurrence (ringOccurrence d)) F.joint_ring_occurrence (F.embedded_rings hsep) hR
  obtain ⟨s,hs,_,hZ⟩ := exists_material_readout.{u} F.jointArm F.jointHost F.jointArm_continuous
    F.jointHost_continuous (pairOccurrence (armOccurrence d)) F.joint_arm_occurrence (F.embedded_arms hsep) hR
  obtain ⟨v,hv,_,hi⟩ := (F.jointHost 0).exists_small_embedded_completion (F.embedded_initial hsep)
  refine ⟨R,hR,F,min e (min s v),lt_min he (lt_min hs hv),(min_le_left _ _).trans_lt heR,?_⟩
  intro a ha h8 hw H
  obtain ⟨B,hB,G⟩ := Point.exists_uniform_dataGuard F.jointHost F.jointHost_continuous (by positivity : 0≤8*a)
  obtain ⟨Y,hp,hy⟩ := hY a ha (h8.trans (min_le_left _ _)) hw 0 (closedBall 0 B) G H
  obtain ⟨Z,hq,hz⟩ := hZ a ha (h8.trans ((min_le_right _ _).trans (min_le_left _ _))) hw 0 (closedBall 0 B) G H
  have hemb := hi (8*a) (by positivity) (h8.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨B,hB,G,⟨⟨⟨hemb.injective.injOn,?_⟩,Y,Z,hp,hq,hy,hz⟩⟩⟩
  rintro _ ⟨z,_,rfl⟩
  exact (G 0).range_subset ⟨z,rfl⟩

namespace Readouts
variable {micro : ℝ} (hscale : a ≤ (MainScales.constants (d+2)).macroscopic*R)
variable (S : Readouts F ha (MainScales.constants_working_width_lt ha hscale) H B guard)
variable (σ : H.RegionState (closedBall 0 B) (isBounded_closedBall))
variable (hmicro : 0<micro) (hsmall : micro ≤ (MainScales.constants (d+2)).microscopic*a)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R:=R) isBounded_closedBall σ)
      (standardScheduledConfigurations (d+2) micro a))

private def timePath : Path (0:unitInterval) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩

include S hmicro hsmall hdata in
/-- A single terminal Section 7 density has the genuine joint arm and joint
annular references, including all correlations within each pair. -/
theorem terminal_joint_references :
    let h := materialHost F.jointHost 0 guard
    let s := workingSource H (F.jointHost 1) (8*a) (by positivity) (MainScales.constants_working_width_lt ha hscale)
    ∃ ρ : QState (OriginalBasis (H:=H) (F.jointHost 1)),
      ρ∈TameSelectedNearbyChannel.states (BallDataOn.ofFiniteState (R:=R) isBounded_closedBall σ)
        ∅ ha (MainScales.constants_working_width_lt ha hscale) (MainScales.constants_reference_le_data ha hscale) (h 1).val ∧
      let ρ' := (fromOriginal (H:=H) (8*a) (by positivity) (MainScales.constants_working_width_lt ha hscale)
        (F.jointHost 1)).mapState ρ
      (s.restriction (S.rings.large_visible 1)).mapState ρ' =
        (FiniteEmbeddedWitness.toSource s (S.rings.visibleImage_embedded 1) isBounded_closedBall (S.rings.visibleImage_enclosed 1)).mapState σ ∧
      (s.restriction (S.arms.large_visible 1)).mapState ρ' =
        (FiniteEmbeddedWitness.toSource s (S.arms.visibleImage_embedded 1) isBounded_closedBall (S.arms.visibleImage_enclosed 1)).mapState σ := by
  let hh := continuous_materialHost F.jointHost_continuous 0 guard
  refine ⟨TransportedSeed.transported hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata timePath S.initial,
    TransportedSeed.transported_mem hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata timePath S.initial,?_,?_⟩
  · exact TransportedSeed.transported_occurrences hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata
      (fun _ : Unit => isClopen_empty) (fun _ => isBounded_closedBall) (fun _ => Subset.rfl) (fun _ => S.rings)
      timePath S.initial ()
  · exact TransportedSeed.transported_occurrences hh isBounded_closedBall σ hmicro hsmall hscale isClopen_empty hdata
      (fun _ : Unit => isClopen_empty) (fun _ => isBounded_closedBall) (fun _ => Subset.rfl) (fun _ => S.arms)
      timePath S.initial ()

end Readouts
end ExtendibilityPaper.SectionNine.HairpinSeedGeometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.physical_terminal_contains,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.exists_seed_geometry,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Readouts.terminal_joint_references] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
