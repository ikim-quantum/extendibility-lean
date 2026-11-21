import ExtendibilityPaper.Quantum.PhysicalFixedCollar
import ExtendibilityPaper.Quantum.FiniteSelectedReference

/-!
# Finite fixed-collar references are literal physical marginals

The completion, original source collar, and fixed reference use different
occurrence coordinates. Their actual tensor bijections preserve physical
labels, so the resulting finite reference readout is exactly the physical
partial trace on the common complete closed collar, with every spectator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.PhysicalFixedCollarReference
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily TameCoreReadout ImmersedConstraints FiniteSystem
universe u v w uA

private def siteCast {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (h : V=W) :
    H.regionSites V hV ≃ H.regionSites W hW where
  toFun i := ⟨i.val,(H.mem_regionSites W hW _).mpr
    (h ▸ (H.mem_regionSites V hV _).mp i.property)⟩
  invFun i := ⟨i.val,(H.mem_regionSites V hV _).mpr
    (h.symm ▸ (H.mem_regionSites W hW _).mp i.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def basisCast {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (h : V=W) :
    H.RegionBasis V hV ≃ H.RegionBasis W hW :=
  Equiv.piCongrLeft' (fun i : H.regionSites V hV => H.siteBasis i.val) (siteCast H hV hW h)

private theorem basisCast_symm_apply {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (h : V=W)
    (ψ : H.RegionBasis W hW) (i : H.regionSites V hV) :
    (basisCast H hV hW h).symm ψ i = ψ (siteCast H hV hW h i) := by
  subst W
  rfl

private theorem basisCast_restriction {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W U : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (hU : Bornology.IsBounded U)
    (h : V=W) (hVU : V⊆U) (hWU : W⊆U) (X : Operator (H.RegionBasis U hU)) :
    (QChannel.reindex (basisCast H hV hW h)).toLinearMap
      ((H.restriction hV hU hVU).toLinearMap X) =
        (H.restriction hW hU hWU).toLinearMap X := by
  subst W
  ext x y
  rfl

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable (F : Reference b R fixed) (p : Region F)
variable (a : ℝ) (ha : 0≤a) (haR : a<R)

/-- The original closed collar has the same physical image when inserted
into any working completion. -/
theorem image_completed_collar :
    (workingSource H p.val a ha haR).map '' (original b a '' (Region.collar F p).region) =
      PhysicalFixedCollar.physicalRegion F := by
  calc
    _ = p.val.f.map '' (Region.collar F p).region := by
      rw [image_image]
      congr 1
      funext x
      exact p.val.completedMap_original a x
    _ = _ := PhysicalFixedCollar.image_collar F p

variable (r : ℝ) (hU : Bornology.IsBounded U)
variable (hW : InjOn (workingSource H p.val a ha haR).map
  (selectedWitnessRegion b a fixed (2*r)))
variable (hWU : (workingSource H p.val a ha haR).map ''
  selectedWitnessRegion b a fixed (2*r) ⊆ U)

include hWU in
/-- Containment of the actual selected witness already contains the entire
closed fixed collar in the finite physical domain. -/
theorem physicalRegion_subset : PhysicalFixedCollar.physicalRegion F ⊆ U := by
  rw [← image_completed_collar (H:=H) F p a ha haR]
  exact (image_mono (FiniteSelectedReference.originalSubset_subset a fixed r
    (Region.collar F p).region)).trans hWU

private theorem coordinates_eq
    (hb : Bornology.IsBounded
      ((workingSource H p.val a ha haR).map '' (original b a '' (Region.collar F p).region))) :
    ((originalEmbedding (H:=H) a ha haR p.val).basisEquiv (Region.collar F p).region).symm.trans
      ((TameRelativeStateFamily.basisEquiv H F p).trans (PhysicalFixedCollar.basisEquiv H F)) =
    (FiniteEmbeddedWitness.basisEquiv (workingSource H p.val a ha haR)
      (hW.mono (FiniteSelectedReference.originalSubset_subset a fixed r (Region.collar F p).region)) hb).trans
      (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
        (image_completed_collar F p a ha haR)) := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  obtain ⟨j,rfl⟩ := ((originalEmbedding (H:=H) a ha haR p.val).occurrenceEquiv
    (Region.collar F p).region).surjective i
  change (originalEmbedding (H:=H) a ha haR p.val).basisEquiv (Region.collar F p).region
    ((TameRelativeStateFamily.basisEquiv H F p).symm ((PhysicalFixedCollar.basisEquiv H F).symm ψ))
      ((originalEmbedding (H:=H) a ha haR p.val).occurrenceEquiv (Region.collar F p).region j) = _
  rw [SourceEmbedding.basisEquiv_apply_occurrenceEquiv,TameRelativeStateFamily.basisEquiv_symm_apply]
  change (FiniteEmbeddedWitness.basisEquiv (originalSource H F.base)
    (PhysicalFixedCollar.physical_injOn H F) (PhysicalFixedCollar.physicalRegion_bounded F)).symm ψ
      (TameRelativeStateFamily.occurrenceEquiv H F p j) = _
  rw [FiniteEmbeddedWitness.basisEquiv_symm_apply]
  change _ = (FiniteEmbeddedWitness.basisEquiv (workingSource H p.val a ha haR)
    (hW.mono (FiniteSelectedReference.originalSubset_subset a fixed r (Region.collar F p).region)) hb).symm
      ((basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
        (image_completed_collar F p a ha haR)).symm ψ)
      ((originalEmbedding (H:=H) a ha haR p.val).occurrenceEquiv (Region.collar F p).region j)
  rw [FiniteEmbeddedWitness.basisEquiv_symm_apply,basisCast_symm_apply]
  rfl

/-- Completion-to-reference coordinates agree with the direct physical
label coordinates on every collar operator, independently of finite data. -/
theorem toPhysical_coordinates_fromTarget
    (hb : Bornology.IsBounded
      ((workingSource H p.val a ha haR).map '' (original b a '' (Region.collar F p).region)))
    (X : Operator ((workingSource H p.val a ha haR).RegionBasis
      (original b a '' (Region.collar F p).region))) :
    (PhysicalFixedCollar.toPhysical H F).toLinearMap
      ((TameRelativeStateFamily.coordinates H F p).toLinearMap
        (((originalEmbedding (H:=H) a ha haR p.val).fromTarget (Region.collar F p).region).toLinearMap X)) =
    (QChannel.reindex (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
      (image_completed_collar F p a ha haR))).toLinearMap
      ((FiniteEmbeddedWitness.toPhysical (workingSource H p.val a ha haR)
        (hW.mono (FiniteSelectedReference.originalSubset_subset a fixed r (Region.collar F p).region)) hb).toLinearMap X) := by
  change (QChannel.reindex
    (((originalEmbedding (H:=H) a ha haR p.val).basisEquiv (Region.collar F p).region).symm.trans
      ((TameRelativeStateFamily.basisEquiv H F p).trans (PhysicalFixedCollar.basisEquiv H F)))).toLinearMap X =
    (QChannel.reindex
      ((FiniteEmbeddedWitness.basisEquiv (workingSource H p.val a ha haR)
        (hW.mono (FiniteSelectedReference.originalSubset_subset a fixed r (Region.collar F p).region)) hb).trans
        (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
          (image_completed_collar F p a ha haR)))).toLinearMap X
  rw [coordinates_eq F p a ha haR r hW hb]
  rfl

/-- The finite reference collar, expressed in physical coordinates, is
exactly the supplied finite state's literal physical partial trace. -/
theorem toPhysical_collarChannel (X : Operator (H.RegionBasis U hU)) :
    (PhysicalFixedCollar.toPhysical H F).toLinearMap
      ((FiniteSelectedReference.collarChannel F p a ha haR r hU hW hWU).toLinearMap X) =
    (H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
      (physicalRegion_subset F p a ha haR r hWU)).toLinearMap X := by
  let hJ := FiniteSelectedReference.originalSubset_subset (b:=b) a fixed r (Region.collar F p).region
  let hJU := (image_mono hJ).trans hWU
  let hb := hU.subset hJU
  calc
    _ = (QChannel.reindex (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
          (image_completed_collar F p a ha haR))).toLinearMap
        ((FiniteEmbeddedWitness.toPhysical (workingSource H p.val a ha haR) (hW.mono hJ) hb).toLinearMap
          ((FiniteEmbeddedWitness.toSource (workingSource H p.val a ha haR)
            (hW.mono hJ) hU hJU).toLinearMap X)) :=
      toPhysical_coordinates_fromTarget F p a ha haR r hW hb _
    _ = (QChannel.reindex (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
          (image_completed_collar F p a ha haR))).toLinearMap
        ((H.restriction hb hU hJU).toLinearMap X) := by
      rw [FiniteEmbeddedWitness.toPhysical_toSource_operator]
    _ = _ := basisCast_restriction H hb (PhysicalFixedCollar.physicalRegion_bounded F) hU
      (image_completed_collar F p a ha haR) hJU (physicalRegion_subset F p a ha haR r hWU) X

/-- The same identity for every joint operator with a finite spectator. -/
theorem toPhysical_collarChannel_ancilla (A : Type uA) [Fintype A] [DecidableEq A]
    (X : Operator (A × H.RegionBasis U hU)) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).toLinearMap
      (((FiniteSelectedReference.collarChannel F p a ha haR r hU hW hWU).ancilla A).toLinearMap X) =
    ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
      (physicalRegion_subset F p a ha haR r hWU)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (toPhysical_collarChannel F p a ha haR r hU hW hWU
    (Matrix.bipartiteBlock X i j)) x) y

/-- The canonical joint physical collar density is the literal finite
partial trace, including correlations with the entire spectator. -/
theorem toPhysical_collarChannel_ancilla_state (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU)) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState
      (((FiniteSelectedReference.collarChannel F p a ha haR r hU hW hWU).ancilla A).mapState ρ) =
    ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
      (physicalRegion_subset F p a ha haR r hWU)).ancilla A).mapState ρ := by
  apply QState.ext
  exact toPhysical_collarChannel_ancilla F p a ha haR r hU hW hWU A ρ.val

/-- Equivalently the fixed reference-coordinate density is obtained by the
canonical inverse reindexing of the physical closed-collar marginal. -/
theorem collarChannel_ancilla_state (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU)) :
    ((FiniteSelectedReference.collarChannel F p a ha haR r hU hW hWU).ancilla A).mapState ρ =
      ((PhysicalFixedCollar.fromPhysical H F).ancilla A).mapState
        (((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
          (physicalRegion_subset F p a ha haR r hWU)).ancilla A).mapState ρ) := by
  rw [← toPhysical_collarChannel_ancilla_state F p a ha haR r hU hW hWU A ρ]
  exact (PhysicalFixedCollar.fromPhysical_toPhysical H F A _).symm

/-- Reading the original-coordinate reference's complete fixed collar and
then converting to physical coordinates gives the very same literal trace. -/
theorem toPhysical_readout_reference_ancilla_state
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU)) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState
      (((TameRelativeStateFamily.readout H F p).ancilla A).mapState
        (((FiniteSelectedReference.channel p.val a ha haR fixed r hU hW hWU).ancilla A).mapState ρ)) =
    ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hU
      (physicalRegion_subset F p a ha haR r hWU)).ancilla A).mapState ρ := by
  have he : ((TameRelativeStateFamily.readout H F p).ancilla A).mapState
        (((FiniteSelectedReference.channel p.val a ha haR fixed r hU hW hWU).ancilla A).mapState ρ) =
      ((FiniteSelectedReference.collarChannel F p a ha haR r hU hW hWU).ancilla A).mapState ρ := by
    apply QState.ext
    exact FiniteSelectedReference.readout_channel_ancilla F p a ha haR r hU hW hWU A ρ.val
  rw [he]
  exact toPhysical_collarChannel_ancilla_state F p a ha haR r hU hW hWU A ρ

end ExtendibilityPaper.PhysicalFixedCollarReference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.PhysicalFixedCollarReference.image_completed_collar,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.physicalRegion_subset,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_coordinates_fromTarget,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_collarChannel,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_collarChannel_ancilla,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_collarChannel_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.collarChannel_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarReference.toPhysical_readout_reference_ancilla_state] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
