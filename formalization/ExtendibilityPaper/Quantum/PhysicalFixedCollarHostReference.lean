import ExtendibilityPaper.Quantum.PhysicalFixedCollarSubsource

/-!
# A common host collar determines the joint physical reference

The closed collar of an embedded subsource selects an actual set of host
occurrences. Its physical coordinates are invertible. Consequently prescribing
its joint physical marginal is equivalent to prescribing the literal host
restriction, using the finite reference on precisely those occurrences.
Nothing here assumes that the remainder of the host is physically embedded.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.PhysicalFixedCollarHostReference
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily TameCoreReadout ImmersedConstraints FiniteSystem
open PhysicalFixedCollarSubsource
universe u v w z uA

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
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type z} [TopologicalSpace P] [CompactSpace P] {t : Source H P}
variable (F : Reference b R fixed) (p : Region F)
variable {a : ℝ} {ha : 0≤a} {haR : a<R}
variable (e : SourceEmbedding (workingSource H p.val a ha haR) t)
variable {K : Set P} (hK : hostCollar F p e = K)

/-- Naming the source collar retains its canonical physical-label bijection. -/
def hostBasisEquivOn : t.RegionBasis K ≃ PhysicalFixedCollar.PhysicalBasis H F :=
  hK ▸ hostBasisEquiv F p e

theorem hostCoordinatesOn_eq_reindex :
    hostCoordinatesOn F p e hK = QChannel.reindex (hostBasisEquivOn F p e hK) := by
  subst K
  rfl

/-- The inverse acts only on the selected host collar occurrences. -/
def inverseHostCoordinates : QChannel (PhysicalFixedCollar.PhysicalBasis H F) (t.RegionBasis K) :=
  QChannel.reindex (hostBasisEquivOn F p e hK).symm

theorem inverseHostCoordinates_hostCoordinatesOn
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis K)) :
    ((inverseHostCoordinates F p e hK).ancilla A).mapState
      (((hostCoordinatesOn F p e hK).ancilla A).mapState ρ) = ρ := by
  rw [hostCoordinatesOn_eq_reindex]
  exact QChannel.reindex_ancilla_symm_mapState (hostBasisEquivOn F p e hK) ρ

theorem hostCoordinatesOn_inverseHostCoordinates
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × PhysicalFixedCollar.PhysicalBasis H F)) :
    ((hostCoordinatesOn F p e hK).ancilla A).mapState
      (((inverseHostCoordinates F p e hK).ancilla A).mapState ρ) = ρ := by
  rw [hostCoordinatesOn_eq_reindex]
  exact QChannel.reindex_ancilla_inverse_mapState (hostBasisEquivOn F p e hK) ρ

/-- These coordinates are bijective on full joint states, not just marginals. -/
theorem hostCoordinatesOn_ancilla_bijective
    (A : Type uA) [Fintype A] [DecidableEq A] :
    Function.Bijective ((hostCoordinatesOn F p e hK).ancilla A).mapState := by
  exact ⟨Function.LeftInverse.injective (inverseHostCoordinates_hostCoordinatesOn F p e hK A),
    Function.RightInverse.surjective (hostCoordinatesOn_inverseHostCoordinates F p e hK A)⟩

private theorem hostBasisEquiv_eq
    (hb : Bornology.IsBounded (t.map '' hostCollar F p e)) :
    hostBasisEquiv F p e =
      (FiniteEmbeddedWitness.basisEquiv t (hostCollar_injOn F p e) hb).trans
        (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F) (image_hostCollar F p e)) := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  change (hostBasisEquiv F p e).symm ψ i =
    (FiniteEmbeddedWitness.basisEquiv t (hostCollar_injOn F p e) hb).symm
      ((basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
        (image_hostCollar F p e)).symm ψ) i
  rw [hostBasisEquiv_symm_apply,FiniteEmbeddedWitness.basisEquiv_symm_apply,basisCast_symm_apply]
  rfl

variable {V : Set (Ambient d)} (hV : Bornology.IsBounded V)
variable (hBV : PhysicalFixedCollar.physicalRegion F ⊆ V)

include hK hBV in
omit [CompactSpace P] in
/-- Containment in the finite reference domain follows from the actual
physical image, without identifying any other host occurrences. -/
theorem image_subset : t.map '' K ⊆ V := by
  rw [image_of_image_eq F p e hK]
  exact hBV

/-- The finite reference on the host collar is exactly its literal physical
partial trace after canonical coordinates, on every operator. -/
theorem hostCoordinatesOn_toSource (X : Operator (H.RegionBasis V hV)) :
    (hostCoordinatesOn F p e hK).toLinearMap
      ((FiniteEmbeddedWitness.toSource t (injOn_of_image_eq F p e hK) hV
        (image_subset F p e hK hBV)).toLinearMap X) =
      (H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV hBV).toLinearMap X := by
  subst K
  let hKV : t.map '' hostCollar F p e ⊆ V := image_subset F p e rfl hBV
  let hb := hV.subset hKV
  calc
    _ = (QChannel.reindex (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
          (image_hostCollar F p e))).toLinearMap
        ((FiniteEmbeddedWitness.toPhysical t (hostCollar_injOn F p e) hb).toLinearMap
          ((FiniteEmbeddedWitness.toSource t (hostCollar_injOn F p e) hV hKV).toLinearMap X)) := by
      simp only [hostCoordinatesOn,hostCoordinates]
      rw [hostBasisEquiv_eq F p e hb]
      rfl
    _ = (QChannel.reindex (basisCast H hb (PhysicalFixedCollar.physicalRegion_bounded F)
          (image_hostCollar F p e))).toLinearMap ((H.restriction hb hV hKV).toLinearMap X) := by
      rw [FiniteEmbeddedWitness.toPhysical_toSource_operator]
    _ = _ := basisCast_restriction H hb (PhysicalFixedCollar.physicalRegion_bounded F) hV
      (image_hostCollar F p e) hKV hBV X

theorem hostCoordinatesOn_toSource_ancilla
    (A : Type uA) [Fintype A] [DecidableEq A] (X : Operator (A × H.RegionBasis V hV)) :
    ((hostCoordinatesOn F p e hK).ancilla A).toLinearMap
      (((FiniteEmbeddedWitness.toSource t (injOn_of_image_eq F p e hK) hV
        (image_subset F p e hK hBV)).ancilla A).toLinearMap X) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV hBV).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (hostCoordinatesOn_toSource F p e hK hV hBV
    (Matrix.bipartiteBlock X i j)) x) y

theorem hostCoordinatesOn_toSource_ancilla_state
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis V hV)) :
    ((hostCoordinatesOn F p e hK).ancilla A).mapState
      (((FiniteEmbeddedWitness.toSource t (injOn_of_image_eq F p e hK) hV
        (image_subset F p e hK hBV)).ancilla A).mapState ρ) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV hBV).ancilla A).mapState ρ := by
  apply QState.ext
  exact hostCoordinatesOn_toSource_ancilla F p e hK hV hBV A ρ.val

/-- The inverse coordinates give the same actual reference state on K. -/
theorem inverseHostCoordinates_restriction_ancilla_state
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis V hV)) :
    ((inverseHostCoordinates F p e hK).ancilla A).mapState
      (((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV hBV).ancilla A).mapState ρ) =
      ((FiniteEmbeddedWitness.toSource t (injOn_of_image_eq F p e hK) hV
        (image_subset F p e hK hBV)).ancilla A).mapState ρ := by
  rw [← hostCoordinatesOn_toSource_ancilla_state F p e hK hV hBV A ρ,
    inverseHostCoordinates_hostCoordinatesOn]

/-- A physical reference equation is equivalent to the literal host equation
on the same source occurrences. The reference state may be an arbitrary joint
state on the finite physical window; no extension outside it is assumed. -/
theorem readout_eq_iff_host_restriction {W : Set P}
    (hW : e.map '' visibleRegion b a ⊆ W)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρhost : QState (A × t.RegionBasis W)) (ρphys : QState (A × H.RegionBasis V hV)) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState
        (((TameRelativeStateFamily.readout H F p).ancilla A).mapState
          (((SelectedSubsourceReadout.channel e hW).ancilla A).mapState ρhost)) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded F) hV hBV).ancilla A).mapState ρphys
    ↔ ((t.restriction (subset_of_image_eq F p e hK hW)).ancilla A).mapState ρhost =
      ((FiniteEmbeddedWitness.toSource t (injOn_of_image_eq F p e hK) hV
        (image_subset F p e hK hBV)).ancilla A).mapState ρphys := by
  rw [readout_channel_of_image_eq_ancilla_state F p e hK hW A ρhost,
    ← hostCoordinatesOn_toSource_ancilla_state F p e hK hV hBV A ρphys]
  exact (hostCoordinatesOn_ancilla_bijective F p e hK A).injective.eq_iff

end ExtendibilityPaper.PhysicalFixedCollarHostReference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostBasisEquivOn,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_eq_reindex,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.inverseHostCoordinates,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.inverseHostCoordinates_hostCoordinatesOn,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_inverseHostCoordinates,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_ancilla_bijective,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.image_subset,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_toSource,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_toSource_ancilla,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.hostCoordinatesOn_toSource_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.inverseHostCoordinates_restriction_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarHostReference.readout_eq_iff_host_restriction] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
