import ExtendibilityPaper.Quantum.PhysicalFixedCollarHostReference

/-!
# The same host collar has the same joint physical reference

Two completed subsources may have different source manifolds and boundary
manifolds. If their fixed collars select the same actual host occurrences,
prescribing the physical joint reference on one prescribes it on the other.
The proof compares their literal restrictions to that common host region;
it requires no extension, data consistency, or injectivity away from the collar.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.CommonPhysicalFixedCollar
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem
open PhysicalFixedCollarSubsource

universe u vX wX vY wY z uA
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type z} [TopologicalSpace P] [CompactSpace P] {t : Source H P}
variable {MX : Type vX} [TopologicalSpace MX] [ChartedSpace (EuclideanHalfSpace d) MX]
variable {NX : Type wX} [TopologicalSpace NX] [ChartedSpace (Ambient (d-1)) NX]
variable [IsManifold (𝓡∂ d) ∞ MX] [IsManifold (𝓡 (d-1)) ∞ NX]
variable [CompactSpace MX] [T2Space MX]
variable {bX : SmoothBoundary d MX NX} {RX : ℝ} {fixedX : Set NX}
variable (FX : Reference bX RX fixedX) (pX : Region FX)
variable {aX : ℝ} {haX : 0≤aX} {haRX : aX<RX}
variable (eX : SourceEmbedding (workingSource H pX.val aX haX haRX) t)
variable {MY : Type vY} [TopologicalSpace MY] [ChartedSpace (EuclideanHalfSpace d) MY]
variable {NY : Type wY} [TopologicalSpace NY] [ChartedSpace (Ambient (d-1)) NY]
variable [IsManifold (𝓡∂ d) ∞ MY] [IsManifold (𝓡 (d-1)) ∞ NY]
variable [CompactSpace MY] [T2Space MY]
variable {bY : SmoothBoundary d MY NY} {RY : ℝ} {fixedY : Set NY}
variable (FY : Reference bY RY fixedY) (pY : Region FY)
variable {aY : ℝ} {haY : 0≤aY} {haRY : aY<RY}
variable (eY : SourceEmbedding (workingSource H pY.val aY haY haRY) t)
variable {K : Set P} (hKX : hostCollar FX pX eX = K) (hKY : hostCollar FY pY eY = K)

include hKX hKY in
omit [CompactSpace P] in
/-- Equality of actual collar occurrences implies equality of their physical
regions, even when the two original source types differ. -/
theorem physicalRegion_eq :
    PhysicalFixedCollar.physicalRegion FX = PhysicalFixedCollar.physicalRegion FY :=
  (image_of_image_eq FX pX eX hKX).symm.trans (image_of_image_eq FY pY eY hKY)

variable {V : Set (Ambient d)} (hV : Bornology.IsBounded V)
variable (hBX : PhysicalFixedCollar.physicalRegion FX ⊆ V)

include hKX hKY hBX in
omit [CompactSpace P] in
/-- A physical reference window containing the first collar also contains the
second; this follows from the common host occurrences. -/
theorem physicalRegion_subset : PhysicalFixedCollar.physicalRegion FY ⊆ V := by
  rw [← physicalRegion_eq FX pX eX FY pY eY hKX hKY]
  exact hBX

variable {W : Set P}
variable (hWX : eX.map '' visibleRegion bX aX ⊆ W)
variable (hWY : eY.map '' visibleRegion bY aY ⊆ W)

include hKX hKY in
/-- Both physical reference equations are precisely the same equation on K.
The spectator and both joint states are arbitrary. -/
theorem readout_eq_iff (hBY : PhysicalFixedCollar.physicalRegion FY ⊆ V)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρhost : QState (A × t.RegionBasis W)) (ρphys : QState (A × H.RegionBasis V hV)) :
    (((PhysicalFixedCollar.toPhysical H FX).ancilla A).mapState
        (((TameRelativeStateFamily.readout H FX pX).ancilla A).mapState
          (((SelectedSubsourceReadout.channel eX hWX).ancilla A).mapState ρhost)) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FX) hV hBX).ancilla A).mapState ρphys)
    ↔
    (((PhysicalFixedCollar.toPhysical H FY).ancilla A).mapState
        (((TameRelativeStateFamily.readout H FY pY).ancilla A).mapState
          (((SelectedSubsourceReadout.channel eY hWY).ancilla A).mapState ρhost)) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FY) hV hBY).ancilla A).mapState ρphys) := by
  rw [PhysicalFixedCollarHostReference.readout_eq_iff_host_restriction
      FX pX eX hKX hV hBX hWX A ρhost ρphys,
    PhysicalFixedCollarHostReference.readout_eq_iff_host_restriction
      FY pY eY hKY hV hBY hWY A ρhost ρphys]

/-- Transfer the joint physical reference from X to Y using only their actual
common host collar. No quantum fixed-readout premise on Y is needed. -/
theorem transfer_readout
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρhost : QState (A × t.RegionBasis W)) (ρphys : QState (A × H.RegionBasis V hV))
    (hX : ((PhysicalFixedCollar.toPhysical H FX).ancilla A).mapState
        (((TameRelativeStateFamily.readout H FX pX).ancilla A).mapState
          (((SelectedSubsourceReadout.channel eX hWX).ancilla A).mapState ρhost)) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FX) hV hBX).ancilla A).mapState ρphys) :
    ((PhysicalFixedCollar.toPhysical H FY).ancilla A).mapState
        (((TameRelativeStateFamily.readout H FY pY).ancilla A).mapState
          (((SelectedSubsourceReadout.channel eY hWY).ancilla A).mapState ρhost)) =
      ((H.restriction (PhysicalFixedCollar.physicalRegion_bounded FY) hV
        (physicalRegion_subset FX pX eX FY pY eY hKX hKY hBX)).ancilla A).mapState ρphys := by
  exact (readout_eq_iff FX pX eX FY pY eY hKX hKY hV hBX hWX hWY
    (physicalRegion_subset FX pX eX FY pY eY hKX hKY hBX) A ρhost ρphys).mp hX

/-- The identity source inclusion keeps each occurrence, including repeated
physical labels, unchanged. -/
def identityEmbedding (t : Source H P) : SourceEmbedding t t where
  map := id
  injective := Function.injective_id
  physical _ := rfl

private def regionSiteCast (t : Source H P) {V W : Set P} (h : V=W) :
    t.regionSites V ≃ t.regionSites W where
  toFun i := ⟨i.val,(t.mem_regionSites W _).mpr (h ▸ (t.mem_regionSites V _).mp i.property)⟩
  invFun i := ⟨i.val,(t.mem_regionSites V _).mpr (h.symm ▸ (t.mem_regionSites W _).mp i.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def regionBasisCast (t : Source H P) {V W : Set P} (h : V=W) :
    t.RegionBasis V ≃ t.RegionBasis W :=
  Equiv.piCongrLeft' (fun i : t.regionSites V => t.localBasis i.val) (regionSiteCast t h)

omit [NeZero d] in
private theorem regionBasisCast_symm_apply (t : Source H P) {V W : Set P} (h : V=W)
    (ψ : t.RegionBasis W) (i : t.regionSites V) :
    (regionBasisCast t h).symm ψ i = ψ (regionSiteCast t h i) := by
  subst W
  rfl

omit [NeZero d] in
private theorem regionBasisCast_symm_restriction (t : Source H P) {V W : Set P}
    (h : V=W) (hWV : W⊆V) (X : Operator (t.RegionBasis V)) :
    (QChannel.reindex (regionBasisCast t h).symm).toLinearMap
      ((t.restriction hWV).toLinearMap X) = X := by
  subst W
  change (t.restriction hWV).toLinearMap X = X
  exact FiniteSystem.restriction_self X

omit [NeZero d] in
private theorem identity_basisEquiv (t : Source H P) (V : Set P) :
    (identityEmbedding t).basisEquiv V =
      regionBasisCast t (by simp [identityEmbedding] : V = (identityEmbedding t).map '' V) := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  rw [SourceEmbedding.basisEquiv_symm_apply,regionBasisCast_symm_apply]
  rfl

omit [NeZero d] in
/-- Pullback along the identity is the identity on every operator. -/
theorem identity_pullback_operator (t : Source H P) (V : Set P)
    (X : Operator (t.RegionBasis V)) :
    ((identityEmbedding t).pullback
      (by simp [identityEmbedding] : (identityEmbedding t).map '' V ⊆ V)).toLinearMap X = X := by
  change (QChannel.reindex ((identityEmbedding t).basisEquiv V).symm).toLinearMap
    ((t.restriction (by simp [identityEmbedding] :
      (identityEmbedding t).map '' V ⊆ V)).toLinearMap X) = X
  rw [identity_basisEquiv]
  exact regionBasisCast_symm_restriction t _ _ X

/-- The completed identity subsource reads an original joint state back in
exactly its original coordinates. -/
theorem identity_channel_fromOriginal_ancilla_state (p : Point bX RX)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    ((SelectedSubsourceReadout.channel
      (identityEmbedding (workingSource H p aX haX haRX))
      (by simp [identityEmbedding] :
        (identityEmbedding (workingSource H p aX haX haRX)).map '' visibleRegion bX aX ⊆
          visibleRegion bX aX)).ancilla A).mapState
      (((fromOriginal aX haX haRX p).ancilla A).mapState ρ) = ρ := by
  rw [SelectedSubsourceReadout.channel,QChannel.mapState_ancilla_comp]
  have hi : ((SourceEmbedding.pullback
      (identityEmbedding (workingSource H p aX haX haRX))
      (by simp [identityEmbedding] :
        (identityEmbedding (workingSource H p aX haX haRX)).map '' visibleRegion bX aX ⊆
          visibleRegion bX aX)).ancilla A).mapState
        (((fromOriginal aX haX haRX p).ancilla A).mapState ρ) =
      ((fromOriginal aX haX haRX p).ancilla A).mapState ρ := by
    apply QState.ext
    ext ⟨i,x⟩ ⟨j,y⟩
    exact congrFun (congrFun (identity_pullback_operator (workingSource H p aX haX haRX)
      (visibleRegion bX aX) (Matrix.bipartiteBlock
        (((fromOriginal aX haX haRX p).ancilla A).mapState ρ).val i j)) x) y
  rw [hi]
  exact toOriginal_fromOriginal_ancilla aX haX haRX A p ρ

end ExtendibilityPaper.CommonPhysicalFixedCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.CommonPhysicalFixedCollar.physicalRegion_eq,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.physicalRegion_subset,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.readout_eq_iff,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.transfer_readout,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.identityEmbedding,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.identity_pullback_operator,
      ``ExtendibilityPaper.CommonPhysicalFixedCollar.identity_channel_fromOriginal_ancilla_state] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
