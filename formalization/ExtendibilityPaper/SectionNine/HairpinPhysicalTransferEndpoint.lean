import ExtendibilityPaper.SectionNine.HairpinPhysicalTransferHomotopy
import ExtendibilityPaper.SectionNine.BridgeCapIntrinsicHoleEndpoint
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeed

/-! The two global vacuum sectors of a target material bridge from those of
a seed bridge, under exactly the endpoint hypotheses of the whole-bridge
deformation theorems `intrinsic_disk_material_bridge_deformation` and
`connected_material_bridge_deformation`: labeled outer faces and a disk
realization of each capped body, tame disks and a common clearance. The
deformation theorem is used through its statement: it supplies a change of
source parameters and a standard connection, along which the sectors are
transported by `reparametrized_connection_global_sector_transfer`. The
disjointness of the two label ranges is derived from the two disjoint cap
sheets. With a placement of the seed bridge in a host carrying the host
vacuum statement, the target has states in both sectors. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer
universe u z
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar BridgeFrame TameStateFamily MicroRecipe
open MovingAnnuli BridgeSpine BridgeSpine.CapHandle GeometricCollar ImmersedConstraints
variable {m : ℕ} [NeZero m]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
  [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (m+1) M N} {R : ℝ} {p : Point b R}
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c}
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (m+1)) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient ((m+1)-1)) N']
  [IsManifold (𝓡∂ (m+1)) ∞ M'] [IsManifold (𝓡 ((m+1)-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b' : SmoothBoundary (m+1) M' N'} {q : Point b' R}
  {F' G' : Bool → SmoothDiskEmbedding (m+1)}
  {c' : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S' : StandardAttachment F' G' c'}

omit [NeZero m] [IsManifold (𝓡∂ (m+1)) ∞ M] [IsManifold (𝓡 ((m+1)-1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- The two labeled faces of a material bridge have disjoint ranges, since
they lie on the two disjoint cap sheets. -/
theorem disjoint_label_ranges {L : MaterialSheets S p.f} (E : MaterialBoundaryLabels L) :
    Disjoint (range (E.label false)) (range (E.label true)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  have h₀ := E.on_cap false x
  have h₁ := E.on_cap true y
  rw [hy] at h₁
  exact disjoint_left.mp L.disjoint h₀ h₁

/-- **Sector transfer for intrinsic disk endpoints.** Each endpoint is given
by its labeled faces, its puncture identity and a disk realization of its
capped body. A state in the global separate sector of the first endpoint
gives one for the second endpoint on the latter's own half-collars, and
likewise for the joint sector at clearance above `16*r`. -/
theorem intrinsic_disk_global_sector_transfer {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : IntrinsicDiskEndpoint L) (B : IntrinsicDiskEndpoint J)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ r micro : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants (m+1)).microscopic*r)
    (sq : r≤(MainScales.constants (m+1)).macroscopic*(R/8))
    {H : AmbientSpinSystem.{0,u} (Ambient (m+1))} (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations (m+1) micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants (m+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    (GlobalSeparateSectorNonempty σ p ha hw hr ref (fun i => range (A.label i)) →
      GlobalSeparateSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) ∧
    (16*r<δ → GlobalJointSectorNonempty σ p ha hw hr ref (fun i => range (A.label i)) →
      GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) := by
  obtain ⟨e,marks,conn⟩ := intrinsic_disk_material_bridge_deformation A B ft gt hδ gap gap'
  exact reparametrized_connection_global_sector_transfer A.label A.continuous A.open_range
    (disjoint_label_ranges A.toMaterialBoundaryLabels) e (fun i => range (B.label i)) marks conn
    hr hm hsmall sq σ admit

/-- **Sector transfer for connected material bridges.** The hypotheses are
those of `connected_material_bridge_deformation`: on connected material
sources, the labeled outer faces and a disk realization of each capped
body, tame disks and a common clearance. -/
theorem connected_material_global_sector_transfer [PreconnectedSpace M] [PreconnectedSpace M']
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialBoundaryLabels L) (B : MaterialBoundaryLabels J)
    (diskA : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=L.capped)
    (diskB : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=J.capped)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ r micro : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants (m+1)).microscopic*r)
    (sq : r≤(MainScales.constants (m+1)).macroscopic*(R/8))
    {H : AmbientSpinSystem.{0,u} (Ambient (m+1))} (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations (m+1) micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants (m+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    (GlobalSeparateSectorNonempty σ p ha hw hr ref (fun i => range (A.label i)) →
      GlobalSeparateSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) ∧
    (16*r<δ → GlobalJointSectorNonempty σ p ha hw hr ref (fun i => range (A.label i)) →
      GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) := by
  obtain ⟨e,marks,conn⟩ := connected_material_bridge_deformation A B diskA diskB ft gt hδ gap gap'
  exact reparametrized_connection_global_sector_transfer A.label A.continuous A.open_range
    (disjoint_label_ranges A) e (fun i => range (B.label i)) marks conn hr hm hsmall sq σ admit

section Seeded
variable {H : AmbientSpinSystem.{0,u} (Ambient (m+1))} (σ : GlobalState H.siteBasis)
  {Q : Type z} [TopologicalSpace Q] [CompactSpace Q] {t : Source H Q} {rings : Set Q}

/-- **Any carrier reached by a regular homotopy from a placed seed.** The
seed bridge `p` is placed in a host source carrying the host vacuum
statement. Every tame point joined to `p` by a standard connection of the
same labels has a state in its global separate sector, and in its global
joint sector at clearance above `16*r`. -/
theorem seeded_connection_global_sector (n : Bool → RoundBall.Boundary (m+1) → N)
    (cn : ∀ i, Continuous (n i)) (jo : ∀ i, IsOpen (range (n i)))
    (di : Disjoint (range (n false)) (range (n true)))
    {p₁ : Point b R} {δ r micro : ℝ} (conn : StandardConnection n δ p p₁)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants (m+1)).microscopic*r)
    (sq : r≤(MainScales.constants (m+1)).macroscopic*(R/8))
    (admit : ∀ Q∈standardScheduledConfigurations (m+1) micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ)
    (place : SeedGeometry p (8*r) r (fun i => range (n i)) t rings) (ringsInj : InjOn t.map rings)
    {R₀ : ℝ} (hr₀ : r≤R₀) (vacuum : place.HostVacuum σ hr ringsInj R₀ hr₀) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants (m+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    GlobalSeparateSectorNonempty σ p₁ ha hw hr ref (fun i => range (n i)) ∧
    (16*r<δ → GlobalJointSectorNonempty σ p₁ ha hw hr ref (fun i => range (n i))) := by
  intro sr hw ref ha
  have seed := place.joint_nonempty σ ha hw hr ref ringsInj hr₀ vacuum
  have move := standardConnection_global_sector_transfer n cn jo di conn hr hm hsmall sq σ admit
  exact ⟨move.1 seed.separate,fun far => move.2 far seed⟩

/-- **Seeded sectors for intrinsic disk endpoints.** -/
theorem seeded_intrinsic_disk_global_sector {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : IntrinsicDiskEndpoint L) (B : IntrinsicDiskEndpoint J)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ r micro : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants (m+1)).microscopic*r)
    (sq : r≤(MainScales.constants (m+1)).macroscopic*(R/8))
    (admit : ∀ Q∈standardScheduledConfigurations (m+1) micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ)
    (place : SeedGeometry p (8*r) r (fun i => range (A.label i)) t rings) (ringsInj : InjOn t.map rings)
    {R₀ : ℝ} (hr₀ : r≤R₀) (vacuum : place.HostVacuum σ hr ringsInj R₀ hr₀) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants (m+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    GlobalSeparateSectorNonempty σ q ha hw hr ref (fun i => range (B.label i)) ∧
    (16*r<δ → GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) := by
  intro sr hw ref ha
  have seed := place.joint_nonempty σ ha hw hr ref ringsInj hr₀ vacuum
  have move := intrinsic_disk_global_sector_transfer A B ft gt hδ gap gap' hr hm hsmall sq σ admit
  exact ⟨move.1 seed.separate,fun far => move.2 far seed⟩

/-- **Seeded sectors for connected material bridges.** -/
theorem seeded_connected_material_global_sector [PreconnectedSpace M] [PreconnectedSpace M']
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialBoundaryLabels L) (B : MaterialBoundaryLabels J)
    (diskA : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=L.capped)
    (diskB : ∃ D : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), D '' closedBall 0 1=J.capped)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ r micro : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants (m+1)).microscopic*r)
    (sq : r≤(MainScales.constants (m+1)).macroscopic*(R/8))
    (admit : ∀ Q∈standardScheduledConfigurations (m+1) micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ)
    (place : SeedGeometry p (8*r) r (fun i => range (A.label i)) t rings) (ringsInj : InjOn t.map rings)
    {R₀ : ℝ} (hr₀ : r≤R₀) (vacuum : place.HostVacuum σ hr ringsInj R₀ hr₀) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants (m+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    GlobalSeparateSectorNonempty σ q ha hw hr ref (fun i => range (B.label i)) ∧
    (16*r<δ → GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) := by
  intro sr hw ref ha
  have seed := place.joint_nonempty σ ha hw hr ref ringsInj hr₀ vacuum
  have move := connected_material_global_sector_transfer A B diskA diskB ft gt hδ gap gap' hr hm hsmall
    sq σ admit
  exact ⟨move.1 seed.separate,fun far => move.2 far seed⟩

end Seeded

end ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.disjoint_label_ranges,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.intrinsic_disk_global_sector_transfer,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.connected_material_global_sector_transfer,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.seeded_connection_global_sector,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.seeded_intrinsic_disk_global_sector,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.seeded_connected_material_global_sector] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
