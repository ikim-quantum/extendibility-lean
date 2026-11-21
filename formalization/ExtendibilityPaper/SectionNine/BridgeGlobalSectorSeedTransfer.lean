import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeed
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorEndpoint

/-! From the placement of one material bridge endpoint in a host source to
the global sectors of a second material endpoint. The seed is restricted
from the host and transported; no state on either bridge is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
universe u z
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar BridgeFrame TameStateFamily MicroRecipe MovingAnnuli
open GeometricCollar ImmersedConstraints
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

/-- The first material endpoint is placed in a host source carrying the
host vacuum statement. Then the second endpoint has a state in its global
separate sector, and in its global joint sector at clearance above `16*r`,
on its own labeled half-collars. -/
theorem seeded_disk_material_global_sector {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : DiskMaterialEndpoint L) (B : DiskMaterialEndpoint J)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ r micro : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants (m+1)).microscopic*r)
    (sq : r≤(MainScales.constants (m+1)).macroscopic*(R/8))
    {H : AmbientSpinSystem.{0,u} (Ambient (m+1))} (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations (m+1) micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ)
    {Q : Type z} [TopologicalSpace Q] [CompactSpace Q] {t : Source H Q} {rings : Set Q}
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
  have transfer := disk_material_global_sector_transfer A B ft gt hδ gap gap' hr hm hsmall sq σ admit
  exact ⟨transfer.1 seed.separate,fun far => transfer.2 far seed⟩

/-- Seeded transfer for endpoints specified by radial rounding data. -/
theorem seeded_material_global_sector {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialEndpoint L) (B : MaterialEndpoint J)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (F' i).IsTameBoundary R)
    {δ r micro : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(F' false).image, ∀ y∈(F' true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants (m+1)).microscopic*r)
    (sq : r≤(MainScales.constants (m+1)).macroscopic*(R/8))
    {H : AmbientSpinSystem.{0,u} (Ambient (m+1))} (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations (m+1) micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ)
    {Q : Type z} [TopologicalSpace Q] [CompactSpace Q] {t : Source H Q} {rings : Set Q}
    (place : SeedGeometry p (8*r) r (fun i => range (A.label i)) t rings) (ringsInj : InjOn t.map rings)
    {R₀ : ℝ} (hr₀ : r≤R₀) (vacuum : place.HostVacuum σ hr ringsInj R₀ hr₀) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants (m+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    GlobalSeparateSectorNonempty σ q ha hw hr ref (fun i => range (B.label i)) ∧
    (16*r<δ → GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) :=
  seeded_disk_material_global_sector A.toDisk B.toDisk ft gt hδ gap gap' hr hm hsmall sq σ admit place ringsInj hr₀ vacuum

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.seeded_material_global_sector do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
