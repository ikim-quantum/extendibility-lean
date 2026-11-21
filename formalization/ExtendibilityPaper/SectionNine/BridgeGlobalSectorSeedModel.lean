import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedHairpin
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedTransfer
import ExtendibilityPaper.SectionNine.HairpinCoordinates

/-! The hairpin model seed transported to a second material endpoint. One
microscopic hypothesis on the original system gives both the joined vacuum
and, through the change of frame, the reference tests of the transport in
the reflected system in which the bridges are placed. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open ExtendibilityPaper.Geometry Geometry.MicroRecipe Hairpin ImmersedConstraints TameParameterSpace WorkingCollar
open GeometricCollar BridgeSpine BridgeSpine.CapHandle
universe u
variable {d n : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n)
variable {X N : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace ((d+1)+1)) X]
  [TopologicalSpace N] [ChartedSpace (Geometry.Ambient (((d+1)+1)-1)) N]
  [IsManifold (𝓡∂ ((d+1)+1)) ∞ X] [IsManifold (𝓡 (((d+1)+1)-1)) ∞ N] [CompactSpace X] [T2Space X]
variable {b : SmoothBoundary ((d+1)+1) X N} {R : ℝ} {p : Point b R}
variable {D₁ D₂ : Bool → SmoothDiskEmbedding ((d+1)+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Geometry.Ambient (d+1)) (Geometry.Ambient ((d+1)+1))}
  {S : StandardAttachment D₁ D₂ c}
variable {X' N' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace ((d+1)+1)) X']
  [TopologicalSpace N'] [ChartedSpace (Geometry.Ambient (((d+1)+1)-1)) N']
  [IsManifold (𝓡∂ ((d+1)+1)) ∞ X'] [IsManifold (𝓡 (((d+1)+1)-1)) ∞ N'] [CompactSpace X'] [T2Space X']
  {b' : SmoothBoundary ((d+1)+1) X' N'} {q : Point b' R}
  {D₁' D₂' : Bool → SmoothDiskEmbedding ((d+1)+1)}
  {c' : Bool → OpenPartialHomeomorph (ℝ × Geometry.Ambient (d+1)) (Geometry.Ambient ((d+1)+1))}
  {S' : StandardAttachment D₁' D₂' c'}

/-- The material endpoint at `p` is placed in the fixed joined source with
its labeled half-collars in the marked annuli. Then the material endpoint at
`q` has a state in its global separate sector, and in its global joint
sector at clearance above `16`, for the same global state in the reflected
system. No state on either bridge and no readout equation is assumed. -/
theorem PhysicalModel.disk_material_global_sector {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : DiskMaterialEndpoint L) (B : DiskMaterialEndpoint J)
    (ft : ∀ i, (D₁ i).IsTameBoundary R) (gt : ∀ i, (D₁' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(D₁ false).image, ∀ y∈(D₁ true).image, δ≤dist x y)
    (gap' : ∀ x∈(D₁' false).image, ∀ y∈(D₁' true).image, δ≤dist x y)
    (sq : (1:ℝ)≤(MainScales.constants ((d+1)+1)).macroscopic*(R/8))
    (place : SeedGeometry p (8*1) 1 (fun i => range (A.label i)) (fixedSource (H:=H) F) (joinedRings (H:=H) F)) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants ((d+1)+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt one_pos sr
    let ref := MainScales.constants_reference_le_data one_pos sr
    let ha : (0:ℝ)≤8*1 := by positivity
    GlobalSeparateSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (B.label i)) ∧
    (16*1<δ → GlobalJointSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (B.label i))) :=
  seeded_disk_material_global_sector A B ft gt hδ gap gap' one_pos hμ (by simpa only [mul_one] using hseed) sq
    (H:=reflectedSystem H) g (microExtendible_reframe H (LinearIsometryEquiv.neg ℝ) g hg)
    place (joinedRings_embedded (H:=H) F) (MainScales.constants_reference_le_data one_pos M.macroScale)
    (M.hostVacuum H g F hg hμ hseed hstep D dim place)

/-- Model sector transfer for endpoints specified by radial rounding data. -/
theorem PhysicalModel.material_global_sector {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialEndpoint L) (B : MaterialEndpoint J)
    (ft : ∀ i, (D₁ i).IsTameBoundary R) (gt : ∀ i, (D₁' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(D₁ false).image, ∀ y∈(D₁ true).image, δ≤dist x y)
    (gap' : ∀ x∈(D₁' false).image, ∀ y∈(D₁' true).image, δ≤dist x y)
    (sq : (1:ℝ)≤(MainScales.constants ((d+1)+1)).macroscopic*(R/8))
    (place : SeedGeometry p (8*1) 1 (fun i => range (A.label i)) (fixedSource (H:=H) F) (joinedRings (H:=H) F)) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants ((d+1)+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt one_pos sr
    let ref := MainScales.constants_reference_le_data one_pos sr
    let ha : (0:ℝ)≤8*1 := by positivity
    GlobalSeparateSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (B.label i)) ∧
    (16*1<δ → GlobalJointSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (B.label i))) :=
  M.disk_material_global_sector H g F hg hμ hseed hstep D dim A.toDisk B.toDisk ft gt hδ gap gap' sq place

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.material_global_sector do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
