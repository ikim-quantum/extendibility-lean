import ExtendibilityPaper.SectionNine.BridgeGlobalSectorRingPlacement
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedModel

/-! The seed on the fixed standard bridge transported to a second material
endpoint: the window placement of the first endpoint replaces the abstract
placement in the joined source. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open ExtendibilityPaper.Geometry Geometry.MicroRecipe Hairpin HairpinJoin ImmersedConstraints TameParameterSpace WorkingCollar
open GeometricCollar BridgeSpine BridgeSpine.CapHandle
universe u
variable {d n : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n) {S₀ : BridgeShape d}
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

/-- The disk material endpoint at `p` is placed on the window of the fixed
shape, with its labeled half-collars in the broad annuli. Then the
material endpoint at `q` has a state in its global separate sector, and in
its global joint sector at clearance above `16`. -/
theorem PhysicalModel.window_disk_material_global_sector {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    (B : FixedRealization (H:=H) F S₀) {η : ℝ} (hη : 0<η)
    (hbuf : ∀ m∈S₀.window, ∃ σ : C(closedBall (S₀.shapeMap m) η,S₀.Material),
      (∀ y, S₀.shapeMap (σ y)=y.val) ∧ σ ⟨S₀.shapeMap m,mem_closedBall_self hη.le⟩=m)
    (scale : 2*1≤(4*M.W)*η)
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : DiskMaterialEndpoint L) (E : DiskMaterialEndpoint J)
    (ft : ∀ i, (D₁ i).IsTameBoundary R) (gt : ∀ i, (D₁' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(D₁ false).image, ∀ y∈(D₁ true).image, δ≤dist x y)
    (gap' : ∀ x∈(D₁' false).image, ∀ y∈(D₁' true).image, δ≤dist x y)
    (sq : (1:ℝ)≤(MainScales.constants ((d+1)+1)).macroscopic*(R/8))
    (P : WindowPlacement S₀ p (8*1) (4*M.W) (fun i => range (A.label i))) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants ((d+1)+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt one_pos sr
    let ref := MainScales.constants_reference_le_data one_pos sr
    let ha : (0:ℝ)≤8*1 := by positivity
    GlobalSeparateSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (E.label i)) ∧
    (16*1<δ → GlobalJointSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (E.label i))) := by
  obtain ⟨place⟩ := window_seedGeometry B hη hbuf scale P
  exact M.disk_material_global_sector H g F hg hμ hseed hstep D dim A E ft gt hδ gap gap' sq place

/-- The same for endpoints specified by radial rounding data. -/
theorem PhysicalModel.window_material_global_sector {micro : ℝ} (hg : MicroExtendible H g micro 1) (hμ : 0 < micro)
    (hseed : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2)) (D : ℕ)
    (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    (B : FixedRealization (H:=H) F S₀) {η : ℝ} (hη : 0<η)
    (hbuf : ∀ m∈S₀.window, ∃ σ : C(closedBall (S₀.shapeMap m) η,S₀.Material),
      (∀ y, S₀.shapeMap (σ y)=y.val) ∧ σ ⟨S₀.shapeMap m,mem_closedBall_self hη.le⟩=m)
    (scale : 2*1≤(4*M.W)*η)
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialEndpoint L) (E : MaterialEndpoint J)
    (ft : ∀ i, (D₁ i).IsTameBoundary R) (gt : ∀ i, (D₁' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(D₁ false).image, ∀ y∈(D₁ true).image, δ≤dist x y)
    (gap' : ∀ x∈(D₁' false).image, ∀ y∈(D₁' true).image, δ≤dist x y)
    (sq : (1:ℝ)≤(MainScales.constants ((d+1)+1)).macroscopic*(R/8))
    (P : WindowPlacement S₀ p (8*1) (4*M.W) (fun i => range (A.label i))) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R)
      (MainScales.constants ((d+1)+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt one_pos sr
    let ref := MainScales.constants_reference_le_data one_pos sr
    let ha : (0:ℝ)≤8*1 := by positivity
    GlobalSeparateSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (E.label i)) ∧
    (16*1<δ → GlobalJointSectorNonempty (H:=reflectedSystem H) g q ha hw one_pos ref (fun i => range (E.label i))) := by
  obtain ⟨place⟩ := window_seedGeometry B hη hbuf scale P
  exact M.material_global_sector H g F hg hμ hseed hstep D dim A E ft gt hδ gap gap' sq place

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for decl in #[`ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.window_disk_material_global_sector,
      `ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.PhysicalModel.window_material_global_sector] do
    unless env.contains decl do throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
