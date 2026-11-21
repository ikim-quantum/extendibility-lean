import ExtendibilityPaper.SectionNine.BridgeGlobalSectorTransfer
import ExtendibilityPaper.SectionNine.BridgeCapMaterialEndpoint

/-! Transfer of global vacuum-sector nonemptiness between the two original
material bridge endpoints, each in its own material register. The round
charts are those constructed from the endpoint data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
universe u
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar BridgeFrame TameStateFamily MicroRecipe MovingAnnuli
open GeometricCollar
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

/-- A state in the global separate sector of the first material endpoint
supplies one for the second endpoint on the latter's own labeled
half-collars, and likewise for the joint sector at clearance above `16*r`.
The references are the global state itself: its `ofGlobalState` ball data
on the whole space and its marginals on the physical half-collars. -/
theorem disk_material_global_sector_transfer {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : DiskMaterialEndpoint L) (B : DiskMaterialEndpoint J)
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
  intro sr hw ref ha
  let u : Ambient (m+1) := EuclideanSpace.single 0 (1:ℝ)
  have unit : ‖u‖=1 := by simp [u]
  have hu : ‖u‖≤1 := unit.le
  have hv : ‖-u‖≤1 := by rwa [norm_neg]
  have sep : 2≤dist u (-u) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ u,norm_smul,unit]
    norm_num
  obtain ⟨j,ij,mj,a,la⟩ := A.round_chart u (-u) hu hv sep (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨k,ik,mk,b₂,lb⟩ := B.round_chart u (-u) hu hv sep (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have hd : 2 ≤ m+1 := by have := NeZero.pos m; omega
  have transfer := charted_global_sector_transfer hd j k p q ij ik u (-u) hu hv sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num) mj mk F F' ft gt a b₂ hδ gap gap' hr hm hsmall sq σ admit
  rw [la,lb] at transfer
  exact transfer

/-- Global sector transfer for endpoints with radial rounding data. -/
theorem material_global_sector_transfer {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialEndpoint L) (B : MaterialEndpoint J)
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
      GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (B.label i))) :=
  disk_material_global_sector_transfer A.toDisk B.toDisk ft gt hδ gap gap' hr hm hsmall sq σ admit

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.material_global_sector_transfer do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
