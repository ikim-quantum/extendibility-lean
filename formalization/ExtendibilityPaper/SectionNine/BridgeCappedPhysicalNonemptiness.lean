import ExtendibilityPaper.SectionNine.BridgeChartedPhysicalNonemptiness
import ExtendibilityPaper.SectionNine.BridgeCapIntrinsicHoleEndpoint

/-! # The physical sectors of a bridge with a smoothly capped material disk

The input describes only the target. Rectifying its two filled holes gives
the material chart and carries its original boundary labels into the theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace Hairpin GeometricCollar
open HairpinSeedGeometry.Shoulder ImmersedConstraints
universe u
variable {d : ℕ} {Y B : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d+2)) Y]
  [TopologicalSpace B] [ChartedSpace (Geometry.Ambient ((d+2)-1)) B]
  [IsManifold (𝓡∂ (d+2)) ∞ Y] [IsManifold (𝓡 ((d+2)-1)) ∞ B] [CompactSpace Y] [T2Space Y]
  {b : SmoothBoundary (d+2) Y B} {Q : ℝ} {q : Point b Q}
  {F I : Bool → SmoothDiskEmbedding (d+2)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Geometry.Ambient (d+1)) (Hairpin.Ambient d)}
  {S : StandardAttachment F I c} {sheet : MaterialSheets S q.f}

/-- Both conclusions of Theorem 9.11 for a target whose capped material
is a smooth disk. No separate identification with the round model is needed. -/
theorem intrinsic_disk_bridge_nonempty (E : IntrinsicDiskEndpoint sheet)
    (ft : ∀ i, (F i).IsTameBoundary Q) {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    {data micro : ℝ} (hd : 0<data) (hm : 0 < micro)
    (sq : data≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (g : GlobalState H.siteBasis)
    (ext : MicroExtendible H g micro data) (hsmall : micro≤(MainScales.constants (d+2)).microscopic*data)
    (hstep : micro≤data*(1/(294912*((2*depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [q.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hd sr
    let ref := MainScales.constants_reference_le_data hd sr
    let ha : 0≤8*data := by positivity
    GlobalSeparateSectorNonempty (H:=H) g q ha hw hd ref (fun i => range (E.label i)) ∧
      (16*data<δ → GlobalJointSectorNonempty (H:=H) g q ha hw hd ref (fun i => range (E.label i))) := by
  intro sr hw ref ha
  let v : Hairpin.Ambient d := EuclideanSpace.single 0 (1:ℝ)
  have unit : ‖v‖=1 := by simp [v]
  have hu := unit.le
  have hv : ‖-v‖≤1 := by rwa [norm_neg]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨k,ik,model,labels,eq⟩ := E.round_chart v (-v) hu hv sep (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have sectors := charted_bridge_physical_nonempty q v (-v) hu hv sep (by norm_num : (0:ℝ)<1/4)
    (by norm_num) k ik model F ft labels hδ gap hd hm sq H g ext hsmall hstep D dim
  simpa only [eq] using sectors

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.intrinsic_disk_bridge_nonempty
