import ExtendibilityPaper.SectionNine.HairpinChartedBridgeVacuum
import ExtendibilityPaper.SectionNine.BridgeOuterLabelsDilation
import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleNormalized

/-! # Vacuum-sector nonemptiness in the target bridge's physical units -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace Hairpin HairpinJoin HairpinPhysicalScale
open HairpinSeedGeometry.Shoulder ImmersedConstraints BridgeSpine BridgeSpine.CapHandle
universe u
variable {d : ℕ} {Y B : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d+2)) Y]
  [TopologicalSpace B] [ChartedSpace (Geometry.Ambient ((d+2)-1)) B]
  [IsManifold (𝓡∂ (d+2)) ∞ Y] [IsManifold (𝓡 ((d+2)-1)) ∞ B] [CompactSpace Y] [T2Space Y]
  {b : SmoothBoundary (d+2) Y B} {Q : ℝ} (q : Point b Q)
local notation "V" => Hairpin.Ambient d

private theorem normalize_radius {factor Q t : ℝ} (ht : 0 < t) (bound : t ≤ factor * (Q / 8)) :
    1 ≤ factor * ((t⁻¹ * Q) / 8) := by
  rw [show factor * ((t⁻¹ * Q) / 8) = (factor * (Q / 8)) / t by ring]
  exact (le_div_iff₀ ht).mpr (by simpa using bound)

/-- Theorem 9.11 for an independently charted bridge, in every dimension
at least two and at every admissible data radius. -/
theorem charted_bridge_physical_nonempty (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) (k : ImmersedRegion (d+2) Y B) (ik : Injective k.map)
    (model : range k.map=roundSource u v r) (G : Bool → SmoothDiskEmbedding (d+2))
    (gt : ∀ i, (G i).IsTameBoundary Q) (c : OuterFaceLabels k q u v r G)
    {δ : ℝ} (hδ : 0≤δ) (gap : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    {data micro : ℝ} (hd : 0<data) (hm : 0 < micro)
    (sq : data≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} V) (g : GlobalState H.siteBasis) (ext : MicroExtendible H g micro data)
    (hsmall : micro≤(MainScales.constants (d+2)).microscopic*data)
    (hstep : micro≤data*(1/(294912*((2*depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [q.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hd sr
    let ref := MainScales.constants_reference_le_data hd sr
    let ha : 0≤8*data := by positivity
    GlobalSeparateSectorNonempty (H:=H) g q ha hw hd ref (fun i => range (c.label i)) ∧
      (16*data<δ → GlobalJointSectorNonempty (H:=H) g q ha hw hd ref (fun i => range (c.label i))) := by
  intro sr hw ref ha
  let A := normalizedSystem H hd
  let J := reflectedSystem A
  have hμ := microExtendible_reframe A (LinearIsometryEquiv.neg ℝ) g (normalized_microExtendible H g hd ext)
  obtain ⟨D',dim'⟩ := exists_unit_dimension_bound_similar H (normalizer d hd) D dim
  have stage : (1:ℝ)≤(MainScales.constants (d+2)).macroscopic*((data⁻¹*Q)/8) := normalize_radius hd sq
  have hstep' : micro/data ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) :=
    (div_le_iff₀ hd).mpr (by simpa only [mul_comm data] using hstep)
  let L := LinearIsometryEquiv.refl ℝ V
  let F i := (G i).similarity 0 data⁻¹ (inv_pos.mpr hd) L
  have ft (i) := SmoothDiskEmbedding.IsTameBoundary.similarity (G i) 0 data⁻¹ (inv_pos.mpr hd) L (gt i)
  let C := c.dilate data⁻¹ (inv_pos.mpr hd)
  have unit := charted_bridge_nonempty (normalizedPoint hd q) u v hu hv sep hr small k ik model F ft C
    (mul_nonneg (inv_nonneg.mpr hd.le) hδ) (dilated_filling_gap data⁻¹ (inv_pos.mpr hd) gap)
    stage J g hμ (div_pos hm hd) ((div_le_iff₀ hd).mpr hsmall) hstep' D' (reflected_dimension_bound A dim')
  refine ⟨(separate_normalized_iff_physical H g hd q _ ha hw ref _ _ _).mp unit.1,fun far => ?_⟩
  apply (joint_normalized_iff_physical H g hd q _ ha hw ref _ _ _).mp
  apply unit.2
  rw [←div_eq_inv_mul]
  exact (lt_div_iff₀ hd).mpr (by simpa using far)

end ExtendibilityPaper.SectionNine.GeometricCollar
#print axioms ExtendibilityPaper.SectionNine.GeometricCollar.charted_bridge_physical_nonempty
