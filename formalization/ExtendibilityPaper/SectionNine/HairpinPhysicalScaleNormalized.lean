import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleModel
import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleSector
import ExtendibilityPaper.SectionNine.HairpinPhysicalScalePlacement

/-! Reflection plus scaling for the existing model theorem. The hairpin
theorem `PhysicalModel.material_global_sector` concludes the two global
sectors of a material endpoint for the reflected system at reference radius
one. Applied to the normalized system, its conclusion is a statement about
the same spins at the positions `r₁⁻¹ • x` and about the endpoint dilated by
`r₁⁻¹`. Scale covariance of the two global sectors turns it into the
statement about the given system and the given endpoint at reference radius
`r₁` and working width `8*r₁`, with the same labels of the half-collars. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalScale
open ExtendibilityPaper.Geometry Geometry.MicroRecipe Hairpin ImmersedConstraints TameParameterSpace WorkingCollar
open GeometricCollar BridgeSpine BridgeSpine.CapHandle HairpinSeedGeometry.Shoulder
universe u
variable {d n : ℕ} (M : PhysicalModel.{u} d) (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d))
  (g : GlobalState H.siteBasis)
variable (F : ChainFinger d M.R M.ε M.positive M.bound n) {r₁ : ℝ} (hr₁ : 0 < r₁)
variable {X N : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace ((d+1)+1)) X]
  [TopologicalSpace N] [ChartedSpace (Geometry.Ambient (((d+1)+1)-1)) N]
  [IsManifold (𝓡∂ ((d+1)+1)) ∞ X] [IsManifold (𝓡 (((d+1)+1)-1)) ∞ N] [CompactSpace X] [T2Space X]
variable {b : SmoothBoundary ((d+1)+1) X N} {R : ℝ}

/-- The material endpoint in the normalized units: the same source and
boundary, with the immersion dilated by `r₁⁻¹` about the origin, the same
unit normal and the tame radius `r₁⁻¹ * R`. -/
def normalizedPoint (p : Point b R) : Point b (r₁⁻¹ * R) :=
  Point.similarity 0 r₁⁻¹ (inv_pos.mpr hr₁) (LinearIsometryEquiv.refl ℝ _) p

omit [IsManifold (𝓡∂ ((d+1)+1)) ∞ X] [IsManifold (𝓡 (((d+1)+1)-1)) ∞ N] [CompactSpace X] [T2Space X] in
@[simp] theorem normalizedPoint_map (p : Point b R) (x : X) :
    (normalizedPoint hr₁ p).f.map x = r₁⁻¹ • p.f.map x := by
  simp [normalizedPoint]

omit [IsManifold (𝓡∂ ((d+1)+1)) ∞ X] [IsManifold (𝓡 (((d+1)+1)-1)) ∞ N] [CompactSpace X] [T2Space X] in
@[simp] theorem normalizedPoint_normal (p : Point b R) (x : N) :
    (normalizedPoint hr₁ p).normal.map x = p.normal.map x := rfl

private theorem modelScale_eq (x : Hairpin.Ambient d) :
    modelScale d hr₁ x = 0 + r₁⁻¹ • (LinearIsometryEquiv.refl ℝ (Hairpin.Ambient d)) x := by
  rw [modelScale_apply]
  simp

include hr₁ in
theorem normalized_width_lt {R : ℝ} (h : 8*1 < r₁⁻¹ * R) : 8*r₁ < R := by
  have h2 : r₁ * (8*1) < r₁ * (r₁⁻¹ * R) := mul_lt_mul_of_pos_left h hr₁
  have h3 : r₁ * (r₁⁻¹ * R) = R := by rw [← mul_assoc, mul_inv_cancel₀ hr₁.ne', one_mul]
  rw [h3] at h2
  linarith

include hr₁ in
theorem normalized_reference_le {R : ℝ} (h : 1 ≤ r₁⁻¹ * R) : r₁ ≤ R := by
  have h2 : r₁ * 1 ≤ r₁ * (r₁⁻¹ * R) := mul_le_mul_of_nonneg_left h hr₁.le
  have h3 : r₁ * (r₁⁻¹ * R) = R := by rw [← mul_assoc, mul_inv_cancel₀ hr₁.ne', one_mul]
  rw [h3] at h2
  linarith

/-- **Reflection plus scaling, separate sector.** The global separate
sector of the normalized endpoint for the reflected normalized system, at
working width `8` and reference radius one, is nonempty exactly when the
global separate sector of the endpoint itself for the given system is, at
working width `8*r₁` and reference radius `r₁`. -/
theorem separate_normalized_iff_physical (q : Point b R) (ends : Bool → Set N)
    (ha : 0 ≤ 8*r₁) (haR : 8*r₁ < R) (hrR : r₁ ≤ R)
    (ha' : (0:ℝ) ≤ 8*1) (haR' : 8*1 < r₁⁻¹ * R) (hrR' : 1 ≤ r₁⁻¹ * R) :
    GlobalSeparateSectorNonempty (H := reflectedSystem (normalizedSystem H hr₁)) g
        (normalizedPoint hr₁ q) ha' haR' one_pos hrR' ends ↔
      GlobalSeparateSectorNonempty (H := H) g q ha haR hr₁ hrR ends :=
  globalSeparateSectorNonempty_similarity_iff (H := H) g 0 r₁⁻¹ (inv_pos.mpr hr₁)
    (LinearIsometryEquiv.refl ℝ _) (modelScale d hr₁) (modelScale_eq hr₁) (modelScale_ratio hr₁) q ends
    (by rw [mul_one, mul_comm, mul_assoc, mul_inv_cancel₀ hr₁.ne', mul_one])
    (inv_mul_cancel₀ hr₁.ne').symm ha haR hr₁ hrR ha' haR' one_pos hrR'

/-- **Reflection plus scaling, joint sector.** -/
theorem joint_normalized_iff_physical (q : Point b R) (ends : Bool → Set N)
    (ha : 0 ≤ 8*r₁) (haR : 8*r₁ < R) (hrR : r₁ ≤ R)
    (ha' : (0:ℝ) ≤ 8*1) (haR' : 8*1 < r₁⁻¹ * R) (hrR' : 1 ≤ r₁⁻¹ * R) :
    GlobalJointSectorNonempty (H := reflectedSystem (normalizedSystem H hr₁)) g
        (normalizedPoint hr₁ q) ha' haR' one_pos hrR' ends ↔
      GlobalJointSectorNonempty (H := H) g q ha haR hr₁ hrR ends :=
  globalJointSectorNonempty_similarity_iff (H := H) g 0 r₁⁻¹ (inv_pos.mpr hr₁)
    (LinearIsometryEquiv.refl ℝ _) (modelScale d hr₁) (modelScale_eq hr₁) (modelScale_ratio hr₁) q ends
    (by rw [mul_one, mul_comm, mul_assoc, mul_inv_cancel₀ hr₁.ne', mul_one])
    (inv_mul_cancel₀ hr₁.ne').symm ha haR hr₁ hrR ha' haR' one_pos hrR'

/-- **Placement, from normalized to physical units.** A placement of the
normalized endpoint in the fixed joined source of the normalized system,
at working width `a' = r₁⁻¹ * a` and reference radius `r' = r₁⁻¹ * r`, is a
placement of the endpoint itself in the physical host at width `a` and
radius `r`, with the same marked annuli and the same labels. -/
def physicalPlace {a r a' r' : ℝ} (hae : a' = r₁⁻¹ * a) (hre : r' = r₁⁻¹ * r) {ends : Bool → Set N}
    (p : Point b R)
    (G : SeedGeometry (normalizedPoint hr₁ p) a' r' ends (fixedSource (H := normalizedSystem H hr₁) F)
      (joinedRings (H := normalizedSystem H hr₁) F)) :
    SeedGeometry p a r ends (physicalHost M H F hr₁) (joinedRings (H := normalizedSystem H hr₁) F) :=
  seedGeometryOfSimilarOfEq 0 r₁⁻¹ (inv_pos.mpr hr₁) (LinearIsometryEquiv.refl ℝ _) (modelScale d hr₁)
    (modelScale_eq hr₁) p hae hre G

/-- The placement at the normalized width `8` and radius one, as a placement
at the physical width `8*r₁` and radius `r₁`. -/
def physicalPlaceUnit {ends : Bool → Set N} (p : Point b R)
    (G : SeedGeometry (normalizedPoint hr₁ p) (8*1) 1 ends (fixedSource (H := normalizedSystem H hr₁) F)
      (joinedRings (H := normalizedSystem H hr₁) F)) :
    SeedGeometry p (8*r₁) r₁ ends (physicalHost M H F hr₁) (joinedRings (H := normalizedSystem H hr₁) F) :=
  physicalPlace M H F hr₁ (by rw [mul_one, mul_comm, mul_assoc, mul_inv_cancel₀ hr₁.ne', mul_one])
    (inv_mul_cancel₀ hr₁.ne').symm p G

variable {p : Point b (r₁⁻¹ * R)}
variable {D₁ D₂ : Bool → SmoothDiskEmbedding ((d+1)+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Geometry.Ambient (d+1)) (Geometry.Ambient ((d+1)+1))}
  {S : StandardAttachment D₁ D₂ c}
variable {X' N' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace ((d+1)+1)) X']
  [TopologicalSpace N'] [ChartedSpace (Geometry.Ambient (((d+1)+1)-1)) N']
  [IsManifold (𝓡∂ ((d+1)+1)) ∞ X'] [IsManifold (𝓡 (((d+1)+1)-1)) ∞ N'] [CompactSpace X'] [T2Space X']
  {b' : SmoothBoundary ((d+1)+1) X' N'}
  {D₁' D₂' : Bool → SmoothDiskEmbedding ((d+1)+1)}
  {c' : Bool → OpenPartialHomeomorph (ℝ × Geometry.Ambient (d+1)) (Geometry.Ambient ((d+1)+1))}
  {S' : StandardAttachment D₁' D₂' c'}

/-- **The existing model theorem, specialized by reflection plus scaling.**
The microscopic hypothesis and the unit-ball dimension bound are those of
the given system in physical units with reference radius `r₁`. The
material data of the two endpoints are those of
`PhysicalModel.material_global_sector` in the normalized units, the second
endpoint being the normalization of a given physical endpoint `q`. The
conclusion is in physical units: the endpoint `q` has a state in its
global separate sector for the given system and the given global state at
reference radius `r₁` and working width `8*r₁`, and in its global joint
sector at normalized clearance above `16`. -/
theorem material_global_sector_normalized {micro : ℝ}
    (hg : MicroExtendible H g micro r₁) (hμ : 0 < micro)
    (hseed : micro ≤ (MainScales.constants (d+2)).microscopic * r₁)
    (hstep : micro ≤ r₁ * (1/(294912*((2*depth d : ℕ):ℝ)^2))) (D : ℕ)
    (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    (q : Point b' R) {L : MaterialSheets S p.f} {J : MaterialSheets S' (normalizedPoint hr₁ q).f}
    (A : MaterialEndpoint L) (B : MaterialEndpoint J)
    (ft : ∀ i, (D₁ i).IsTameBoundary (r₁⁻¹ * R)) (gt : ∀ i, (D₁' i).IsTameBoundary (r₁⁻¹ * R))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (gap : ∀ x ∈ (D₁ false).image, ∀ y ∈ (D₁ true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (D₁' false).image, ∀ y ∈ (D₁' true).image, δ ≤ dist x y)
    (sq : (1:ℝ) ≤ (MainScales.constants ((d+1)+1)).macroscopic * ((r₁⁻¹ * R)/8))
    (place : SeedGeometry p (8*1) 1 (fun i => range (A.label i))
      (fixedSource (H := normalizedSystem H hr₁) F) (joinedRings (H := normalizedSystem H hr₁) F)) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : (r₁⁻¹ * R)/8 ≤ r₁⁻¹ * R)
      (MainScales.constants ((d+1)+1)).macroscopic_pos.le)
    let hw := normalized_width_lt hr₁ (MainScales.constants_working_width_lt one_pos sr)
    let ref := normalized_reference_le hr₁ (MainScales.constants_reference_le_data one_pos sr)
    let ha : (0:ℝ) ≤ 8*r₁ := by positivity
    GlobalSeparateSectorNonempty (H := H) g q ha hw hr₁ ref (fun i => range (B.label i)) ∧
    (16*1 < δ → GlobalJointSectorNonempty (H := H) g q ha hw hr₁ ref (fun i => range (B.label i))) := by
  intro sr hw ref ha
  have hgn := normalized_microExtendible H g hr₁ hg
  obtain ⟨K, hK⟩ := exists_unit_dimension_bound_similar H (normalizer d hr₁) D dim
  have hμn : 0 < micro / r₁ := div_pos hμ hr₁
  have hseedn : micro / r₁ ≤ (MainScales.constants (d+2)).microscopic := (div_le_iff₀ hr₁).mpr hseed
  have hstepn : micro / r₁ ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) := by
    rw [div_le_iff₀ hr₁, mul_comm]
    exact hstep
  have unit := M.material_global_sector (normalizedSystem H hr₁) g F hgn hμn hseedn hstepn K hK A B ft gt
    hδ gap gap' sq place
  exact ⟨(separate_normalized_iff_physical H g hr₁ q _ ha hw ref _ _ _).mp unit.1,
    fun far => (joint_normalized_iff_physical H g hr₁ q _ ha hw ref _ _ _).mp (unit.2 far)⟩

end ExtendibilityPaper.SectionNine.HairpinPhysicalScale

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.normalizedPoint,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.normalizedPoint_map,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.normalized_width_lt,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.normalized_reference_le,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physicalPlace,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physicalPlaceUnit,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.separate_normalized_iff_physical,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.joint_normalized_iff_physical,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.material_global_sector_normalized] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
