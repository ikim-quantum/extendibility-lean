import ExtendibilityPaper.SectionNine.HairpinPhysicalScaleSource
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedModel

/-! The model seed and the transfer to a material endpoint in physical
units, at an arbitrary reference radius `r₁ > 0` and for the spin system
itself. The hairpin model is stated at reference radius one and in the
reflected system. Here the given system is normalized by `x ↦ -(r₁⁻¹ • x)`;
the reflected normalized system then has the positions `r₁⁻¹ • x` of the
same sites. The fixed joined source of the normalized system, with its
physical map multiplied by `r₁`, is a host source of the given system.
Scale covariance of the microscopic hypothesis, of the local dimension
bound and of the host statement give the host vacuum at radius `r₁` for
the given system and the same global state. The material endpoints, their
collars of width `8*r₁` and their labels are in physical units throughout
and are not transformed. -/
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

/-- The normalization `x ↦ -(r₁⁻¹ • x)` from physical units with reference
radius `r₁` to the units of the hairpin model before its reflection. -/
def normalizer (d : ℕ) (hr₁ : 0 < r₁) : Similarity (Hairpin.Ambient d) :=
  Similarity.reflectedDilation r₁⁻¹ (inv_pos.mpr hr₁)

@[simp] theorem normalizer_ratio : (normalizer d hr₁).ratio = r₁⁻¹ := rfl

/-- The same spins in the normalized units of the hairpin model. -/
def normalizedSystem : AmbientSpinSystem.{0,u} (Hairpin.Ambient d) := similarSystem H (normalizer d hr₁)

/-- From physical positions to the positions of the reflected normalized
system: the normalization followed by the point reflection. -/
def modelScale (d : ℕ) (hr₁ : 0 < r₁) : MetricSimilarity (Hairpin.Ambient d) :=
  (normalizer d hr₁).toMetric.trans (MetricSimilarity.ofLinearIsometry (LinearIsometryEquiv.neg ℝ))

theorem modelScale_ratio : (modelScale d hr₁).ratio = r₁⁻¹ := by
  simp [modelScale]

theorem modelScale_ratio_mul : (1 : ℝ) = (modelScale d hr₁).ratio * r₁ := by
  rw [modelScale_ratio, inv_mul_cancel₀ hr₁.ne']

/-- The composite is the dilation by `r₁⁻¹`. -/
theorem modelScale_apply (x : Hairpin.Ambient d) : modelScale d hr₁ x = r₁⁻¹ • x := by
  change (LinearIsometryEquiv.neg ℝ) (normalizer d hr₁ x) = _
  simp [normalizer]

/-- Its inverse is the dilation by `r₁`. -/
theorem modelScale_symm_apply (y : Hairpin.Ambient d) : (modelScale d hr₁).symm y = r₁ • y := by
  apply (modelScale d hr₁).injective
  rw [MetricSimilarity.apply_symm_apply, modelScale_apply, smul_smul, inv_mul_cancel₀ hr₁.ne', one_smul]

/-- The reflected normalized system is the given system with all positions
multiplied by `r₁⁻¹`, definitionally. -/
theorem reflected_normalizedSystem :
    reflectedSystem (normalizedSystem H hr₁) = moveSystem H (modelScale d hr₁) := rfl

/-- The hairpin host of the given system in physical units: the fixed
joined source of the normalized system, on the same source space, with its
physical map multiplied by `r₁`. -/
def physicalHost : Source H (fixedWindow (H := normalizedSystem H hr₁) F) :=
  pullSource (T := modelScale d hr₁) (fixedSource (H := normalizedSystem H hr₁) F)

theorem physicalHost_similar :
    SimilarSource (modelScale d hr₁) (physicalHost M H F hr₁) (fixedSource (H := normalizedSystem H hr₁) F) :=
  similarSource_pullSource _

theorem physicalHost_map (x : fixedWindow (H := normalizedSystem H hr₁) F) :
    (physicalHost M H F hr₁).map x = r₁ • (fixedSource (H := normalizedSystem H hr₁) F).map x :=
  modelScale_symm_apply hr₁ _

/-- The marked annuli are physically embedded by the physical host. -/
theorem physicalRings_embedded :
    InjOn (physicalHost M H F hr₁).map (joinedRings (H := normalizedSystem H hr₁) F) :=
  (physicalHost_similar M H F hr₁).injOn_iff.mp (joinedRings_embedded (H := normalizedSystem H hr₁) F)

/-- The normalized system satisfies the microscopic hypothesis of the
hairpin model at reference radius one. -/
theorem normalized_microExtendible {micro : ℝ} (hg : MicroExtendible H g micro r₁) :
    MicroExtendible (normalizedSystem H hr₁) g (micro / r₁) 1 :=
  microExtendible_normalize H (normalizer d hr₁) g hr₁ rfl hg

/-- **The joined vacuum in physical units.** For the given system, the
given global state and reference radius `r₁`: on any chosen parts of the two
marked annuli the physical readout of a state in the information convex
set of the physical host is the marginal of the global state. The
microscopic hypothesis and the dimension bound are those of the given
system in its own units. -/
theorem physical_joined_vacuum {micro : ℝ} (hg : MicroExtendible H g micro r₁) (hμ : 0 < micro)
    (hseed : micro ≤ (MainScales.constants (d+2)).microscopic * r₁)
    (hstep : micro ≤ r₁ * (1/(294912*((2*depth d : ℕ):ℝ)^2))) (D : ℕ)
    (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    {A W V : Set (fixedWindow (H := normalizedSystem H hr₁) F)} (hV : W ⊆ V)
    (ha : A ⊆ joinedRings (H := normalizedSystem H hr₁) F) (hA : A ⊆ W) {R₀ : ℝ} (hR₀ : r₁ ≤ R₀)
    (hI : InjOn (physicalHost M H F hr₁).map A)
    (hb : Bornology.IsBounded ((physicalHost M H F hr₁).map '' A)) :
    ∃ τ, τ ∈ informationConvexOn (physicalHost M H F hr₁)
        (BallDataOn.ofGlobalState (H := H) (U := univ) (R := R₀) g) W V hV r₁ hR₀ ∧
      (FiniteEmbeddedWitness.toPhysical (physicalHost M H F hr₁) hI hb).mapState
          (((physicalHost M H F hr₁).restriction hA).mapState τ) =
        g.state (H.regionSites ((physicalHost M H F hr₁).map '' A) hb) := by
  have hgn := normalized_microExtendible H g hr₁ hg
  obtain ⟨K, hK⟩ := exists_unit_dimension_bound_similar H (normalizer d hr₁) D dim
  have hμn : 0 < micro / r₁ := div_pos hμ hr₁
  have hseedn : micro / r₁ ≤ (MainScales.constants (d+2)).microscopic := (div_le_iff₀ hr₁).mpr hseed
  have hstepn : micro / r₁ ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) := by
    rw [div_le_iff₀ hr₁, mul_comm]
    exact hstep
  have model := M.joined_vacuum (normalizedSystem H hr₁) g F hgn hμn hseedn hstepn K hK hV ha hA
  exact ((physicalHost_similar M H F hr₁).vacuum_iff_of_eq g (modelScale_ratio_mul hr₁) hR₀
    (MainScales.constants_reference_le_data one_pos M.macroScale) hA hV hI
    ((joinedRings_embedded (H := normalizedSystem H hr₁) F).mono ha) hb
    ((isCompact_range (fixedSource (H := normalizedSystem H hr₁) F).continuous_map).isBounded.subset
      (image_subset_range (fixedSource (H := normalizedSystem H hr₁) F).map A))).mp model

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

omit [IsManifold (𝓡∂ ((d+1)+1)) ∞ X] [IsManifold (𝓡 (((d+1)+1)-1)) ∞ N] [CompactSpace X] [T2Space X] in
/-- **The host statement in physical units**, for every placement of a
bridge in the physical host at reference radius `r₁`, at any data radius. -/
theorem physical_hostVacuum {micro : ℝ} (hg : MicroExtendible H g micro r₁) (hμ : 0 < micro)
    (hseed : micro ≤ (MainScales.constants (d+2)).microscopic * r₁)
    (hstep : micro ≤ r₁ * (1/(294912*((2*depth d : ℕ):ℝ)^2))) (D : ℕ)
    (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    {a : ℝ} {ends : Bool → Set N}
    (place : SeedGeometry p a r₁ ends (physicalHost M H F hr₁) (joinedRings (H := normalizedSystem H hr₁) F))
    {R₀ : ℝ} (hR₀ : r₁ ≤ R₀) :
    place.HostVacuum (H := H) g hr₁ (physicalRings_embedded M H F hr₁) R₀ hR₀ :=
  physical_joined_vacuum M H g F hr₁ hg hμ hseed hstep D dim _ place.marked _ hR₀ _ _

/-- The model seed in the global joint sector of a bridge placed in the
physical host, for the given system at reference radius `r₁`. -/
theorem physical_global_joint_seed {micro : ℝ} (hg : MicroExtendible H g micro r₁)
    (hμ : 0 < micro) (hseed : micro ≤ (MainScales.constants (d+2)).microscopic * r₁)
    (hstep : micro ≤ r₁ * (1/(294912*((2*depth d : ℕ):ℝ)^2))) (D : ℕ)
    (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    {a : ℝ} {ends : Bool → Set N}
    (place : SeedGeometry p a r₁ ends (physicalHost M H F hr₁) (joinedRings (H := normalizedSystem H hr₁) F))
    (ha : 0 ≤ a) (haR : a < R) (hrR : r₁ ≤ R) :
    GlobalJointSectorNonempty (H := H) g p ha haR hr₁ hrR ends :=
  place.joint_nonempty g ha haR hr₁ hrR (physicalRings_embedded M H F hr₁) le_rfl
    (physical_hostVacuum M H g F hr₁ hg hμ hseed hstep D dim place le_rfl)

/-- **Physical units, disk endpoints.** The material endpoint at `p` is
placed in the physical host with its labeled half-collars in the marked
annuli, at reference radius `r₁` and working width `8*r₁`. Then the material
endpoint at `q` has a state in its global separate sector, and in its
global joint sector at clearance above `16*r₁`, for the given global state
and the given system. All hypotheses are in the units of the given system. -/
theorem physical_disk_material_global_sector {micro : ℝ}
    (hg : MicroExtendible H g micro r₁) (hμ : 0 < micro)
    (hseed : micro ≤ (MainScales.constants (d+2)).microscopic * r₁)
    (hstep : micro ≤ r₁ * (1/(294912*((2*depth d : ℕ):ℝ)^2))) (D : ℕ)
    (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : DiskMaterialEndpoint L) (B : DiskMaterialEndpoint J)
    (ft : ∀ i, (D₁ i).IsTameBoundary R) (gt : ∀ i, (D₁' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (gap : ∀ x ∈ (D₁ false).image, ∀ y ∈ (D₁ true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (D₁' false).image, ∀ y ∈ (D₁' true).image, δ ≤ dist x y)
    (sq : r₁ ≤ (MainScales.constants ((d+1)+1)).macroscopic * (R/8))
    (place : SeedGeometry p (8*r₁) r₁ (fun i => range (A.label i)) (physicalHost M H F hr₁)
      (joinedRings (H := normalizedSystem H hr₁) F)) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8 ≤ R)
      (MainScales.constants ((d+1)+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr₁ sr
    let ref := MainScales.constants_reference_le_data hr₁ sr
    let ha : (0:ℝ) ≤ 8*r₁ := by positivity
    GlobalSeparateSectorNonempty (H := H) g q ha hw hr₁ ref (fun i => range (B.label i)) ∧
    (16*r₁ < δ → GlobalJointSectorNonempty (H := H) g q ha hw hr₁ ref (fun i => range (B.label i))) :=
  seeded_disk_material_global_sector A B ft gt hδ gap gap' hr₁ hμ hseed sq (H := H) g hg
    place (physicalRings_embedded M H F hr₁) le_rfl
    (physical_hostVacuum M H g F hr₁ hg hμ hseed hstep D dim place le_rfl)

/-- **Physical units, endpoints with radial rounding data.** The statement
of `PhysicalModel.material_global_sector` for the given system itself, at
an arbitrary reference radius `r₁ > 0`. -/
theorem physical_material_global_sector {micro : ℝ}
    (hg : MicroExtendible H g micro r₁) (hμ : 0 < micro)
    (hseed : micro ≤ (MainScales.constants (d+2)).microscopic * r₁)
    (hstep : micro ≤ r₁ * (1/(294912*((2*depth d : ℕ):ℝ)^2))) (D : ℕ)
    (dim : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    {L : MaterialSheets S p.f} {J : MaterialSheets S' q.f}
    (A : MaterialEndpoint L) (B : MaterialEndpoint J)
    (ft : ∀ i, (D₁ i).IsTameBoundary R) (gt : ∀ i, (D₁' i).IsTameBoundary R)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (gap : ∀ x ∈ (D₁ false).image, ∀ y ∈ (D₁ true).image, δ ≤ dist x y)
    (gap' : ∀ x ∈ (D₁' false).image, ∀ y ∈ (D₁' true).image, δ ≤ dist x y)
    (sq : r₁ ≤ (MainScales.constants ((d+1)+1)).macroscopic * (R/8))
    (place : SeedGeometry p (8*r₁) r₁ (fun i => range (A.label i)) (physicalHost M H F hr₁)
      (joinedRings (H := normalizedSystem H hr₁) F)) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8 ≤ R)
      (MainScales.constants ((d+1)+1)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr₁ sr
    let ref := MainScales.constants_reference_le_data hr₁ sr
    let ha : (0:ℝ) ≤ 8*r₁ := by positivity
    GlobalSeparateSectorNonempty (H := H) g q ha hw hr₁ ref (fun i => range (B.label i)) ∧
    (16*r₁ < δ → GlobalJointSectorNonempty (H := H) g q ha hw hr₁ ref (fun i => range (B.label i))) :=
  physical_disk_material_global_sector M H g F hr₁ hg hμ hseed hstep D dim A.toDisk B.toDisk ft gt hδ
    gap gap' sq place

end ExtendibilityPaper.SectionNine.HairpinPhysicalScale

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.normalizer,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.normalizedSystem,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.modelScale,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.modelScale_ratio,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.modelScale_apply,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.modelScale_symm_apply,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.reflected_normalizedSystem,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physicalHost,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physicalHost_similar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physicalHost_map,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physicalRings_embedded,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.normalized_microExtendible,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physical_joined_vacuum,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physical_hostVacuum,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physical_global_joint_seed,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physical_disk_material_global_sector,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.physical_material_global_sector] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
