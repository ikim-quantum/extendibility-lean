import ExtendibilityPaper.SectionNine.HairpinScaledModelEnds
import ExtendibilityPaper.SectionNine.HairpinFixedSmoothJointSector
import ExtendibilityPaper.SectionNine.HairpinReturnPhysicalFrame
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorRestrictScale
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorTransfer

/-! # Nonempty vacuum sectors for a bridge with a labeled round material chart

The seed, its immersion and its scale are constructed internally. The
target retains its own tame radius, spin system and material labels. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar Hairpin HairpinJoin HairpinSeedGeometry.Shoulder
open Geometry.MicroRecipe ImmersedConstraints BridgeSpine
universe u
variable {d : ℕ}
local notation "V" => Hairpin.Ambient d
variable {Y B : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d+2)) Y]
  [TopologicalSpace B] [ChartedSpace (Geometry.Ambient ((d+2)-1)) B]
  [IsManifold (𝓡∂ (d+2)) ∞ Y] [IsManifold (𝓡 ((d+2)-1)) ∞ B] [CompactSpace Y] [T2Space Y]
  {b : SmoothBoundary (d+2) Y B} {Q : ℝ} (q : Point b Q)
  (u v : Hairpin.Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem outer_pos : (0:ℝ)<3 := by norm_num
local notation "hL" => outer_pos
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

include hu hv sep hr small in
/-- The two conclusions of Theorem 9.11, in data-radius-one units, for an
independently charted target. Only the target's labeled chart is supplied. -/
theorem charted_bridge_nonempty (k : ImmersedRegion (d+2) Y B) (ik : Injective k.map)
    (model : range k.map=roundSource u v r) (G : Bool → SmoothDiskEmbedding (d+2))
    (gt : ∀ i, (G i).IsTameBoundary Q) (c : OuterFaceLabels k q u v r G)
    {δ : ℝ} (hδ : 0≤δ) (gap : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    (sq : (1:ℝ)≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} V) (g : GlobalState H.siteBasis) {micro : ℝ}
    (extendible : MicroExtendible H g micro 1) (hm : 0 < micro)
    (hsmall : micro≤(MainScales.constants (d+2)).microscopic)
    (hstep : micro≤1/(294912*((2*depth d : ℕ):ℝ)^2))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [q.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt one_pos sr
    let ref := MainScales.constants_reference_le_data one_pos sr
    let ha : (0:ℝ)≤8*1 := by positivity
    GlobalSeparateSectorNonempty g q ha hw one_pos ref (fun i => range (c.label i)) ∧
      (16*1<δ → GlobalJointSectorNonempty g q ha hw one_pos ref (fun i => range (c.label i))) := by
  intro sr hw ref ha
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace X := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  obtain ⟨S,R,P,faces,inward,seed⟩ := exists_fixed_smooth_joint_sector.{u} u v hu hv sep hr small
  obtain ⟨α,hα,tame⟩ := S.common_outer_radius
  obtain ⟨s,hs,big,hR,state⟩ := seed (max (max (Q/R) (Q/α)) δ)
  have lower := (le_max_left (max (Q/R) (Q/α)) δ).trans big
  have fit : Q ≤ s*R := (div_le_iff₀ P.positive).mp ((le_max_left _ _).trans lower)
  have fitF : Q ≤ s*α := (div_le_iff₀ hα).mp ((le_max_right _ _).trans lower)
  let L := LinearIsometryEquiv.refl ℝ V
  let p := (Point.similarity 0 s hs L P).restrictScale q.positive fit
  let F i := (S.outerDisk i).similarity 0 s hs L
  have ft (i) : (F i).IsTameBoundary Q :=
    (SmoothDiskEmbedding.IsTameBoundary.similarity (S.outerDisk i) 0 s hs L (tame i)).mono q.positive fitF
  have distF : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y := by
    intro x hx y hy
    rw [SmoothDiskEmbedding.similarity_image] at hx hy
    obtain ⟨a,ha',rfl⟩ := hx
    obtain ⟨b',hb',rfl⟩ := hy
    simp only [zero_add]
    change δ≤dist (s • a) (s • b')
    rw [dist_smul₀,Real.norm_of_nonneg hs.le]
    have h := mul_lt_mul_of_pos_left (S.normalized_outer_gap a ha' b' hb') hs
    linarith [(le_max_right (max (Q/R) (Q/α)) δ).trans big]
  obtain ⟨a,labels⟩ := scaled_model_face_labels S u v hu hv sep hr small s hs q.positive fit P faces inward
  obtain ⟨ij,chart⟩ := roundChart_spec hu hv sep small hr
  let ends0 := fun (i : Bool) => {n | ((j).boundary.inclusion n).val∈sphere (if i then v else u) r}
  have joint : GlobalJointSectorNonempty (H:=H) g (Point.similarity 0 s hs L P)
      (by norm_num : (0:ℝ)≤8) hR one_pos (by linarith) ends0 := by
    apply return_from_double_reflection H g (fun A f => GlobalJointSectorNonempty (H:=A) f
      (Point.similarity 0 s hs L P) (by norm_num : (0:ℝ)≤8) hR one_pos (by linarith) ends0)
    exact state (reflectedSystem H) g (microExtendible_reframe H _ g extendible) hm hsmall hstep D
      (reflected_dimension_bound H dim)
  have base : GlobalJointSectorNonempty (H:=H) g p ha hw one_pos ref (fun i => range (a.label i)) := by
    have shrink := joint.restrictScale (Point.similarity 0 s hs L P) q.positive fit g ends0
      (by norm_num : (0:ℝ)≤8) (by simpa using hw) one_pos ref
    have la : (fun i => range (a.label i))=ends0 := funext labels
    simpa only [la,mul_one] using shrink
  have transfer := charted_global_sector_transfer (by omega : 2≤d+2) j k p q ij ik u v hu hv sep
    hr small chart model F G ft gt a c hδ distF gap one_pos hm (by simpa using hsmall) sq g extendible
  exact ⟨transfer.1 base.separate,fun far => transfer.2 far base⟩

end ExtendibilityPaper.SectionNine.GeometricCollar
#print axioms ExtendibilityPaper.SectionNine.GeometricCollar.charted_bridge_nonempty
