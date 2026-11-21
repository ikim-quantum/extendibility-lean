import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransferCharted
import ExtendibilityPaper.SectionNine.BridgeUnmarkedPhysicalNonemptiness

/-! Theorem 9.11 in physical units for an unmarked smooth source whose
outer fillings are tame as regions at the original radius `Q` of the
bridge, in the manuscript's inward-collar sense. The sectors are on the
original half-collars of depth `Q/2`, and the data radius satisfies the
original bound at `Q/8`. The exterior of each filling enters only through
a two-sided tube at a radius `e` exceeding the working width `8r`. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar Hairpin HairpinJoin HairpinSeedGeometry.Shoulder
open Geometry.MicroRecipe ImmersedConstraints BridgeSpine HairpinPhysicalScale BridgeSpine.CapHandle
universe u

/-- A similarity of a filled disk preserves tameness as a region. -/
theorem SmoothDiskEmbedding.isTame_similarity {n : ℕ} [NeZero n] (F : SmoothDiskEmbedding n) {R : ℝ}
    (h : F.toImmersedRegion.IsTame R) (c : Geometry.Ambient n) (s : ℝ) (hs : 0<s)
    (L : Geometry.Ambient n ≃ₗᵢ[ℝ] Geometry.Ambient n) :
    (F.similarity c s hs L).toImmersedRegion.IsTame (s*R) := by
  have eq : (F.similarity c s hs L).toImmersedRegion=F.toImmersedRegion.similarity c s hs L :=
    regions_eq rfl (fun _ => rfl)
  rw [eq]
  exact h.similarity c s hs L

section Normalized
variable {d : ℕ}
local notation "V" => Hairpin.Ambient d
variable {Y B : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d+2)) Y]
  [TopologicalSpace B] [ChartedSpace (Geometry.Ambient ((d+2)-1)) B]
  [IsManifold (𝓡∂ (d+2)) ∞ Y] [IsManifold (𝓡 ((d+2)-1)) ∞ B] [CompactSpace Y] [T2Space Y]
  {b : SmoothBoundary (d+2) Y B} {Q : ℝ} (q : Point b Q)
  (u v : Hairpin.Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem outer_three : (0:ℝ)<3 := by norm_num
local notation "hL" => outer_three
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

include hu hv sep hr small in
/-- The two conclusions of Theorem 9.11 in data-radius-one units. The
fillings of the target are tame regions at `Q` with two-sided tubes at `e`. -/
theorem inward_charted_bridge_nonempty (k : ImmersedRegion (d+2) Y B) (ik : Injective k.map)
    (model : range k.map=roundSource u v r) (G : Bool → SmoothDiskEmbedding (d+2))
    (gt : ∀ i, (G i).toImmersedRegion.IsTame Q) {e : ℝ} (ge : ∀ i, (G i).IsTameBoundary e)
    (he : (8:ℝ)*1<e) (c : OuterFaceLabels k q u v r G)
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
  let e' := min e Q
  have he' : (8:ℝ)*1<e' := lt_min he hw
  have pos' : 0<e' := lt_trans (by norm_num) he'
  have ftame (i) : (F i).toImmersedRegion.IsTame Q := by
    obtain ⟨pos,norm,curv,inj⟩ := ft i
    exact (F i).isTame_of_normalTube norm pos curv inj
  have transfer := inward_charted_global_sector_transfer (by omega : 2≤d+2) j k p q ij ik u v hu hv sep
    hr small chart model F G ftame gt (fun i => (ft i).mono pos' (min_le_right e Q))
    (fun i => (ge i).mono pos' (min_le_left e Q)) (min_le_right e Q) a c hδ distF gap one_pos hm
    (by simpa using hsmall) sq he' g extendible
  exact ⟨transfer.1 base.separate,fun far => transfer.2 far base⟩

end Normalized

section Physical
variable {d : ℕ} {Y B : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d+2)) Y]
  [TopologicalSpace B] [ChartedSpace (Geometry.Ambient ((d+2)-1)) B]
  [IsManifold (𝓡∂ (d+2)) ∞ Y] [IsManifold (𝓡 ((d+2)-1)) ∞ B] [CompactSpace Y] [T2Space Y]
  {b : SmoothBoundary (d+2) Y B} {Q : ℝ} (q : Point b Q)
local notation "V" => Hairpin.Ambient d

private theorem normalized_radius {factor Q t : ℝ} (ht : 0 < t) (bound : t ≤ factor * (Q / 8)) :
    1 ≤ factor * ((t⁻¹ * Q) / 8) := by
  rw [show factor * ((t⁻¹ * Q) / 8) = (factor * (Q / 8)) / t by ring]
  exact (le_div_iff₀ ht).mpr (by simpa using bound)

/-- Theorem 9.11 for an independently charted bridge, at every admissible
data radius, with one-sided tame fillings at the radius of the bridge. -/
theorem inward_charted_bridge_physical_nonempty (u v : V) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) (k : ImmersedRegion (d+2) Y B) (ik : Injective k.map)
    (model : range k.map=roundSource u v r) (G : Bool → SmoothDiskEmbedding (d+2))
    (gt : ∀ i, (G i).toImmersedRegion.IsTame Q) {e : ℝ} (ge : ∀ i, (G i).IsTameBoundary e)
    (c : OuterFaceLabels k q u v r G)
    {δ : ℝ} (hδ : 0≤δ) (gap : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    {data micro : ℝ} (hd : 0<data) (hm : 0 < micro) (he : 8*data<e)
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
  have stage : (1:ℝ)≤(MainScales.constants (d+2)).macroscopic*((data⁻¹*Q)/8) := normalized_radius hd sq
  have hstep' : micro/data ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) :=
    (div_le_iff₀ hd).mpr (by simpa only [mul_comm data] using hstep)
  let L := LinearIsometryEquiv.refl ℝ V
  let F i := (G i).similarity 0 data⁻¹ (inv_pos.mpr hd) L
  have ft (i) := SmoothDiskEmbedding.isTame_similarity (G i) (gt i) 0 data⁻¹ (inv_pos.mpr hd) L
  have fe (i) := SmoothDiskEmbedding.IsTameBoundary.similarity (G i) 0 data⁻¹ (inv_pos.mpr hd) L (ge i)
  have he' : (8:ℝ)*1<data⁻¹*e := by
    rw [←div_eq_inv_mul]
    exact (lt_div_iff₀ hd).mpr (by simpa using he)
  let C := c.dilate data⁻¹ (inv_pos.mpr hd)
  have unit := inward_charted_bridge_nonempty (normalizedPoint hd q) u v hu hv sep hr small k ik model F ft fe he' C
    (mul_nonneg (inv_nonneg.mpr hd.le) hδ) (dilated_filling_gap data⁻¹ (inv_pos.mpr hd) gap)
    stage J g hμ (div_pos hm hd) ((div_le_iff₀ hd).mpr hsmall) hstep' D' (reflected_dimension_bound A dim')
  refine ⟨(separate_normalized_iff_physical H g hd q _ ha hw ref _ _ _).mp unit.1,fun far => ?_⟩
  apply (joint_normalized_iff_physical H g hd q _ ha hw ref _ _ _).mp
  apply unit.2
  rw [←div_eq_inv_mul]
  exact (lt_div_iff₀ hd).mpr (by simpa using far)

end Physical
end ExtendibilityPaper.SectionNine.GeometricCollar

namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace BridgeFrame GeometricCollar ImmersedConstraints
universe u
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Geometry.Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  {b : SmoothBoundary (d+2) M N} {Q : ℝ}

/-- Theorem 9.11 from the unmarked smooth source. The outer fillings are
tame at the original radius `Q` in the manuscript's sense, namely with
bounded curvature and an inward collar. Their two-sided tubes are assumed
only at a radius `e` above the working width `8r`. Both sectors are on the
original half-collars of depth `Q/2`, for every data radius admitted at
`Q/8`. -/
theorem inward_unmarked_bridge_physical_nonempty (p : Point b Q) (P : PuncturedPresentation (d+2) M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame Q)
    {e : ℝ} (exterior : ∀ i, (a i).outer.IsTameBoundary e) {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    {r micro : ℝ} (hr : 0<r) (hm : 0 < micro) (he : 8*r<e)
    (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r) (small : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' (a i).outerSource
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r<δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  intro sr hw ref ha marks
  let v := RoundBall.e0 (d+2)
  have unit : ‖v‖=1 := RoundBall.norm_e0 _
  have neg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨k,ik,image,L,eq⟩ := chart_from_unmarked_source (by omega) p P a apart near v (-v) unit.le neg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have h := inward_charted_bridge_physical_nonempty p v (-v) unit.le neg sep (by norm_num : (0:ℝ)<1/4)
    (by norm_num) k ik image _ tame exterior L hδ gap hr hm he sq H σ ext small step D dim
  simpa only [funext eq] using h

/-- Two smoothly embedded filled disks have two-sided tubes at a common
positive radius. This radius is not quantitative. -/
theorem exists_exterior_radius {n : ℕ} [NeZero n] (F : Bool → SmoothDiskEmbedding n) :
    ∃ e : ℝ, 0<e ∧ ∀ i, (F i).IsTameBoundary e := by
  have radii (i : Bool) : ∃ r : ℝ, 0<r ∧ (F i).IsTameBoundary r := by
    obtain ⟨r,hr,h⟩ := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => F i)
      ((F i).map.contMDiff.comp contMDiff_snd)
    exact ⟨r,hr,h 0⟩
  obtain ⟨s,hs,h₁⟩ := radii false
  obtain ⟨t,ht,h₂⟩ := radii true
  have h := lt_min hs ht
  refine ⟨min s t,h,?_⟩
  intro i
  cases i
  · exact h₁.mono h (min_le_left ..)
  · exact h₂.mono h (min_le_right ..)

/-- With the manuscript's hypotheses alone, both sectors on the original
half-collars are nonempty for all data radii below a threshold fixed by the
two outer fillings. The threshold is one eighth of their exterior radius
and is chosen before the spin system. -/
theorem inward_unmarked_bridge_nonempty_below_exterior (p : Point b Q) (P : PuncturedPresentation (d+2) M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame Q) {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y) :
    ∃ e : ℝ, 0<e ∧ (∀ i, (a i).outer.IsTameBoundary e) ∧
      ∀ {r micro : ℝ} (hr : 0<r) (_ : 0 < micro) (_ : 8*r<e)
        (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
        (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
        (_ : MicroExtendible H σ micro r) (_ : micro≤(MainScales.constants (d+2)).microscopic*r)
        (_ : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
        (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
        let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
          (MainScales.constants (d+2)).macroscopic_pos.le)
        let hw := MainScales.constants_working_width_lt hr sr
        let ref := MainScales.constants_reference_le_data hr sr
        let ha : 0≤8*r := by positivity
        let marks := fun i => b.inclusion ⁻¹' (a i).outerSource
        GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
          (16*r<δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  obtain ⟨e,he,ext⟩ := exists_exterior_radius fun i => (a i).outer
  exact ⟨e,he,ext,fun hr hm h8 sq H σ ex small step D dim =>
    inward_unmarked_bridge_physical_nonempty p P a apart near tame ext hδ gap hr hm h8 sq H σ ex small step D dim⟩

/-- The same theorem on the original decomposition into two annuli and a
tube, where the incidence determines the material neighborhoods of the ends. -/
theorem inward_standard_annuli_physical_nonempty (p : Point b Q) (P : PuncturedPresentation (d+2) M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    {T : Set M} (closed : IsClosed T)
    (cover : ∀ x, x∈(a false).source ∨ x∈(a true).source ∨ x∈T)
    (seam : ∀ i x, x∈(a i).source∩T → ∃ n, x=(a i).mark (n,0))
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame Q)
    {e : ℝ} (exterior : ∀ i, (a i).outer.IsTameBoundary e) {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    {r micro : ℝ} (hr : 0<r) (hm : 0 < micro) (he : 8*r<e)
    (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r) (small : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' (a i).outerSource
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r<δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  have near (i : Bool) : ∀ n, (a i).mark (n,1)∈interior (a i).source := by
    cases i
    · exact outer_face_in_source_interior _ _ closed apart cover (seam false)
    · apply outer_face_in_source_interior _ _ closed apart.symm _ (seam true)
      intro x
      rcases cover x with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  exact inward_unmarked_bridge_physical_nonempty p P a apart near tame exterior hδ gap hr hm he sq H σ ext
    small step D dim

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.inward_charted_bridge_nonempty,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.inward_charted_bridge_physical_nonempty,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_unmarked_bridge_physical_nonempty,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.exists_exterior_radius,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_unmarked_bridge_nonempty_below_exterior,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.inward_standard_annuli_physical_nonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
