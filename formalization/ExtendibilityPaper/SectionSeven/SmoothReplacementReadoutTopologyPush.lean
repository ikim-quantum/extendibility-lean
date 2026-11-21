import ExtendibilityPaper.SectionSeven.SmoothReplacementReadoutTopologyModel
import ExtendibilityPaper.Geometry.SmoothDiskRecipeAttachmentFace
import ExtendibilityPaper.Geometry.SmoothDiskPatchCappedHomeomorph
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistance
import ExtendibilityPaper.Geometry.ThickeningFrontier

/-!
# Pushing the outer neighbourhood of a tame disk off one boundary patch

Let `F` be a smooth disk with tame boundary of radius `R`, let `n` be a pole
of the source sphere, and let the closed patch about `n` have reach `R`. For
a thickness `0 < a < R` put
`carvedRegion = closure (thickening a F.image \ thickening a patch)`.

The map `readoutPush` is the flat cap push of
`SmoothReplacementReadoutTopologyModel` read in the capped normal coordinates
of the patch at radius `a + 3(R-a)/4`, and the identity elsewhere. It is
continuous and injective on the closed neighbourhood `cthickening a F.image`,
and maps it onto `carvedRegion`. A point of the closed neighbourhood is in the
open neighbourhood exactly when its image is in
`thickening a F.image \ cthickening a patch`, which is the interior of
`carvedRegion`.

The geometric inputs are the capped homeomorphism of the patch neighbourhood,
the exact distance to the disk along outward normal rays, and the inward
tangent balls of radius below `R`. No estimate with a restricted ratio `a/R`
is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.SectionSeven.ReadoutPush
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall ReadoutCapModel

section Parameters
variable {R a : ℝ}

/-- The auxiliary radius of the rim disk. -/
def aux (R a : ℝ) : ℝ := (R-a)/4

/-- The radius of the coordinate neighbourhood of the patch. -/
def rad (R a : ℝ) : ℝ := a+3*aux R a

theorem aux_pos (haR : a < R) : 0 < aux R a := by
  unfold aux
  linarith

theorem rad_lt (haR : a < R) : rad R a < R := by
  unfold rad aux
  linarith

theorem rad_nonneg (ha : 0 < a) (haR : a < R) : 0 ≤ rad R a := by
  unfold rad aux
  linarith

theorem inner_le_rad (ha : 0 < a) (haR : a < R) : (a+2*aux R a)^2 ≤ (rad R a)^2 := by
  have hb := aux_pos haR
  unfold rad
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

variable {H : Type*} [NormedAddCommGroup H]

theorem radSq_le_of_known (ha : 0 < a) (haR : a < R) {q : H × ℝ}
    (hq : q ∈ known (H := H) a (aux R a)) : radSq q ≤ (rad R a)^2 :=
  (radSq_le_of_mem_known (aux_pos haR) hq).trans (inner_le_rad ha haR)

theorem height_abs_lt (ha : 0 < a) (haR : a < R) {q : H × ℝ}
    (h : radSq q ≤ (rad R a)^2) : |q.2| < R := by
  have h₁ : q.2^2 ≤ (rad R a)^2 := by
    unfold radSq at h
    nlinarith [sq_nonneg (max (‖q.1‖-1) 0)]
  exact (abs_le_of_sq_le_sq h₁ (rad_nonneg ha haR)).trans_lt (rad_lt haR)

end Parameters

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- The closed boundary patch about the pole `n`. -/
abbrev patch : Set (Ambient d) :=
  F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1

theorem patch_nonempty : (patch F n hn).Nonempty :=
  ⟨F.stereographicBoundaryParam n hn 0, 0, by simp, rfl⟩

theorem patch_eq_image :
    patch F n hn = F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n, x.val⟫_ℝ} :=
  F.image_stereographicBoundaryParam_closedBall n hn

omit [NeZero d] in
private theorem mem_cthickening_iff_infDist_le {s : Set (Ambient d)} (hs : s.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ) {x : Ambient d} : x ∈ cthickening δ s ↔ infDist x s ≤ δ :=
  ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hs) hδ

/-- The physical point of capped coordinates, with the outward normal. -/
def physRaw (p : normalHyperplane n × ℝ × ℝ) : Ambient d :=
  F.stereographicBoundaryParam n hn p.1 +
    p.2.1 • F.stereographicNormal (F.outwardNormal normal hR hTube) n hn p.1 +
    p.2.2 • F.patchConormal (F.outwardNormal normal hR hTube) n hn p.1

/-- The physical point of flat coordinates. -/
def flatMap (q : normalHyperplane n × ℝ) : Ambient d :=
  physRaw F normal n hn hR hTube (ofFlat q)

/-- On the slab the flat map is the outward normal ray over the patch. -/
theorem flatMap_of_norm_le {q : normalHyperplane n × ℝ} (hq : ‖q.1‖ ≤ 1) :
    flatMap F normal n hn hR hTube q =
      F.normalRay (F.outwardNormal normal hR hTube) (inverseStereoSphere n hn q.1) q.2 := by
  have h₁ : max ‖q.1‖ 1 = 1 := max_eq_right hq
  have h₂ : max (‖q.1‖-1) 0 = 0 := max_eq_right (by linarith)
  change F.stereographicBoundaryParam n hn ((max ‖q.1‖ 1)⁻¹ • q.1) +
    q.2 • F.stereographicNormal (F.outwardNormal normal hR hTube) n hn ((max ‖q.1‖ 1)⁻¹ • q.1) +
    (max (‖q.1‖-1) 0) • F.patchConormal (F.outwardNormal normal hR hTube) n hn
      ((max ‖q.1‖ 1)⁻¹ • q.1) = _
  rw [h₁, h₂, inv_one, one_smul, zero_smul, add_zero]
  rfl

/-- The outer parallel map is the outward normal ray. -/
theorem outerBoundaryMap_eq_normalRay (s : ℝ) (ξ : Boundary d) :
    F.outerBoundaryMap normal hR hTube s ξ =
      F.normalRay (F.outwardNormal normal hR hTube) ξ s := by
  rw [F.outerBoundaryMap_apply]
  rfl

/-- The inward tangent ball of every radius below the tube radius lies in
the disk. -/
theorem closedBall_inward_subset_image (ξ : Boundary d) {t : ℝ} (ht : 0 < t) (htR : t < R) :
    closedBall (F.normalRay (F.outwardNormal normal hR hTube) ξ (-t)) t ⊆ F.image := by
  set c := F.normalRay (F.outwardNormal normal hR hTube) ξ (-t) with hcdef
  have hci : c ∈ interior F.image :=
    F.outwardNormal_negative_mem_interior normal hR hTube ξ ⟨by linarith, by linarith⟩
  have habs : |(-t)| < R := by
    rw [abs_neg, abs_of_pos ht]
    exact htR
  have hd : dist c (F.boundaryMap ξ) = t := by
    have h := F.toImmersedRegion.normalTube_dist (F.outwardNormal normal hR hTube) ξ (-t)
    rw [abs_neg, abs_of_pos ht] at h
    exact h
  have hfar : ∀ y ∈ frontier F.image, t ≤ dist c y := by
    intro y hy
    rw [← F.boundaryMap_range_eq_frontier] at hy
    obtain ⟨u, rfl⟩ := hy
    have hnear := F.toImmersedRegion.normalTube_isNearest (F.outwardNormal normal hR hTube)
      (F.outwardNormal_normalTube_injOn normal hR hTube) ξ (-t) habs u
    change dist c (F.boundaryMap ξ) ≤ dist c (F.boundaryMap u) at hnear
    linarith
  have hball : ball c t ⊆ interior F.image := by
    apply IsPreconnected.subset_left_of_subset_union isOpen_interior
      F.isClosed_image.isOpen_compl _ _ ⟨c, mem_ball_self ht, hci⟩
      (convex_ball c t).isPreconnected
    · exact disjoint_left.mpr fun y hy hny => hny (interior_subset hy)
    · intro y hy
      by_cases hyK : y ∈ F.image
      · left
        by_contra hni
        have hfr : y ∈ frontier F.image := by
          rw [F.isClosed_image.frontier_eq]
          exact ⟨hyK, hni⟩
        have := hfar y hfr
        rw [mem_ball, dist_comm] at hy
        linarith
      · exact Or.inr hyK
  calc
    closedBall c t = closure (ball c t) := (closure_ball c ht.ne').symm
    _ ⊆ closure (interior F.image) := closure_mono hball
    _ ⊆ F.image := closure_minimal interior_subset F.isClosed_image

variable (hc : F.toImmersedRegion.CurvatureBound normal R)
include hc

/-- Continuity of the flat map on every closed coordinate neighbourhood. -/
theorem continuousOn_flatMap (ρ : ℝ) :
    ContinuousOn (flatMap F normal n hn hR hTube)
      {q : normalHyperplane n × ℝ | radSq q ≤ ρ^2} := by
  have hphys : ContinuousOn (physRaw F normal n hn hR hTube)
      (CappedDisk.model (normalHyperplane n) ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous_patchCappedMap (F.outwardNormal normal hR hTube) n hn
      (F.outwardNormal_curvatureBound normal hR hTube hc) hR ρ
  exact hphys.comp continuous_ofFlat.continuousOn (fun q hq => ofFlat_mem hq)

/-- At a rim point the distance to the centre of an inward tangent ball is
Euclidean in the height and the rim coordinate. -/
theorem dist_flatMap_inward {q : normalHyperplane n × ℝ} (hq : 1 ≤ ‖q.1‖) (t : ℝ) :
    dist (flatMap F normal n hn hR hTube q)
      (F.normalRay (F.outwardNormal normal hR hTube)
        (inverseStereoSphere n hn (ofFlat q).1) (-t)) =
      Real.sqrt ((q.2+t)^2+(max (‖q.1‖-1) 0)^2) := by
  have hv : ‖(ofFlat q).1‖ = 1 := by
    change ‖(max ‖q.1‖ 1)⁻¹ • q.1‖ = 1
    rw [max_eq_left hq, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (by linarith)
  rw [dist_eq_norm, ← F.norm_patch_normalCone (F.outwardNormal normal hR hTube) n hn
    (F.outwardNormal_curvatureBound normal hR hTube hc) hR hv (q.2+t) (max (‖q.1‖-1) 0)]
  congr 1
  change (F.stereographicBoundaryParam n hn (ofFlat q).1 +
    q.2 • F.stereographicNormal (F.outwardNormal normal hR hTube) n hn (ofFlat q).1 +
    (max (‖q.1‖-1) 0) • F.patchConormal (F.outwardNormal normal hR hTube) n hn (ofFlat q).1) -
    (F.stereographicBoundaryParam n hn (ofFlat q).1 +
      (-t) • F.stereographicNormal (F.outwardNormal normal hR hTube) n hn (ofFlat q).1) = _
  rw [add_smul, neg_smul]
  abel

/-- A rim point inside the closed disk of radius `a+t` about the centre at
depth `t` is within `a` of the disk. -/
theorem flatMap_mem_cthickening_of_rim {q : normalHyperplane n × ℝ} (hq : 1 ≤ ‖q.1‖)
    {t a : ℝ} (ht : 0 < t) (htR : t < R) (ha : 0 ≤ a)
    (h : (q.2+t)^2+(max (‖q.1‖-1) 0)^2 ≤ (a+t)^2) :
    flatMap F normal n hn hR hTube q ∈ cthickening a F.image := by
  have hd := dist_flatMap_inward F normal n hn hR hTube hc hq t
  apply cthickening_subset_of_subset a
    (closedBall_inward_subset_image F normal hR hTube
      (inverseStereoSphere n hn (ofFlat q).1) ht htR)
  rw [cthickening_closedBall ha ht.le, mem_closedBall, hd]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by linarith))

/-- Strictly inside that disk the point is strictly within `a` of the disk. -/
theorem flatMap_mem_thickening_of_rim {q : normalHyperplane n × ℝ} (hq : 1 ≤ ‖q.1‖)
    {t a : ℝ} (ht : 0 < t) (htR : t < R) (ha : 0 < a)
    (h : (q.2+t)^2+(max (‖q.1‖-1) 0)^2 < (a+t)^2) :
    flatMap F normal n hn hR hTube q ∈ thickening a F.image := by
  have hd := dist_flatMap_inward F normal n hn hR hTube hc hq t
  apply thickening_subset_of_subset a
    (closedBall_inward_subset_image F normal hR hTube
      (inverseStereoSphere n hn (ofFlat q).1) ht htR)
  rw [thickening_closedBall ha ht.le, mem_ball, hd, Real.sqrt_lt' (by linarith)]
  exact h

variable (hreach : HasReach (patch F n hn) R)

/-- The capped homeomorphism of the patch neighbourhood, for the outward normal. -/
def chart {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    CappedDisk.Source (normalHyperplane n) ρ ≃ₜ cthickening ρ (patch F n hn) :=
  F.patchCappedHomeomorph (F.outwardNormal normal hR hTube) n hn
    (F.outwardNormal_curvatureBound normal hR hTube hc) hR
    (F.outwardNormal_normalTube_injOn normal hR hTube) hreach hρ hρR

open Classical in
/-- Flat coordinates of a point of the patch neighbourhood of radius `ρ`. -/
def flatCoord {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) (x : Ambient d) : normalHyperplane n × ℝ :=
  if h : x ∈ cthickening ρ (patch F n hn) then
    toFlat ((chart F normal n hn hR hTube hc hreach hρ hρR).symm ⟨x, h⟩).val
  else 0

section Chart
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
include hreach hρ hρR

theorem flatMap_mem {q : normalHyperplane n × ℝ} (h : radSq q ≤ ρ^2) :
    flatMap F normal n hn hR hTube q ∈ cthickening ρ (patch F n hn) :=
  (chart F normal n hn hR hTube hc hreach hρ hρR ⟨ofFlat q, ofFlat_mem h⟩).property

theorem flatCoord_flatMap {q : normalHyperplane n × ℝ} (h : radSq q ≤ ρ^2) :
    flatCoord F normal n hn hR hTube hc hreach hρ hρR (flatMap F normal n hn hR hTube q) = q := by
  have hm := flatMap_mem F normal n hn hR hTube hc hreach hρ hρR h
  have he : (⟨flatMap F normal n hn hR hTube q, hm⟩ : cthickening ρ (patch F n hn)) =
      chart F normal n hn hR hTube hc hreach hρ hρR ⟨ofFlat q, ofFlat_mem h⟩ :=
    Subtype.ext rfl
  simp only [flatCoord, hm, ↓reduceDIte]
  rw [he, Homeomorph.symm_apply_apply]
  exact toFlat_ofFlat q

theorem flatMap_flatCoord {x : Ambient d} (hx : x ∈ cthickening ρ (patch F n hn)) :
    radSq (flatCoord F normal n hn hR hTube hc hreach hρ hρR x) ≤ ρ^2 ∧
      flatMap F normal n hn hR hTube (flatCoord F normal n hn hR hTube hc hreach hρ hρR x) = x := by
  simp only [flatCoord, hx, ↓reduceDIte]
  set p := (chart F normal n hn hR hTube hc hreach hρ hρR).symm ⟨x, hx⟩ with hp
  refine ⟨?_, ?_⟩
  · rw [radSq_toFlat p.property]
    exact p.property.2.2.2
  · change physRaw F normal n hn hR hTube (ofFlat (toFlat p.val)) = x
    rw [ofFlat_toFlat p.property]
    exact congrArg Subtype.val
      ((chart F normal n hn hR hTube hc hreach hρ hρR).apply_symm_apply ⟨x, hx⟩)

theorem continuousOn_flatCoord :
    ContinuousOn (flatCoord F normal n hn hR hTube hc hreach hρ hρR)
      (cthickening ρ (patch F n hn)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous (fun x : cthickening ρ (patch F n hn) =>
      toFlat ((chart F normal n hn hR hTube hc hreach hρ hρR).symm x).val) :=
    continuous_toFlat.comp (continuous_subtype_val.comp
      (chart F normal n hn hR hTube hc hreach hρ hρR).symm.continuous)
  convert h using 1
  funext x
  change flatCoord F normal n hn hR hTube hc hreach hρ hρR x.val = _
  simp only [flatCoord, x.property, ↓reduceDIte]

/-- The distance to the patch is the flat distance to the flat patch. -/
theorem infDist_flatMap {q : normalHyperplane n × ℝ} (h : radSq q ≤ ρ^2) :
    infDist (flatMap F normal n hn hR hTube q) (patch F n hn) = Real.sqrt (radSq q) := by
  have hm := ofFlat_mem (H := normalHyperplane n) h
  exact (F.patch_cappedDisplacement_nearest (F.outwardNormal normal hR hTube) n hn
    (F.outwardNormal_curvatureBound normal hR hTube hc) hR
    (F.outwardNormal_normalTube_injOn normal hR hTube) hreach hm.1 (ofFlat q).2.1 (ofFlat q).2.2
    hm.2.1 hm.2.2.1 hρ hρR hm.2.2.2).2.1

end Chart

/-! ### The push at a fixed thickness -/

variable {a : ℝ}

/-- The closure of the open neighbourhood of the disk with the open
neighbourhood of the patch removed. -/
def carvedRegion (a : ℝ) : Set (Ambient d) :=
  closure (thickening a F.image \ thickening a (patch F n hn))

open Classical in
/-- The ambient push: the flat cap push in the coordinates of the patch
neighbourhood, and the identity outside it. -/
def readoutPush (ha : 0 < a) (haR : a < R) (x : Ambient d) : Ambient d :=
  if x ∈ cthickening (rad R a) (patch F n hn) then
    flatMap F normal n hn hR hTube (capPush a (aux R a)
      (flatCoord F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) x))
  else x

/-- The part of space described by the known region of the flat model. -/
def knownImage (a : ℝ) : Set (Ambient d) :=
  flatMap F normal n hn hR hTube '' known (H := normalHyperplane n) a (aux R a)

section Fixed
variable (ha : 0 < a) (haR : a < R)
include hreach ha haR

omit hc hreach in
/-- On the slab the distance to the disk is the positive part of the height. -/
theorem infDist_image_flatMap_slab {q : normalHyperplane n × ℝ} (hw : ‖q.1‖ ≤ 1)
    (h : radSq q ≤ (rad R a)^2) :
    infDist (flatMap F normal n hn hR hTube q) F.image = max 0 q.2 := by
  rw [flatMap_of_norm_le F normal n hn hR hTube hw]
  exact F.infDist_image_normalRay normal hR hTube _ _ (height_abs_lt ha haR h)

omit hreach in
theorem knownImage_subset : knownImage F normal n hn hR hTube a ⊆ cthickening a F.image := by
  rintro x ⟨q, hq, rfl⟩
  have hb := aux_pos haR
  have hne : F.image.Nonempty := F.interior_image_nonempty.mono interior_subset
  by_cases hw : ‖q.1‖ ≤ 1
  · rw [mem_cthickening_iff_infDist_le hne ha.le,
      infDist_image_flatMap_slab F normal n hn hR hTube ha haR hw
        (radSq_le_of_known ha haR hq)]
    exact max_le ha.le hq.2.1
  · rw [not_le] at hw
    have hball := rim_small_ball hq
    exact flatMap_mem_cthickening_of_rim F normal n hn hR hTube hc hw.le hb
      (by unfold aux; linarith) ha.le (by linarith)

omit hreach in
/-- In the known region the open neighbourhood of the disk is the part
below the top level. -/
theorem flatMap_mem_thickening_iff {q : normalHyperplane n × ℝ}
    (hq : q ∈ known (H := normalHyperplane n) a (aux R a)) :
    flatMap F normal n hn hR hTube q ∈ thickening a F.image ↔ q.2 < a := by
  have hb := aux_pos haR
  have hne : F.image.Nonempty := F.interior_image_nonempty.mono interior_subset
  by_cases hw : ‖q.1‖ ≤ 1
  · rw [mem_thickening_iff_infDist_lt hne,
      infDist_image_flatMap_slab F normal n hn hR hTube ha haR hw
        (radSq_le_of_known ha haR hq), max_lt_iff]
    exact and_iff_right ha
  · rw [not_le] at hw
    have hτ : q.2 < a := by
      refine lt_of_le_of_ne hq.2.1 ?_
      intro he
      exact absurd (norm_le_one_of_mem_known_top ha hb hq he) (not_le.mpr hw)
    refine iff_of_true ?_ hτ
    have hball := rim_large_ball hb hq hτ
    exact flatMap_mem_thickening_of_rim F normal n hn hR hTube hc hw.le
      (by linarith : 0 < 2*aux R a) (by unfold aux; linarith) ha (by linarith)

omit hc hreach in
/-- Every outer parallel point over the closed far hemisphere is in the
carved region. -/
theorem outerBoundaryMap_mem_carvedRegion {ξ : Boundary d} (hξ : ⟪n, ξ.val⟫_ℝ ≤ 0) :
    F.outerBoundaryMap normal hR hTube a ξ ∈ carvedRegion F n hn a := by
  have hclosed : IsClosed ((F.outerBoundaryMap normal hR hTube a) ⁻¹' carvedRegion F n hn a) :=
    isClosed_closure.preimage (F.outerBoundaryMap normal hR hTube a).contMDiff.continuous
  have hmem : ξ ∈ closure {x : Boundary d | 0 < ⟪-n, x.val⟫_ℝ} :=
    closedHemisphere_subset_closure_strict (-n) (by rwa [norm_neg]) (by
      change 0 ≤ ⟪-n, ξ.val⟫_ℝ
      rw [inner_neg_left]
      linarith)
  apply closure_minimal _ hclosed hmem
  intro y hy
  change 0 < ⟪-n, y.val⟫_ℝ at hy
  rw [inner_neg_left] at hy
  have hA : IsCompact (F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n, x.val⟫_ℝ}) := by
    rw [← patch_eq_image]
    exact F.isCompact_stereographicPatch n hn
  have h := F.outerBoundaryMap_mem_closure_complement_of_not_mem_patch normal hR hTube
    {x : Boundary d | 0 ≤ ⟪n, x.val⟫_ℝ} hA ha haR y (by
      change ¬0 ≤ ⟪n, y.val⟫_ℝ
      linarith)
  rw [← patch_eq_image] at h
  exact h

omit hc hreach in
/-- No outer parallel point over the open near hemisphere is in the carved
region. -/
theorem outerBoundaryMap_not_mem_carvedRegion {ξ : Boundary d} (hξ : 0 < ⟪n, ξ.val⟫_ℝ) :
    F.outerBoundaryMap normal hR hTube a ξ ∉ carvedRegion F n hn a := by
  have hne : F.image.Nonempty := F.interior_image_nonempty.mono interior_subset
  have hAclosed : IsClosed {x : Boundary d | ⟪n, x.val⟫_ℝ ≤ 0} :=
    isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const
  have hA : IsCompact (F.boundaryMap '' {x : Boundary d | ⟪n, x.val⟫_ℝ ≤ 0}) :=
    hAclosed.isCompact.image F.boundaryMap.contMDiff.continuous
  have hcl : carvedRegion F n hn a ⊆
      F.image ∪ cthickening a (F.boundaryMap '' {x : Boundary d | ⟪n, x.val⟫_ℝ ≤ 0}) := by
    apply closure_minimal _ (F.isClosed_image.union isClosed_cthickening)
    rintro z ⟨hzK, hzP⟩
    by_cases hzi : z ∈ interior F.image
    · exact Or.inl (interior_subset hzi)
    right
    obtain ⟨p, hp, hd⟩ := exists_frontier_nearest F.isCompact_image hne hzi
    rw [← F.boundaryMap_range_eq_frontier] at hp
    obtain ⟨u, rfl⟩ := hp
    have hlt : dist z (F.boundaryMap u) < a := by
      rw [← hd]
      exact (mem_thickening_iff_infDist_lt hne).mp hzK
    by_cases hu : 0 ≤ ⟪n, u.val⟫_ℝ
    · exfalso
      apply hzP
      rw [patch_eq_image]
      exact mem_thickening_iff.mpr ⟨F.boundaryMap u, ⟨u, hu, rfl⟩, hlt⟩
    · exact mem_cthickening_of_dist_le z (F.boundaryMap u) a _ ⟨u, (not_le.mp hu).le, rfl⟩ hlt.le
  intro hmem
  rcases hcl hmem with hK | hP
  · rw [outerBoundaryMap_eq_normalRay] at hK
    exact F.outwardNormal_positive_notMem normal hR hTube ξ ⟨ha, haR⟩ hK
  · have := (F.outerBoundaryMap_mem_cthickening_patch_iff normal hR hTube
      {x : Boundary d | ⟪n, x.val⟫_ℝ ≤ 0} hA ha.le haR ξ).mp hP
    change ⟪n, ξ.val⟫_ℝ ≤ 0 at this
    linarith

omit hc hreach ha haR in
theorem carvedRegion_subset : carvedRegion F n hn a ⊆ cthickening a F.image :=
  closure_minimal (sdiff_subset.trans (thickening_subset_cthickening a _)) isClosed_cthickening

omit hc hreach ha haR in
theorem carvedRegion_subset_compl :
    carvedRegion F n hn a ⊆ (thickening a (patch F n hn))ᶜ :=
  closure_minimal (fun _ hz => hz.2) isOpen_thickening.isClosed_compl

/-- In the known region the carved region of space is the carved region of
the flat model. -/
theorem flatMap_mem_carvedRegion_iff {q : normalHyperplane n × ℝ}
    (hq : q ∈ known (H := normalHyperplane n) a (aux R a)) :
    flatMap F normal n hn hR hTube q ∈ carvedRegion F n hn a ↔
      q ∈ carved (H := normalHyperplane n) a (aux R a) := by
  have hb := aux_pos haR
  have hrad := radSq_le_of_known ha haR hq
  have hinf := infDist_flatMap F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) hrad
  have hrnn : 0 ≤ radSq q := by
    unfold radSq
    positivity
  constructor
  · intro hX
    have hnot := carvedRegion_subset_compl F n hn hX
    rw [mem_compl_iff, mem_thickening_iff_infDist_lt (patch_nonempty F n hn), hinf, not_lt,
      Real.le_sqrt ha.le hrnn] at hnot
    apply mem_carved_of_le_radSq hq hnot
    rintro ⟨hw, hτ⟩
    have hpos : 0 < ⟪n, (inverseStereoSphere n hn q.1).val⟫_ℝ := by
      change 0 < ⟪n, inverseStereo n q.1⟫_ℝ
      rw [inverseStereo_inner n hn]
      apply div_pos _ (by positivity)
      nlinarith [norm_nonneg q.1]
    apply outerBoundaryMap_not_mem_carvedRegion F normal n hn hR hTube ha haR hpos
    rw [flatMap_of_norm_le F normal n hn hR hTube hw.le, hτ] at hX
    rw [outerBoundaryMap_eq_normalRay]
    exact hX
  · intro hcar
    have hle := le_radSq_of_mem_carved (b := aux R a) hcar
    have hnotP : flatMap F normal n hn hR hTube q ∉ thickening a (patch F n hn) := by
      rw [mem_thickening_iff_infDist_lt (patch_nonempty F n hn), hinf, not_lt,
        Real.le_sqrt ha.le hrnn]
      exact hle
    by_cases hτ : q.2 < a
    · exact subset_closure
        ⟨(flatMap_mem_thickening_iff F normal n hn hR hTube hc ha haR hq).mpr hτ, hnotP⟩
    · have hτa : q.2 = a := le_antisymm hq.2.1 (not_lt.mp hτ)
      have hw : ‖q.1‖ ≤ 1 := norm_le_one_of_mem_known_top ha hb hq hτa
      have hw1 : ‖q.1‖ = 1 := by
        refine le_antisymm hw ?_
        rcases hcar.2.2.2 with h | h
        · linarith
        · rwa [hτa, tubeRad_of_sq_le le_rfl] at h
      have hzero : ⟪n, (inverseStereoSphere n hn q.1).val⟫_ℝ ≤ 0 := by
        change ⟪n, inverseStereo n q.1⟫_ℝ ≤ 0
        rw [inverseStereo_inner n hn, hw1]
        norm_num
      have h := outerBoundaryMap_mem_carvedRegion F normal n hn hR hTube ha haR hzero
      rw [outerBoundaryMap_eq_normalRay] at h
      rw [flatMap_of_norm_le F normal n hn hR hTube hw, hτa]
      exact h

/-- Outside the known region the closed neighbourhood of the disk lies in
the carved region. -/
theorem mem_carvedRegion_of_not_mem_knownImage {x : Ambient d}
    (hx : x ∈ cthickening a F.image) (hU : x ∉ knownImage F normal n hn hR hTube a) :
    x ∈ carvedRegion F n hn a := by
  have hb := aux_pos haR
  have hρ := rad_nonneg ha haR
  have hρR := rad_lt haR
  have hnotP : x ∉ thickening a (patch F n hn) := by
    intro hxP
    have hxN : x ∈ cthickening (rad R a) (patch F n hn) :=
      cthickening_mono (by unfold rad; linarith) _ (thickening_subset_cthickening a _ hxP)
    obtain ⟨hr, hΨ⟩ := flatMap_flatCoord F normal n hn hR hTube hc hreach hρ hρR hxN
    have hinf := infDist_flatMap F normal n hn hR hTube hc hreach hρ hρR hr
    rw [hΨ] at hinf
    rw [mem_thickening_iff_infDist_lt (patch_nonempty F n hn), hinf, Real.sqrt_lt' ha] at hxP
    exact hU ⟨_, mem_known_of_radSq_le ha hb hxP.le, hΨ⟩
  by_cases hxK : x ∈ thickening a F.image
  · exact subset_closure ⟨hxK, hnotP⟩
  have hfr : x ∈ frontier (cthickening a F.image) := by
    rw [isClosed_cthickening.frontier_eq, F.interior_cthickening_image normal hTube ha haR]
    exact ⟨hx, hxK⟩
  rw [F.frontier_cthickening_image_eq_outerBoundary normal hR hTube ha.le haR] at hfr
  obtain ⟨ξ, rfl⟩ := hfr
  by_cases hξ : ⟪n, ξ.val⟫_ℝ ≤ 0
  · exact outerBoundaryMap_mem_carvedRegion F normal n hn hR hTube ha haR hξ
  exfalso
  rw [not_le] at hξ
  have hunit : ‖ξ.val‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
  have hv : ‖hemisphereStereo n hn ξ.val‖ ≤ 1 := norm_hemisphereStereo_le_one n hn hunit hξ.le
  have he : inverseStereoSphere n hn (hemisphereStereo n hn ξ.val) = ξ :=
    Subtype.ext (inverseStereo_hemisphereStereo n hn hunit hξ.le)
  apply hU
  refine ⟨(hemisphereStereo n hn ξ.val, a), ⟨by linarith, le_rfl, hv.trans one_le_ballRad⟩, ?_⟩
  have h := flatMap_of_norm_le F normal n hn hR hTube (q := (hemisphereStereo n hn ξ.val, a)) hv
  rw [h]
  change F.normalRay (F.outwardNormal normal hR hTube)
    (inverseStereoSphere n hn (hemisphereStereo n hn ξ.val)) a = _
  rw [he, outerBoundaryMap_eq_normalRay]

/-- On the known region the push is the flat cap push. -/
theorem readoutPush_flatMap {q : normalHyperplane n × ℝ}
    (hq : q ∈ known (H := normalHyperplane n) a (aux R a)) :
    readoutPush F normal n hn hR hTube hc hreach ha haR (flatMap F normal n hn hR hTube q) =
      flatMap F normal n hn hR hTube (capPush a (aux R a) q) := by
  have hrad := radSq_le_of_known ha haR hq
  have hm := flatMap_mem F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) hrad
  simp only [readoutPush, hm, ↓reduceIte]
  rw [flatCoord_flatMap F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) hrad]

private theorem flatCoord_slab_le {x : Ambient d} (hx : x ∈ cthickening a F.image)
    (hxN : x ∈ cthickening (rad R a) (patch F n hn))
    (hw : ‖(flatCoord F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) x).1‖ ≤ 1) :
    (flatCoord F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) x).2 ≤ a := by
  have hne : F.image.Nonempty := F.interior_image_nonempty.mono interior_subset
  obtain ⟨hr, hΨ⟩ := flatMap_flatCoord F normal n hn hR hTube hc hreach
    (rad_nonneg ha haR) (rad_lt haR) hxN
  have hinf := infDist_image_flatMap_slab F normal n hn hR hTube ha haR hw hr
  rw [hΨ] at hinf
  have := (mem_cthickening_iff_infDist_le hne ha.le).mp hx
  rw [hinf] at this
  exact (le_max_right _ _).trans this

/-- Outside the known region the push is the identity on the closed
neighbourhood of the disk. -/
theorem readoutPush_eq_self {x : Ambient d} (hx : x ∈ cthickening a F.image)
    (hU : x ∉ knownImage F normal n hn hR hTube a) :
    readoutPush F normal n hn hR hTube hc hreach ha haR x = x := by
  unfold readoutPush
  split_ifs with hxN
  · obtain ⟨hr, hΨ⟩ := flatMap_flatCoord F normal n hn hR hTube hc hreach
      (rad_nonneg ha haR) (rad_lt haR) hxN
    have hq : flatCoord F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) x ∉
        known (H := normalHyperplane n) a (aux R a) := fun h => hU ⟨_, h, hΨ⟩
    rw [capPush_eq_self_of_not_mem ha (aux_pos haR) hq
      (flatCoord_slab_le F normal n hn hR hTube hc hreach ha haR hx hxN), hΨ]
  · rfl

theorem knownImage_subset_cthickening_patch :
    knownImage F normal n hn hR hTube a ⊆ cthickening (a+2*aux R a) (patch F n hn) := by
  rintro x ⟨q, hq, rfl⟩
  have hb := aux_pos haR
  rw [mem_cthickening_iff_infDist_le (patch_nonempty F n hn) (by linarith),
    infDist_flatMap F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR)
      (radSq_le_of_known ha haR hq), Real.sqrt_le_left (by linarith)]
  exact radSq_le_of_mem_known hb hq

/-- The push is continuous on the closed neighbourhood of the disk. -/
theorem continuousOn_readoutPush :
    ContinuousOn (readoutPush F normal n hn hR hTube hc hreach ha haR) (cthickening a F.image) := by
  have hb := aux_pos haR
  have hρ := rad_nonneg ha haR
  have hρR := rad_lt haR
  have h₁ : ContinuousOn (readoutPush F normal n hn hR hTube hc hreach ha haR)
      (cthickening a F.image ∩ cthickening (rad R a) (patch F n hn)) := by
    have hcomp : ContinuousOn (fun x => flatMap F normal n hn hR hTube (capPush a (aux R a)
        (flatCoord F normal n hn hR hTube hc hreach hρ hρR x)))
        (cthickening a F.image ∩ cthickening (rad R a) (patch F n hn)) := by
      apply (continuousOn_flatMap F normal n hn hR hTube hc (rad R a)).comp
        ((continuous_capPush ha hb).comp_continuousOn
          ((continuousOn_flatCoord F normal n hn hR hTube hc hreach hρ hρR).mono
            inter_subset_right))
      rintro x ⟨hx, hxN⟩
      obtain ⟨hr, hΨ⟩ := flatMap_flatCoord F normal n hn hR hTube hc hreach hρ hρR hxN
      change radSq (capPush a (aux R a)
        (flatCoord F normal n hn hR hTube hc hreach hρ hρR x)) ≤ (rad R a)^2
      by_cases hq : flatCoord F normal n hn hR hTube hc hreach hρ hρR x ∈
          known (H := normalHyperplane n) a (aux R a)
      · exact radSq_le_of_known ha haR
          (carved_subset_known ((capPush_mem_carved_iff ha hb _).mpr hq))
      · rw [capPush_eq_self_of_not_mem ha hb hq
          (flatCoord_slab_le F normal n hn hR hTube hc hreach ha haR hx hxN)]
        exact hr
    apply hcomp.congr
    rintro x ⟨_, hxN⟩
    simp only [readoutPush, hxN, ↓reduceIte]
  have h₂ : ContinuousOn (readoutPush F normal n hn hR hTube hc hreach ha haR)
      (cthickening a F.image ∩ {x | a+(5/2)*aux R a ≤ infDist x (patch F n hn)}) := by
    apply continuousOn_id.congr
    rintro x ⟨hx, hfar⟩
    apply readoutPush_eq_self F normal n hn hR hTube hc hreach ha haR hx
    intro hU
    have := (mem_cthickening_iff_infDist_le (patch_nonempty F n hn) (by linarith)).mp
      (knownImage_subset_cthickening_patch F normal n hn hR hTube hc hreach ha haR hU)
    change a+(5/2)*aux R a ≤ infDist x (patch F n hn) at hfar
    linarith
  have hcl₁ : IsClosed (cthickening a F.image ∩ cthickening (rad R a) (patch F n hn)) :=
    isClosed_cthickening.inter isClosed_cthickening
  have hcl₂ : IsClosed (cthickening a F.image ∩
      {x | a+(5/2)*aux R a ≤ infDist x (patch F n hn)}) :=
    isClosed_cthickening.inter (isClosed_le continuous_const (continuous_infDist_pt _))
  apply (h₁.union_of_isClosed h₂ hcl₁ hcl₂).mono
  intro x hx
  by_cases hd : infDist x (patch F n hn) ≤ rad R a
  · exact Or.inl ⟨hx, (mem_cthickening_iff_infDist_le (patch_nonempty F n hn) hρ).mpr hd⟩
  · refine Or.inr ⟨hx, ?_⟩
    rw [not_le] at hd
    change a+(5/2)*aux R a ≤ infDist x (patch F n hn)
    unfold rad at hd
    linarith

omit ha haR in
private theorem flatMap_injOn {q₁ q₂ : normalHyperplane n × ℝ} (ha : 0 < a) (haR : a < R)
    (h₁ : radSq q₁ ≤ (rad R a)^2) (h₂ : radSq q₂ ≤ (rad R a)^2)
    (h : flatMap F normal n hn hR hTube q₁ = flatMap F normal n hn hR hTube q₂) : q₁ = q₂ := by
  rw [← flatCoord_flatMap F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) h₁,
    ← flatCoord_flatMap F normal n hn hR hTube hc hreach (rad_nonneg ha haR) (rad_lt haR) h₂, h]

/-- The push is a bijection from the closed neighbourhood of the disk onto
the carved region. -/
theorem bijOn_readoutPush :
    BijOn (readoutPush F normal n hn hR hTube hc hreach ha haR) (cthickening a F.image)
      (carvedRegion F n hn a) := by
  have hb := aux_pos haR
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hU : x ∈ knownImage F normal n hn hR hTube a
    · obtain ⟨q, hq, rfl⟩ := hU
      have hcar := (capPush_mem_carved_iff ha hb q).mpr hq
      rw [readoutPush_flatMap F normal n hn hR hTube hc hreach ha haR hq]
      exact (flatMap_mem_carvedRegion_iff F normal n hn hR hTube hc hreach ha haR
        (carved_subset_known hcar)).mpr hcar
    · rw [readoutPush_eq_self F normal n hn hR hTube hc hreach ha haR hx hU]
      exact mem_carvedRegion_of_not_mem_knownImage F normal n hn hR hTube hc hreach ha haR hx hU
  · intro x₁ hx₁ x₂ hx₂ h
    by_cases hU₁ : x₁ ∈ knownImage F normal n hn hR hTube a
    · obtain ⟨q₁, hq₁, rfl⟩ := hU₁
      have hk₁ := carved_subset_known ((capPush_mem_carved_iff ha hb q₁).mpr hq₁)
      rw [readoutPush_flatMap F normal n hn hR hTube hc hreach ha haR hq₁] at h
      by_cases hU₂ : x₂ ∈ knownImage F normal n hn hR hTube a
      · obtain ⟨q₂, hq₂, rfl⟩ := hU₂
        have hk₂ := carved_subset_known ((capPush_mem_carved_iff ha hb q₂).mpr hq₂)
        rw [readoutPush_flatMap F normal n hn hR hTube hc hreach ha haR hq₂] at h
        have := flatMap_injOn F normal n hn hR hTube hc hreach ha haR
          (radSq_le_of_known ha haR hk₁) (radSq_le_of_known ha haR hk₂) h
        rw [(capPush_bijective ha hb).1 this]
      · rw [readoutPush_eq_self F normal n hn hR hTube hc hreach ha haR hx₂ hU₂] at h
        exact absurd ⟨_, hk₁, h⟩ hU₂
    · rw [readoutPush_eq_self F normal n hn hR hTube hc hreach ha haR hx₁ hU₁] at h
      by_cases hU₂ : x₂ ∈ knownImage F normal n hn hR hTube a
      · obtain ⟨q₂, hq₂, rfl⟩ := hU₂
        have hk₂ := carved_subset_known ((capPush_mem_carved_iff ha hb q₂).mpr hq₂)
        rw [readoutPush_flatMap F normal n hn hR hTube hc hreach ha haR hq₂] at h
        exact absurd ⟨_, hk₂, h.symm⟩ hU₁
      · rwa [readoutPush_eq_self F normal n hn hR hTube hc hreach ha haR hx₂ hU₂] at h
  · intro y hy
    have hyK := carvedRegion_subset F n hn hy
    by_cases hU : y ∈ knownImage F normal n hn hR hTube a
    · obtain ⟨q', hq', rfl⟩ := hU
      have hcar := (flatMap_mem_carvedRegion_iff F normal n hn hR hTube hc hreach ha haR hq').mp hy
      obtain ⟨q, rfl⟩ := (capPush_bijective ha hb).2 q'
      have hq := (capPush_mem_carved_iff ha hb q).mp hcar
      exact ⟨flatMap F normal n hn hR hTube q,
        knownImage_subset F normal n hn hR hTube hc ha haR ⟨q, hq, rfl⟩,
        readoutPush_flatMap F normal n hn hR hTube hc hreach ha haR hq⟩
    · exact ⟨y, hyK, readoutPush_eq_self F normal n hn hR hTube hc hreach ha haR hyK hU⟩

/-- A point of the closed neighbourhood is in the open neighbourhood exactly
when the push sends it off the closed neighbourhood of the patch and into the
open neighbourhood of the disk. -/
theorem readoutPush_mem_iff {x : Ambient d} (hx : x ∈ cthickening a F.image) :
    readoutPush F normal n hn hR hTube hc hreach ha haR x ∈
      thickening a F.image \ cthickening a (patch F n hn) ↔ x ∈ thickening a F.image := by
  have hb := aux_pos haR
  have hρ := rad_nonneg ha haR
  have hρR := rad_lt haR
  by_cases hU : x ∈ knownImage F normal n hn hR hTube a
  · obtain ⟨q, hq, rfl⟩ := hU
    have hcar := (capPush_mem_carved_iff ha hb q).mpr hq
    have hk := carved_subset_known hcar
    have hrad := radSq_le_of_known ha haR hk
    have hrnn : 0 ≤ radSq (capPush a (aux R a) q) := by
      unfold radSq
      positivity
    rw [readoutPush_flatMap F normal n hn hR hTube hc hreach ha haR hq, mem_sdiff,
      flatMap_mem_thickening_iff F normal n hn hR hTube hc ha haR hk,
      mem_cthickening_iff_infDist_le (patch_nonempty F n hn) ha.le,
      infDist_flatMap F normal n hn hR hTube hc hreach hρ hρR hrad, not_le,
      Real.lt_sqrt ha.le, flatMap_mem_thickening_iff F normal n hn hR hTube hc ha haR hq]
    have h₁ := capPush_mem_carvedInterior_iff ha hb q
    rw [mem_carvedInterior_iff] at h₁
    constructor
    · rintro ⟨g₁, g₂⟩
      exact (h₁.mp ⟨hcar, g₁, g₂⟩).2
    · intro g
      have := h₁.mpr ⟨hq, g⟩
      exact ⟨this.2.1, this.2.2⟩
  · rw [readoutPush_eq_self F normal n hn hR hTube hc hreach ha haR hx hU]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    intro hxP
    have hxN : x ∈ cthickening (rad R a) (patch F n hn) :=
      cthickening_mono (by unfold rad; linarith) _ hxP
    obtain ⟨hr, hΨ⟩ := flatMap_flatCoord F normal n hn hR hTube hc hreach hρ hρR hxN
    have hinf := infDist_flatMap F normal n hn hR hTube hc hreach hρ hρR hr
    rw [hΨ] at hinf
    rw [mem_cthickening_iff_infDist_le (patch_nonempty F n hn) ha.le, hinf,
      Real.sqrt_le_left ha.le] at hxP
    exact hU ⟨_, mem_known_of_radSq_le ha hb hxP, hΨ⟩

omit hc hreach in
include normal hTube in
/-- The interior of the carved region. -/
theorem interior_carvedRegion :
    interior (carvedRegion F n hn a) =
      thickening a F.image \ cthickening a (patch F n hn) := by
  apply Subset.antisymm
  · intro z hz
    refine ⟨?_, ?_⟩
    · rw [← F.interior_cthickening_image normal hTube ha haR]
      exact interior_mono (carvedRegion_subset F n hn (a := a)) hz
    · have h := interior_mono (carvedRegion_subset_compl F n hn (a := a)) hz
      rw [interior_compl, closure_thickening ha] at h
      exact h
  · apply interior_maximal _ (isOpen_thickening.sdiff isClosed_cthickening)
    intro z hz
    exact subset_closure ⟨hz.1, fun h => hz.2 (thickening_subset_cthickening a _ h)⟩

end Fixed

/-! ### The two homeomorphisms -/

section Homeomorphs
variable (ha : 0 < a) (haR : a < R)
include hreach

/-- The closed neighbourhood of the disk is homeomorphic to the carved
region, with the push as forward map. -/
def carvedRegionHomeomorph : cthickening a F.image ≃ₜ carvedRegion F n hn a := by
  haveI : CompactSpace (cthickening a F.image) :=
    isCompact_iff_compactSpace.mp F.isCompact_image.cthickening
  exact Continuous.homeoOfEquivCompactToT2
    (f := (bijOn_readoutPush F normal n hn hR hTube hc hreach ha haR).equiv _)
    ((continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_readoutPush F normal n hn hR hTube hc hreach ha haR)).subtype_mk _)

@[simp] theorem carvedRegionHomeomorph_apply (x : cthickening a F.image) :
    (carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR x).val =
      readoutPush F normal n hn hR hTube hc hreach ha haR x.val := rfl

omit hc hreach in
theorem sdiff_subset_carvedRegion :
    thickening a F.image \ cthickening a (patch F n hn) ⊆ carvedRegion F n hn a :=
  fun _ hz => subset_closure ⟨hz.1, fun h => hz.2 (thickening_subset_cthickening a _ h)⟩

theorem readoutPush_symm (y : carvedRegion F n hn a) :
    readoutPush F normal n hn hR hTube hc hreach ha haR
      ((carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR).symm y).val = y.val :=
  congrArg Subtype.val
    ((carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR).apply_symm_apply y)

theorem symm_mem_thickening {y : Ambient d}
    (hy : y ∈ thickening a F.image \ cthickening a (patch F n hn)) :
    ((carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR).symm
      ⟨y, sdiff_subset_carvedRegion F n hn hy⟩).val ∈ thickening a F.image := by
  apply (readoutPush_mem_iff F normal n hn hR hTube hc hreach ha haR
    ((carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR).symm
      ⟨y, sdiff_subset_carvedRegion F n hn hy⟩).property).mp
  rw [readoutPush_symm]
  exact hy

/-- The open neighbourhood of the disk is homeomorphic to the interior of
the carved region, again with the push as forward map. -/
def carvedInteriorHomeomorph :
    thickening a F.image ≃ₜ ↥(thickening a F.image \ cthickening a (patch F n hn)) where
  toFun x := ⟨readoutPush F normal n hn hR hTube hc hreach ha haR x.val,
    (readoutPush_mem_iff F normal n hn hR hTube hc hreach ha haR
      (thickening_subset_cthickening a _ x.property)).mpr x.property⟩
  invFun y := ⟨((carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR).symm
      ⟨y.val, sdiff_subset_carvedRegion F n hn y.property⟩).val,
    symm_mem_thickening F normal n hn hR hTube hc hreach ha haR y.property⟩
  left_inv x := by
    apply Subtype.ext
    have he : (⟨readoutPush F normal n hn hR hTube hc hreach ha haR x.val,
        sdiff_subset_carvedRegion F n hn
          ((readoutPush_mem_iff F normal n hn hR hTube hc hreach ha haR
            (thickening_subset_cthickening a _ x.property)).mpr x.property)⟩ :
          carvedRegion F n hn a) =
        carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR
          ⟨x.val, thickening_subset_cthickening a _ x.property⟩ := Subtype.ext rfl
    change ((carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR).symm _).val = x.val
    rw [he, Homeomorph.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    exact readoutPush_symm F normal n hn hR hTube hc hreach ha haR _
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_readoutPush F normal n hn hR hTube hc hreach ha haR).mono
        (thickening_subset_cthickening a _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp
      ((carvedRegionHomeomorph F normal n hn hR hTube hc hreach ha haR).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _

@[simp] theorem carvedInteriorHomeomorph_apply (x : thickening a F.image) :
    (carvedInteriorHomeomorph F normal n hn hR hTube hc hreach ha haR x).val =
      readoutPush F normal n hn hR hTube hc hreach ha haR x.val := rfl

end Homeomorphs

end ExtendibilityPaper.SectionSeven.ReadoutPush

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.closedBall_inward_subset_image,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.continuousOn_readoutPush,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.bijOn_readoutPush,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.readoutPush_mem_iff,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.interior_carvedRegion,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.outerBoundaryMap_mem_carvedRegion,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.outerBoundaryMap_not_mem_carvedRegion,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.carvedRegionHomeomorph,
      ``ExtendibilityPaper.SectionSeven.ReadoutPush.carvedInteriorHomeomorph] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
