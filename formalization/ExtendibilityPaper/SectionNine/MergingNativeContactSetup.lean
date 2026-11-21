import ExtendibilityPaper.SectionNine.MergingNativeContactChart
import ExtendibilityPaper.SectionNine.MergingNativeContactSlab

/-!
# The boundary of the rounded middle near one cut, in the sphere chart

`FaceSetup` collects, for one end `j`, a parametrization of the rounded
middle `Dm` in which the flat face of cut `j` is the round cap of height `a`
about a pole `q` and the flat face of the other cut is the opposite cap, a
global extension `Ψ`, and the middle seam profile of `Dm` in a cut collar of
width `b/32`.

With `σ = sphereChart Ψ q`, the height `t = U + b/16` from the cut and the
wall function `V`:

* `FaceSetup.chart_zero`: at every chart point in the slab the rounding
  function `smoothMax (c·b) t V` vanishes;
* `FaceSetup.chart_face_iff`: the closed chart ball of the cap radius is the
  set of chart points on the flat face;
* `FaceSetup.chart_flat`: a chart point in the slab with `c·b ≤ t - V` is in
  that ball;
* `FaceSetup.chart_bounded`: the chart points in the slab are in the chart
  ball of the cap radius of `-a`;
* `FaceSetup.sphere_wall`, `FaceSetup.sphere_mem_band`: on the chart sphere
  the wall function is `-(c·b)`, and the sphere is in the open band
  `contactBand` where the two functions are smooth with surjective
  differential.

`slab_cap_unique`: the slabs of the two cuts are disjoint. `face_mem_slab`,
`slab_flat_mem_face`: the flat face is the part of the slab with `t = 0`
and `V ≤ -(c·b)`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V'" => Ambient (m+1)

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c

/-! ### The slab and the flat face -/

omit [NeZero m] in
theorem slab_mono (j : Bool) {η η' : ℝ} (h : η ≤ η') :
    cutSlabRegion F i ν hs tube j b η ⊆ cutSlabRegion F i ν hs tube j b η' :=
  image_mono (prod_mono_right (Ioo_subset_Ioo (by linarith) (by linarith)))

include H in
/-- The slabs of the two cuts are disjoint. -/
theorem slab_cap_unique {j k : Bool} {η η' : ℝ} (hη : η ≤ b/32) (hη' : η' ≤ b/32)
    {x : Ambient (m+1)} (hj : x ∈ cutSlabRegion F i ν hs tube j b η)
    (hk : x ∈ cutSlabRegion F i ν hs tube k b η') : j = k := by
  have hb := H.hb
  have bs := H.hbs
  obtain ⟨⟨q,n⟩,⟨hq,hn⟩,eq⟩ := hj
  obtain ⟨⟨q',n'⟩,⟨hq',hn'⟩,eq'⟩ := hk
  have pair := outTube
    (show (q,n) ∈ (univ : Set (Boundary (m+1))) ×ˢ Ioo (-s) s from
      ⟨trivial,⟨by linarith [hn.1],by linarith [hn.2]⟩⟩)
    (show (q',n') ∈ (univ : Set (Boundary (m+1))) ×ˢ Ioo (-s) s from
      ⟨trivial,⟨by linarith [hn'.1],by linarith [hn'.2]⟩⟩) (eq.trans eq'.symm)
  have qq : q = q' := congrArg Prod.fst pair
  exact cap_unique F i ν H (cutOpenCap_subset i j hq) (qq ▸ cutOpenCap_subset i k hq')

include H in
/-- A point of the flat face is in every slab, at the cut height and at
wall depth at least `c·b`. -/
theorem face_mem_slab (j : Bool) {η : ℝ} (hη0 : 0 < η) {x : Ambient (m+1)}
    (hx : x ∈ cutFace F i ν hs tube j b c) (hT : x ∈ T) :
    x ∈ cutSlabRegion F i ν hs tube j b η ∧ seamTop F outN outTube b x + b/16 = 0 ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤ -(c*b) := by
  have hb := H.hb
  have bs := H.hbs
  obtain ⟨q,hq,eq,wall⟩ := (mem_cutFace_iff F i ν hs tube H j x).mp hx
  have noRim : q ∈ rim i j → False := fun hr => by
    have out := not_mem_tube_of_rim F i ν hs tube H j hr (τ := 0)
      (by rw [abs_zero]; positivity)
    rw [add_zero] at out
    exact out (eq ▸ hT)
  have hoc : q ∈ cutOpenCap i j := by
    cases j
    · exact lt_of_le_of_ne hq (fun e => noRim e)
    · exact lt_of_le_of_ne hq (fun e => noRim e.symm)
  have hns : |7*b/16| < s := by
    rw [abs_of_pos (by positivity)]
    linarith
  have height : seamTop F outN outTube b x = 7*b/16 - b/2 := by
    rw [← eq,seamTop]
    exact congrArg (fun r => r - b/2) (F.signedNormalHeight_normalTube outN outTube q _ hns)
  exact ⟨⟨(q,7*b/16),⟨hoc,⟨by linarith,by linarith⟩⟩,eq⟩,by rw [height]; ring,wall⟩

include H in
/-- A slab point at the cut height and wall depth at least `c·b` is on the
flat face. -/
theorem slab_flat_mem_face (j : Bool) {η : ℝ} (hη : η ≤ b/32) {x : Ambient (m+1)}
    (hx : x ∈ cutSlabRegion F i ν hs tube j b η)
    (flat : seamTop F outN outTube b x + b/16 = 0)
    (wall : seamWall F outN outTube (F.boundaryMap '' rim i j) b x ≤ -(c*b)) :
    x ∈ cutFace F i ν hs tube j b c := by
  obtain ⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩ := hx
  rw [slab_height F i ν hs tube H hη q hn] at flat
  obtain rfl : n = 7*b/16 := by linarith
  exact (mem_cutFace_iff F i ν hs tube H j _).mpr ⟨q,cutOpenCap_subset i j hq,rfl,wall⟩

/-! ### The band -/

/-- The open band at cut `j` on which the height and wall functions are
smooth with surjective differential. -/
def contactBand (j : Bool) (s b : ℝ) : Set (Ambient (m+1)) :=
  cutSlabRegion F i ν hs tube j b (b/48) ∩ (thickening s (F.boundaryMap '' rim i j) ∩
    cutWallCoordinates F i ν hs tube j b ⁻¹' ((univ : Set ℝ) ×ˢ Ioo (-b/12) (b/32)))

include H in
theorem isOpen_contactBand (j : Bool) : IsOpen (contactBand F i ν hs tube j s b) :=
  (isOpen_cutSlabRegion_of_le F i ν hs tube H j (by linarith [H.hb] : b/48 ≤ b/32)).inter
    ((cut_coords_smooth F i ν hs tube H j).continuousOn.isOpen_inter_preimage isOpen_thickening
      (isOpen_univ.prod isOpen_Ioo))

/-! ### The setup at one face -/

/-- The data at the face of cut `j`: a parametrization of the rounded
middle with the two flat faces at opposite caps about `q`, a global
extension, and the middle seam profile in a cut collar of width `b/32`. -/
structure FaceSetup (j : Bool) (b c : ℝ) (Dm : SmoothDiskEmbedding (m+1))
    (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (q : RoundBall.Boundary (m+1)) (a : ℝ) : Prop where
  agree : EqOn Ψ Dm.ambientMap (closedBall 0 1)
  pos : 0 < a
  lt : a < 1
  face : Dm.boundaryMap '' {n : RoundBall.Boundary (m+1) | a ≤ ⟪q.val,n.val⟫_ℝ} =
    cutFace F i ν hs tube j b c
  other : Dm.boundaryMap '' {n : RoundBall.Boundary (m+1) | ⟪q.val,n.val⟫_ℝ ≤ -a} =
    cutFace F i ν hs tube (!j) b c
  sub : Dm.image ⊆ roundedTubeBody F i ν hs tube b c
  small : c ≤ 1/128
  profile : ∃ (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1))
    (Sh : Set (Ambient (m+1))), CutCollar F i ν hs tube j b c (b/32) R Φ ∧
      SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image Sh

namespace FaceSetup
variable {j : Bool} {Dm : SmoothDiskEmbedding (m+1)} {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
  {q : RoundBall.Boundary (m+1)} {a : ℝ} (S : FaceSetup F i ν hs tube j b c Dm Ψ q a)
local notation "U" => seamTop F outN outTube b
local notation "W" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "σ" => sphereChart Ψ q
include H S

theorem middle_iff {x : Ambient (m+1)} (hx : x ∈ cutSlabRegion F i ν hs tube j b (b/32)) :
    x ∈ Dm.image ↔ smoothMax (c*b) (U x + b/16) (W x) ≤ 0 := by
  obtain ⟨R,Φ,Sh,C,P⟩ := S.profile
  exact slab_middle_iff F i ν hs tube H j C P le_rfl S.sub hx

theorem chart_mem_image (y : E) : σ y ∈ Dm.image := by
  rw [sphereChart_eq S.agree]
  exact ⟨RoundBall.boundaryInclusion (m+1) _,rfl⟩

theorem chart_mem_frontier (y : E) : σ y ∈ frontier Dm.image := by
  rw [sphereChart_eq S.agree,← Dm.boundaryMap_range_eq_frontier]
  exact mem_range_self _

/-- At every chart point in the slab the rounding function vanishes. -/
theorem chart_zero {y : E} (hy : σ y ∈ cutSlabRegion F i ν hs tube j b (b/32)) :
    smoothMax (c*b) (U (σ y) + b/16) (W (σ y)) = 0 := by
  obtain ⟨R,Φ,Sh,C,P⟩ := S.profile
  exact slab_frontier_zero F i ν hs tube H j C P le_rfl S.sub Dm.isCompact_image.isClosed hy
    (S.chart_mem_frontier F i ν hs tube H y)

/-- The closed chart ball of the cap radius is the flat face. -/
theorem chart_face_iff (y : E) :
    y ∈ closedBall (0:E) (BridgeSpine.TubeFaces.capRadius a) ↔
      σ y ∈ cutFace F i ν hs tube j b c :=
  sphereChart_mem_iff S.agree (by linarith [S.pos]) S.lt S.face y

/-- A chart point in the slab at diagonal level at least `c·b` is on the
flat face. -/
theorem chart_flat {y : E} (hy : σ y ∈ cutSlabRegion F i ν hs tube j b (b/32))
    (level : c*b ≤ U (σ y) + b/16 - W (σ y)) :
    y ∈ closedBall (0:E) (BridgeSpine.TubeFaces.capRadius a) := by
  have zero := S.chart_zero F i ν hs tube H hy
  obtain ⟨flat,wall⟩ := profile_flat (mul_pos H.hc0 H.hb) zero level
  exact (S.chart_face_iff F i ν hs tube H y).mpr
    (slab_flat_mem_face F i ν hs tube H j le_rfl hy flat wall)

/-- The chart points in the slab are in a bounded chart ball. -/
theorem chart_bounded {y : E} (hy : σ y ∈ cutSlabRegion F i ν hs tube j b (b/32)) :
    y ∈ closedBall (0:E) (BridgeSpine.TubeFaces.capRadius (-a)) := by
  have hb := H.hb
  have pos := S.pos
  have lt := S.lt
  by_cases h : -a ≤ ⟪q.val,((chartAt E q).symm y).val⟫_ℝ
  · obtain ⟨y',hy',eq⟩ := sphereChart_surj_of_inner (Ψ := Ψ) S.agree (by linarith) (by linarith) h
    have same : y' = y := sphereChart_injective (eq.trans (sphereChart_eq S.agree y).symm)
    rw [← same]
    exact hy'
  · have inOther : σ y ∈ cutFace F i ν hs tube (!j) b c := by
      rw [← S.other,sphereChart_eq S.agree]
      exact mem_image_of_mem _ (le_of_not_ge h)
    have slabOther := (face_mem_slab F i ν hs tube H (!j) (by positivity : (0:ℝ) < b/32)
      inOther (S.sub (S.chart_mem_image F i ν hs tube H y))).1
    have eq := slab_cap_unique F i ν hs tube H le_rfl le_rfl hy slabOther
    cases j <;> simp at eq

/-- On the chart sphere of the cap radius the wall function is `-(c·b)`. -/
theorem sphere_wall {y : E} (hy : y ∈ sphere (0:E) (BridgeSpine.TubeFaces.capRadius a)) :
    σ y ∈ cutSlabRegion F i ν hs tube j b (b/48) ∧ U (σ y) + b/16 = 0 ∧ W (σ y) = -(c*b) := by
  have hb := H.hb
  have eps := mul_pos H.hc0 hb
  have rpos := BridgeSpine.TubeFaces.capRadius_pos (by linarith [S.pos] : (-1:ℝ) < a) S.lt
  have onFace := (S.chart_face_iff F i ν hs tube H y).mp (sphere_subset_closedBall hy)
  have hT := S.sub (S.chart_mem_image F i ν hs tube H y)
  obtain ⟨slab,flat,wall⟩ := face_mem_slab F i ν hs tube H j (by positivity : (0:ℝ) < b/48)
    onFace hT
  refine ⟨slab,flat,?_⟩
  by_contra ne
  have deep : W (σ y) < -(c*b) := lt_of_le_of_ne wall ne
  let Q : Set (ℝ × ℝ) := {p | c*b < p.1 - p.2 ∧ p.2 < -(c*b)}
  have openQ : IsOpen Q :=
    (isOpen_lt continuous_const (continuous_fst.sub continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)
  have openO := (continuousOn_slab F i ν hs tube H j (le_refl (b/32))).isOpen_inter_preimage
    (isOpen_cutSlabRegion_of_le F i ν hs tube H j le_rfl) openQ
  have openN := openO.preimage (contDiff_sphereChart (Ψ := Ψ) (q := q)).continuous
  have mem : y ∈ σ ⁻¹' (cutSlabRegion F i ν hs tube j b (b/32) ∩
      (fun x => (U x + b/16,W x)) ⁻¹' Q) :=
    ⟨slab_mono F i ν hs tube j (by linarith) slab,by
      change c*b < U (σ y) + b/16 - W (σ y) ∧ W (σ y) < -(c*b)
      exact ⟨by linarith,deep⟩⟩
  have inner : y ∈ interior (closedBall (0:E) (BridgeSpine.TubeFaces.capRadius a)) :=
    interior_maximal (fun y' hy' =>
      S.chart_flat F i ν hs tube H hy'.1 (le_of_lt (show c*b < U (σ y') + b/16 - W (σ y') from
        hy'.2.1))) openN mem
  rw [interior_closedBall _ rpos.ne',mem_ball_zero_iff] at inner
  rw [mem_sphere_zero_iff_norm] at hy
  linarith

/-- The chart sphere of the cap radius is in the band. -/
theorem sphere_mem_band {y : E} (hy : y ∈ sphere (0:E) (BridgeSpine.TubeFaces.capRadius a)) :
    σ y ∈ contactBand F i ν hs tube j s b := by
  have hb := H.hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right S.small hb.le]
  have eps := mul_pos H.hc0 hb
  obtain ⟨slab,-,wall⟩ := S.sphere_wall F i ν hs tube H hy
  have sm := slab_submersion F i ν hs tube H j slab
    (by rw [wall]; exact ⟨by linarith,by linarith⟩)
  exact ⟨slab,sm.1,trivial,by
    change W (σ y) ∈ Ioo (-b/12) (b/32)
    rw [wall]
    exact ⟨by linarith,by linarith⟩⟩

end FaceSetup

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_cap_unique,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.face_mem_slab,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slab_flat_mem_face,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isOpen_contactBand,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.chart_zero,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.chart_flat,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.chart_bounded,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.sphere_wall,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.sphere_mem_band] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.FaceSetup.sphere_mem_band
