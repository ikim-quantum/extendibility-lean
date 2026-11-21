import ExtendibilityPaper.SectionNine.MergingNativeContactDisk
import ExtendibilityPaper.SectionNine.MergingNativeBallChartGlue

/-!
# The contact of the rounded middle with the closed ends, in two round caps

The closed end `nativeTightEnd j` of the native material is the original
closed end together with all occurrences over the strip of height `c·b`
below cut `j` outside the interior of the rounded middle. It is contained
in `nativeCuspEnd j`.

* `native_tight_cover`: the rounded middle and the two tight ends cover the
  material. A tube point of the middle outside the rounded middle is within
  `c·b` below its cut.
* `tight_contact_subset`: every point of the contact of the rounded middle
  with a tight end is a tube occurrence of a boundary point of the middle
  in the slab of the cut with `-(c·b) ≤ t - V`. The whole contact is
  included: the flat face, the rounded rim and the wall down to `c·b` below
  the cut.
* `NativeContactChart`, `nativeContactChart_of`: for a parametrization
  `Dm'` of the rounded middle whose two caps contain the boundary points of
  the slabs with `-b/96 < t - V`, and a global extension `Ψ'`, the ball
  chart `ballChart Q Ψ'` maps the middle onto the closed unit ball and
  every contact point into the closed unit disk of the polar collar of its
  cap. This is the hypothesis `cut` of `glue_ball_middle`. The margin
  between the contact level `-(c·b) ≥ -b/128` and the cap level `-b/96` is
  recorded in `margin` and `contact_level`.
* `exists_native_contact_chart`: such `Dm'` and `Ψ'` exist for the rounded
  pieces of `exists_native_ball_chart`.
* `NativeContactChart.glue`: `glue_ball_middle` on the native material with
  the hypotheses on the middle, the cover and `cut` discharged. The end
  charts with `transition`, `endOff`, `sepA` remain hypotheses there: this
  last statement is a reduction, not a construction.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding (m+1))
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "ends" => raisedEndCaps F i ν hs tube b

/-- The part of the normal tube over cap `j` within `γ·β` below the cut,
outside the interior of `Dm`. -/
def tightStrip (j : Bool) (β γ : ℝ) (Dm : Set (Ambient (m+1))) : Set (Ambient (m+1)) :=
  ray '' (cap i j ×ˢ Icc (7*β/16 - γ*β) (7*β/16)) \ interior Dm

theorem isClosed_tightStrip (j : Bool) (β γ : ℝ) (Dm : Set (Ambient (m+1))) :
    IsClosed (tightStrip F i ν hs tube j β γ Dm) := by
  have ct : Continuous ray := (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
    (continuous_snd.smul ((outN).map.contMDiff.continuous.comp continuous_fst))
  have closedCap : IsClosed (cap i j) := by
    cases j <;> first | exact isClosed_le (continuous_boundary_coordinate i) continuous_const
                      | exact isClosed_le continuous_const (continuous_boundary_coordinate i)
  exact ((closedCap.isCompact.prod isCompact_Icc).image ct).isClosed.sdiff isOpen_interior

include H in
theorem tightStrip_subset_lowStrip (j : Bool) (Dm : Set (Ambient (m+1))) :
    tightStrip F i ν hs tube j b c Dm ⊆ lowStrip F i ν hs tube j b c Dm := by
  have eps := mul_pos H.hc0 H.hb
  rintro x ⟨⟨⟨q,n⟩,⟨hq,hn⟩,eq⟩,out⟩
  exact ⟨⟨(q,n),⟨hq,⟨by linarith [hn.1],hn.2⟩⟩,eq⟩,out⟩

include H in
/-- A tube point over a cap within `b/64` below its cut is in the slab of
the cut. Its height from the cut is the height over the cut level. -/
theorem strip_mem_slab (j : Bool) {q : Boundary (m+1)} (hq : q ∈ cap i j) {n : ℝ}
    (lo : 7*b/16 - b/64 ≤ n) (hi : n ≤ 7*b/16)
    (hT : ray (q,n) ∈ roundedTubeBody F i ν hs tube b c) :
    ray (q,n) ∈ cutSlabRegion F i ν hs tube j b (b/32) ∧
      seamTop F outN outTube b (ray (q,n)) + b/16 = n - 7*b/16 := by
  have hb := H.hb
  have noRim : q ∈ rim i j → False := fun hr => by
    have out := not_mem_tube_of_rim F i ν hs tube H j hr (τ := n - 7*b/16)
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [show 7*b/16 + (n - 7*b/16) = n by ring] at out
    exact out hT
  have hoc : q ∈ cutOpenCap i j := by
    cases j
    · exact lt_of_le_of_ne hq (fun e => noRim e)
    · exact lt_of_le_of_ne hq (fun e => noRim e.symm)
  have hn : n ∈ Ioo (7*b/16 - b/32) (7*b/16 + b/32) := ⟨by linarith,by linarith⟩
  refine ⟨⟨(q,n),⟨hoc,hn⟩,rfl⟩,?_⟩
  rw [slab_height F i ν hs tube H le_rfl q hn]
  ring

variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)
set_option quotPrecheck false in
local notation "endPiece" => (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' ends))
set_option quotPrecheck false in
local notation "midPiece" => (Q.tubePoint '' (Subtype.val ⁻¹' centralCutRegion F i ν hs tube b))

/-- The closed end of the cover by the rounded middle with the strip of
height `c·b`. -/
def nativeTightEnd (Dm : Set (Ambient (m+1))) (j : Bool) : Set Q.Bridge :=
  (endPiece ∩ Q.phys ⁻¹' (O j).image) ∪ Q.phys ⁻¹' tightStrip F i ν hs tube j b c Dm

include H in
theorem nativeTightEnd_subset (Dm : Set (Ambient (m+1))) (j : Bool) :
    nativeTightEnd F i ν hs tube O I Q Dm j ⊆ nativeCuspEnd F i ν hs tube O I Q Dm j := by
  rintro p (hp|hp)
  · exact Or.inl hp
  · exact Or.inr (tightStrip_subset_lowStrip F i ν hs tube H j Dm hp)

section Cover
variable (hc : c ≤ 1/128) (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
variable (Dm : Set (Ambient (m+1)))
    (hm : MiddleRounding F i ν hs tube b c Dm)
    (profile : ∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
      CutCollar F i ν hs tube j b c (b/32) R Φ →
      ∃ Sh : Set (Ambient (m+1)), SeamProfile F i ν hs tube j b c (b/32) R Φ Dm Sh)
include H hc small image nested buf apart

theorem isClosed_nativeTightEnd (j : Bool) :
    IsClosed (nativeTightEnd F i ν hs tube O I Q Dm j) := by
  obtain ⟨pieces,-,-⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  exact (pieces j).1.union
    ((isClosed_tightStrip F i ν hs tube j b c Dm).preimage Q.continuous_phys)

include hm profile in
/-- **The rounded middle and the two tight ends cover the material.** -/
theorem native_tight_cover (p : Q.Bridge) :
    p ∈ nativeMiddle Q Dm ∨ ∃ j, p ∈ nativeTightEnd F i ν hs tube O I Q Dm j := by
  have hb := H.hb
  have eps := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  obtain ⟨-,-,cover⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  have all : p ∈ midPiece ∪ ((endPiece ∩ Q.phys ⁻¹' (O false).image) ∪
      (endPiece ∩ Q.phys ⁻¹' (O true).image)) := cover ▸ mem_univ p
  rcases all with ⟨t,ht,rfl⟩|hf|ht
  · by_cases kept : t.val ∈ Dm
    · exact Or.inl ⟨t,kept,rfl⟩
    · obtain ⟨q,n,j,hq,eq,lo,hi,-,-⟩ := hm.lost t.val ⟨⟨t.property,ht⟩,kept⟩
      have hT : ray (q,n) ∈ roundedTubeBody F i ν hs tube b c := by
        rw [eq]
        exact t.property
      obtain ⟨slab,height⟩ := strip_mem_slab F i ν hs tube H j hq (by linarith) hi hT
      obtain ⟨R,-,Φ,-,C⟩ := exists_fixed_cut_collar F i ν hs tube H j
      obtain ⟨Sh,Pr⟩ := profile j R Φ C
      have out : ray (q,n) ∉ Dm := by
        rw [eq]
        exact kept
      have low := lost_slab_height F i ν hs tube H j C Pr le_rfl (fun x hx => (hm.subset hx).1)
        slab hT out
      rw [height] at low
      exact Or.inr ⟨j,Or.inr ⟨⟨(q,n),⟨hq,⟨by linarith,hi⟩⟩,eq⟩,
        fun hint => kept (interior_subset hint)⟩⟩
  · exact Or.inr ⟨false,Or.inl hf⟩
  · exact Or.inr ⟨true,Or.inl ht⟩

include hm profile in
/-- **The whole contact of the rounded middle with a tight end.** Every
contact point is a tube occurrence of a boundary point of the middle in the
slab of the cut, at diagonal level at least `-(c·b)`. -/
theorem tight_contact_subset (closed : IsClosed Dm) (j : Bool)
    (faceFrontier : cutFace F i ν hs tube j b c ⊆ frontier Dm) :
    nativeMiddle Q Dm ∩ nativeTightEnd F i ν hs tube O I Q Dm j ⊆
      Q.tubePoint '' (Subtype.val ⁻¹' (frontier Dm ∩
        (cutSlabRegion F i ν hs tube j b (b/32) ∩
          {x | -(c*b) ≤ seamTop F outN outTube b x + b/16 -
            seamWall F outN outTube (F.boundaryMap '' rim i j) b x}))) := by
  have hb := H.hb
  have eps := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  obtain ⟨pieces,-,-⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  obtain ⟨R,-,Φ,-,C⟩ := exists_fixed_cut_collar F i ν hs tube H j
  obtain ⟨Sh,Pr⟩ := profile j R Φ C
  have sub : Dm ⊆ roundedTubeBody F i ν hs tube b c := fun x hx => (hm.subset hx).1
  rintro _ ⟨⟨u,hu,rfl⟩,(hend|hstrip)⟩
  · have both : Q.tubePoint u ∈ midPiece ∩ (endPiece ∩ Q.phys ⁻¹' (O j).image) :=
      ⟨⟨u,(hm.subset hu).2,rfl⟩,hend⟩
    rw [(pieces j).2.2] at both
    obtain ⟨w,hw,eq⟩ := both
    have same : w = u := Q.tubePoint_injective eq
    rw [same] at hw
    have disk : u.val ∈ (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) ∩ T := by
      rw [tube_cut_eq_disk F i ν hs tube H j]
      exact hw
    obtain ⟨⟨q,hq,eq'⟩,-⟩ := disk
    have eq'' : ray (q,7*b/16) = u.val := eq'
    have hT : ray (q,7*b/16) ∈ roundedTubeBody F i ν hs tube b c := by
      rw [eq'']
      exact u.property
    obtain ⟨slab,height⟩ := strip_mem_slab F i ν hs tube H j hq (by linarith) le_rfl hT
    rw [eq''] at slab height
    have zero := (slab_middle_iff F i ν hs tube H j C Pr le_rfl sub slab).mp hu
    have flat : seamTop F outN outTube b u.val + b/16 = 0 := by
      rw [height]
      ring
    rw [flat] at zero
    have wall := profile_cut eps zero
    have onFace := slab_flat_mem_face F i ν hs tube H j le_rfl slab flat wall
    exact ⟨u,⟨faceFrontier onFace,slab,by
      change -(c*b) ≤ seamTop F outN outTube b u.val + b/16 -
        seamWall F outN outTube (F.boundaryMap '' rim i j) b u.val
      linarith⟩,rfl⟩
  · obtain ⟨⟨⟨q,n⟩,⟨hq,hn⟩,eq⟩,out⟩ := hstrip
    have eq'' : ray (q,n) = u.val := eq
    have hT : ray (q,n) ∈ roundedTubeBody F i ν hs tube b c := by
      rw [eq'']
      exact u.property
    obtain ⟨slab,height⟩ := strip_mem_slab F i ν hs tube H j hq (by linarith [hn.1]) hn.2 hT
    rw [eq''] at slab height
    have fr : u.val ∈ frontier Dm := by
      rw [closed.frontier_eq]
      exact ⟨hu,out⟩
    have neg := (slab_tube_iff F i ν hs tube H j le_rfl slab).mp u.property
    exact ⟨u,⟨fr,slab,by
      change -(c*b) ≤ seamTop F outN outTube b u.val + b/16 -
        seamWall F outN outTube (F.boundaryMap '' rim i j) b u.val
      rw [height]
      linarith [hn.1]⟩,rfl⟩

end Cover

/-! ### The ball chart with the contact in two caps -/

/-- The ball chart of a parametrization `Dm'` of the rounded middle whose
two opposite caps of height `a` about `pole₀` contain the whole contact
with the tight ends. -/
structure NativeContactChart (Dm' : SmoothDiskEmbedding (m+1)) (pole₀ : Sph) (a : ℝ)
    {ρ' : ℝ} (hρ' : 0 < ρ') (Ψ' : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) : Prop where
  agree : EqOn Ψ' Dm'.ambientMap (closedBall 0 1)
  closed_middle : IsClosed (nativeMiddle Q Dm'.image)
  closed_end : ∀ j, IsClosed (nativeTightEnd F i ν hs tube O I Q Dm'.image j)
  cover : ∀ p, p ∈ nativeMiddle Q Dm'.image ∨
    ∃ j, p ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j
  apart : Disjoint (nativeTightEnd F i ν hs tube O I Q Dm'.image false)
    (nativeTightEnd F i ν hs tube O I Q Dm'.image true)
  injOn_middle : InjOn (ballChart Q Ψ') (nativeMiddle Q Dm'.image)
  injOn_end : ∀ j, InjOn (ballChart Q Ψ') (nativeTightEnd F i ν hs tube O I Q Dm'.image j)
  ball : ballChart Q Ψ' '' nativeMiddle Q Dm'.image = closedBall (0 : Ambient (m+1)) 1
  /-- The whole contact with end `j` is in the closed unit disk of the
  polar collar of cap `j`. -/
  cut : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩ nativeMiddle Q Dm'.image,
    ∃ y ∈ closedBall (0 : Ambient m) 1, ballChart Q Ψ' x =
      BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ' (0,y)
  /-- The caps are over their cuts. -/
  cap_slab : ∀ j, Dm'.boundaryMap ''
    {n : Sph | a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ} ⊆
      cutSlabRegion F i ν hs tube j b (b/32)
  /-- Each cap contains the boundary of the middle in its slab above the
  diagonal level `-b/96`. -/
  margin : ∀ j, frontier Dm'.image ∩ (cutSlabRegion F i ν hs tube j b (b/32) ∩
    {x | -b/96 < seamTop F outN outTube b x + b/16 -
      seamWall F outN outTube (F.boundaryMap '' rim i j) b x}) ⊆
    Dm'.boundaryMap '' {n : Sph | a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ}
  /-- The contact is at diagonal level at least `-(c·b)`. -/
  contact_level : ∀ j,
    nativeMiddle Q Dm'.image ∩ nativeTightEnd F i ν hs tube O I Q Dm'.image j ⊆
      Q.tubePoint '' (Subtype.val ⁻¹' (frontier Dm'.image ∩
        (cutSlabRegion F i ν hs tube j b (b/32) ∩
          {x | -(c*b) ≤ seamTop F outN outTube b x + b/16 -
            seamWall F outN outTube (F.boundaryMap '' rim i j) b x})))

include H in
/-- **The ball chart with the whole contact in two caps**, from a
parametrization with the cap property of `exists_contact_caps`. -/
theorem nativeContactChart_of (hc : c ≤ 1/128) (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    {Dm' : SmoothDiskEmbedding (m+1)} (hm : MiddleRounding F i ν hs tube b c Dm'.image)
    (profile : ∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
      CutCollar F i ν hs tube j b c (b/32) R Φ →
      ∃ Sh : Set (Ambient (m+1)), SeamProfile F i ν hs tube j b c (b/32) R Φ Dm'.image Sh)
    (faceFrontier : ∀ j, cutFace F i ν hs tube j b c ⊆ frontier Dm'.image)
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph)
    (caps : ∀ j, Dm'.boundaryMap ''
          {n : Sph | a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ} ⊆
          cutSlabRegion F i ν hs tube j b (b/32) ∧
        frontier Dm'.image ∩ (cutSlabRegion F i ν hs tube j b (b/32) ∩
          {x | -b/96 < seamTop F outN outTube b x + b/16 -
            seamWall F outN outTube (F.boundaryMap '' rim i j) b x}) ⊆
          Dm'.boundaryMap ''
            {n : Sph | a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ})
    {Ψ' : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
    (agree : EqOn Ψ' Dm'.ambientMap (closedBall 0 1)) :
    NativeContactChart F i ν hs tube O I Q Dm' pole₀ a
      (BridgeSpine.TubeFaces.capRadius_pos (by linarith : (-1:ℝ) < a) ha₁) Ψ' := by
  have hb := H.hb
  have lo : (-1:ℝ) < a := by linarith
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have sub : Dm'.image ⊆ T := fun x hx => (hm.subset hx).1
  have contact := fun j => tight_contact_subset F i ν hs tube H O I Q hc hρ small image nested
    buf apart Dm'.image hm profile Dm'.isCompact_image.isClosed j (faceFrontier j)
  have physInj := phys_injOn_nativeCuspEnd F i ν hs tube H O I Q hc hρ small image nested buf
    apart Dm'.image
  have cuspApart := nativeCuspEnd_disjoint F i ν hs tube H O I Q hc hρ small image nested buf
    apart Dm'.image
  exact
    { agree := agree
      closed_middle := isClosed_nativeMiddle Dm'.isCompact_image.isClosed
      closed_end := isClosed_nativeTightEnd F i ν hs tube H O I Q hc hρ small image nested buf
        apart Dm'.image
      cover := native_tight_cover F i ν hs tube H O I Q hc hρ small image nested buf apart
        Dm'.image hm profile
      apart := cuspApart.mono (nativeTightEnd_subset F i ν hs tube H O I Q Dm'.image false)
        (nativeTightEnd_subset F i ν hs tube H O I Q Dm'.image true)
      injOn_middle := ballChart_injOn_tube.mono (nativeMiddle_subset_range Dm'.image)
      injOn_end := fun j p hp p' hp' eq =>
        physInj j (nativeTightEnd_subset F i ν hs tube H O I Q Dm'.image j hp)
          (nativeTightEnd_subset F i ν hs tube H O I Q Dm'.image j hp') (Ψ'.symm.injective eq)
      ball := ballChart_image_middle agree sub
      cut := by
        intro j x hx
        obtain ⟨u,⟨fr,slab,level⟩,rfl⟩ := contact j ⟨hx.2,hx.1⟩
        have level' : -b/96 < seamTop F outN outTube b u.val + b/16 -
            seamWall F outN outTube (F.boundaryMap '' rim i j) b u.val := by
          have : -(c*b) ≤ seamTop F outN outTube b u.val + b/16 -
            seamWall F outN outTube (F.boundaryMap '' rim i j) b u.val := level
          linarith
        obtain ⟨n,hn,eq⟩ := (caps j).2 ⟨fr,slab,level'⟩
        have hn' : n ∈ BridgeSpine.TubeFaces.stdCap (BridgeSpine.TubeFaces.facePole pole₀ j) a ''
            closedBall 0 1 := by
          rw [BridgeSpine.TubeFaces.stdCap_image _ lo ha₁]
          exact hn
        obtain ⟨y,hy,rfl⟩ := hn'
        refine ⟨y,hy,?_⟩
        change Ψ'.symm u.val = _
        rw [← eq,← diffeo_boundary agree,Ψ'.symm_apply_apply,polarCollar_zero]
        rfl
      cap_slab := fun j => (caps j).1
      margin := fun j => (caps j).2
      contact_level := contact }

include H in
/-- **The whole contact of the rounded middle of the merging bridge is in
two round caps of one ball chart.** For the rounded pieces of
`exists_native_ball_chart` there are a parametrization `Dm'` of the same
rounded middle and a global extension `Ψ'` with `NativeContactChart`. -/
theorem exists_native_contact_chart (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (shellBuf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph) :
    ∃ (Dm : SmoothDiskEmbedding (m+1)) (D : Bool → SmoothDiskEmbedding (m+1))
      (ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
      (Dm' : SmoothDiskEmbedding (m+1)) (Ψ' : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)),
      MiddleRounding F i ν hs tube b c Dm.image ∧
      (∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) ∧
      (∀ j, ContactCollar F i ν hs tube j b c (ch j)) ∧
      (∃ S : BridgeSpine.CapHandle.StandardAttachment O D ch, S.Round) ∧
      NativeEndShells F i ν hs tube O I Q D Dm.image ch ∧
      Dm'.image = Dm.image ∧
      NativeContactChart F i ν hs tube O I Q Dm' pole₀ a
        (BridgeSpine.TubeFaces.capRadius_pos (by linarith : (-1:ℝ) < a) ha₁) Ψ' := by
  have hb := H.hb
  obtain ⟨Dm,D,ch,Ψ,MR,first,second,hR,-,-,hch,-,P32,round,native,-⟩ :=
    exists_native_ball_chart F i ν hs tube H O I Q hb8 hc hρ small buf shellBuf apart image
      front ha ha₁ pole₀
  have nestedI : ∀ j, (I j).image ⊆ (O j).image := fun j =>
    (self_subset_thickening hb _).trans (shellBuf j)
  have profile : ∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
      CutCollar F i ν hs tube j b c (b/32) R Φ →
      ∃ Sh : Set (Ambient (m+1)), SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image Sh :=
    fun j R Φ C => ⟨_,P32 j R Φ C⟩
  obtain ⟨Dm',same,caps⟩ := exists_contact_caps F i ν hs tube H hc
    (fun x hx => (MR.subset hx).1) ha ha₁ pole₀ first second profile
  obtain ⟨Ψ',agree⟩ := BridgeMarkedDiskAmbient.exists_ambient_extension Dm'
  have faceFrontier : ∀ j, cutFace F i ν hs tube j b c ⊆ frontier Dm.image := by
    intro j x hx
    rw [← Dm.boundaryMap_range_eq_frontier]
    cases j
    · rw [← first] at hx
      obtain ⟨n,-,rfl⟩ := hx
      exact mem_range_self n
    · rw [← second] at hx
      obtain ⟨n,-,rfl⟩ := hx
      exact mem_range_self n
  have chart := nativeContactChart_of F i ν hs tube H O I Q hc hρ small buf nestedI apart image
    (Dm' := Dm') (by rw [same]; exact MR) (by rw [same]; exact profile)
    (by rw [same]; exact faceFrontier) ha ha₁ pole₀ (by rw [same]; exact caps) agree
  exact ⟨Dm,D,ch,Dm',Ψ',MR,hR,hch,round,native,same,chart⟩

/-- **The gluing theorem for a ball middle on the native merging material
with `cut` discharged.** The end charts with their transitions, `endOff`
and `sepA` are hypotheses. -/
theorem NativeContactChart.glue {Dm' : SmoothDiskEmbedding (m+1)} {pole₀ : Sph} {a : ℝ}
    {ρ' : ℝ} {hρ' : 0 < ρ'} {Ψ' : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
    (B : NativeContactChart F i ν hs tube O I Q Dm' pole₀ a hρ' Ψ')
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) {e : Bool → Q.Bridge → V}
    (ia : ∀ j, InjOn (e j) (nativeTightEnd F i ν hs tube O I Q Dm'.image j))
    {N : Bool → Set P} (hN : ∀ j, IsOpen (N j))
    (hFN : ∀ j, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N j)
    (hNs : ∀ j, ∀ p ∈ N j, -1 < p.1)
    (sepN : Disjoint
      (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ false) ρ' hρ' ''
        N false)
      (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ true) ρ' hρ' ''
        N true))
    {U : Bool → Set P} (hU : ∀ j, IsOpen (U j))
    (hFU : ∀ j, ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U j)
    {C : Bool → P → P} (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (U j))
    (hfix : ∀ j, ∀ x : E, ((0:ℝ),x) ∈ U j → C j (0,x) = (0,x))
    (hpos : ∀ j, ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ (C j) (0,x) (1,0)).1)
    (transition : ∀ j,
      ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j ∩ nativeMiddle Q Dm'.image,
      ∀ᶠ y in 𝓝 x, e j y =
        BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ'
          (C j ((BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ'
            hρ').symm (ballChart Q Ψ' y))))
    (endOff : ∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      x ∉ nativeMiddle Q Dm'.image → 1 < ‖e j x‖)
    (sepA : Disjoint (e false '' nativeTightEnd F i ν hs tube O I Q Dm'.image false)
      (e true '' nativeTightEnd F i ν hs tube O I Q Dm'.image true)) :
    letI := A.chartedSpace
    (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ (e j) x) →
    (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j,
      Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) (e j) x)) →
    ∃ g : Q.Bridge → V, ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) g x)) ∧
      (∀ j, ∀ x ∈ nativeTightEnd F i ν hs tube O I Q Dm'.image j, g x = e j x) ∧
      range g = e false '' nativeTightEnd F i ν hs tube O I Q Dm'.image false ∪
        closedBall (0:V) 1 ∪ e true '' nativeTightEnd F i ν hs tube O I Q Dm'.image true := by
  let := A.chartedSpace
  intro sa ra
  obtain ⟨g,sg,inj,reg,onA,-,rng⟩ := BridgeSpine.DiskTube.glue_ball_middle
    (A := fun j => nativeTightEnd F i ν hs tube O I Q Dm'.image j)
    (b := ballChart Q Ψ') (a := e) B.closed_middle B.closed_end B.cover B.apart
    (fun x _ => (contMDiff_ballChart A) x) sa
    (fun x _ => ballChart_regular A x) ra B.injOn_middle ia B.ball
    (fun j => BridgeSpine.TubeFaces.facePole pole₀ j) (ρ := fun _ => ρ') (fun _ => hρ')
    hN hFN hNs sepN B.cut hU hFU hC hfix hpos transition endOff sepA
  exact ⟨g,sg,inj,reg,onA,rng⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isClosed_nativeTightEnd,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_tight_cover,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.tight_contact_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeContactChart_of,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_contact_chart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.NativeContactChart.glue] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_contact_chart
