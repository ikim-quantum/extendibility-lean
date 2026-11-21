import ExtendibilityPaper.SectionNine.MergingNativeEndShellCollar
import ExtendibilityPaper.SectionNine.MergingNativeBallChartNormal
import ExtendibilityPaper.SectionNine.BridgeDiskTubeCoordinateBall
import ExtendibilityPaper.SectionNine.BridgeMarkedDiskAmbient

/-!
# The round ball chart of the rounded middle on the native merging material

The rounded middle disk `Dm` of the merging tube has a global ambient
extension `Ψ` (`BridgeMarkedDiskAmbient.exists_ambient_extension`). The
*ball chart* of the native material `Q.Bridge` is `Ψ.symm ∘ Q.phys`. It is
one physical coordinate used on every sheet.

This file verifies, for the actual material, the hypotheses of
`BridgeSpine.DiskTube.glue_ball_middle` which concern the middle piece and
the closed cover, and the comparison of the ball chart with the contact
collar coordinate of each end.

Middle piece `T = nativeMiddle Q Dm.image`, chart `b = ballChart Q Ψ`:

* `contMDiff_ballChart`, `ballChart_regular`: `b` is smooth with injective
  differential on the whole material, in every native atlas (`sb`, `rb`);
* `isClosed_nativeMiddle`, `ballChart_injOn_tube` (`closedT`, `ib`);
* `ballChart_image_middle`: `b '' T = closedBall 0 1` (`ball`);
* `ballChart_image_face`: the lifted flat face of each cut is, point for
  point, the closed unit disk of the zero section of the polar collar of
  the ball about its pole.

Closed ends `A j = nativeCuspEnd j`: the original closed end together with
all occurrences over the strip below the cut which is not in the interior
of `Dm`:

* `isClosed_nativeCuspEnd`, `native_ball_cover`, `nativeCuspEnd_disjoint`
  (`closedA`, `cover`, `apart`);
* `phys_injOn_nativeCuspEnd`: the physical map, hence the ball chart, is
  injective on each closed end;
* `face_subset_contact`, `contact_subset`: the contact `T ∩ A j` contains
  the lifted flat face and consists of tube occurrences of points of `Dm`
  over the cap at heights in `[7b/16 - 2cb, 7b/16]`.

Transition at a face (`ContactCollar.ball_transition`): the map
`faceTransition Ψ χ ch = ch.symm ∘ Ψ ∘ χ` from the polar collar coordinates
`χ` of the ball to the contact collar coordinates `ch` is smooth near the
closed unit disk of the zero section, maps that disk bijectively onto
itself with `ch (C (0,y)) = Dm.boundaryMap (chart.symm (ρ • y))`, sends,
over the closed disk, the ball side exactly to the nonpositive side, and at
every point of the closed disk its differential keeps the zero section and
has positive normal derivative. `contactCoord_eq_faceTransition` is the
identity `contactCoord = C ∘ χ.symm ∘ b` on the native material.

`NativeBallChart` collects these statements and
`exists_native_ball_chart` produces them for the same rounded pieces,
contact collar charts, standard attachment and `NativeEndShells` as
`exists_native_end_shells`.

Not proved here, and not assumed: the hypothesis `cut` of
`glue_ball_middle` for the whole contact `T ∩ A j`. Only the inclusions
`face_subset_contact` and `contact_subset` are proved, and the contact is
not shown to be the flat face. End charts `a j` on the closed ends with
`endOff` and `sepA` are not constructed. Hence no global injection of the
material is constructed.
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
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

/-! ### The ball chart -/

section BallChart
variable {T S K Wn Rg : Set (Ambient (m+1))} {r : ℝ} (Q : MaterialCollar.Overlap T S K Wn Rg r)
  (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1))

/-- The ball chart of the native material: the physical point read in the
global round coordinates of the middle disk. -/
def ballChart (p : Q.Bridge) : V := Ψ.symm (Q.phys p)

/-- The tube occurrences over a set of the tube. -/
def nativeMiddle (Dm : Set V) : Set Q.Bridge := Q.tubePoint '' (Subtype.val ⁻¹' Dm)

/-- The transition from polar collar coordinates of the ball to contact
collar coordinates. -/
def faceTransition (χ ch : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) : P → P := ch.symm ∘ Ψ ∘ χ

variable {Q Ψ}

theorem contMDiff_ballChart (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) :
    letI := A.chartedSpace
    ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,V) ∞ (ballChart Q Ψ) := by
  let := A.chartedSpace
  have ps : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ Q.phys := A.contMDiff_physical A.continuous_physical
  exact Ψ.symm.contMDiff.comp ps

theorem ballChart_regular (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys) (p : Q.Bridge) :
    letI := A.chartedSpace
    Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,V) (ballChart Q Ψ) p) := by
  let := A.chartedSpace
  have ps : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ Q.phys := A.contMDiff_physical A.continuous_physical
  exact BridgeSpine.DiskTube.regular_diffeo_comp Ψ.symm (ps p) (A.mfderiv_physical_injective A.continuous_physical p)

theorem isClosed_nativeMiddle {Dm : Set V} (hD : IsClosed Dm) : IsClosed (nativeMiddle Q Dm) := by
  have := Q.compactSpace_tube
  exact ((hD.preimage continuous_subtype_val).isCompact.image Q.continuous_tubePoint).isClosed

theorem nativeMiddle_subset_range (Dm : Set V) : nativeMiddle Q Dm ⊆ range Q.tubePoint :=
  image_subset_range _ _

/-- The ball chart is injective on the tube sheet. -/
theorem ballChart_injOn_tube : InjOn (ballChart Q Ψ) (range Q.tubePoint) :=
  fun _ hp _ hq eq => Q.phys_injOn_tube hp hq (Ψ.symm.injective eq)

theorem contactCoord_eq_faceTransition {χ ch : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))} {p : Q.Bridge}
    (hp : ballChart Q Ψ p ∈ χ.target) :
    contactCoord Q ch p = faceTransition Ψ χ ch (χ.symm (ballChart Q Ψ p)) := by
  change ch.symm (Q.phys p) = ch.symm (Ψ (χ (χ.symm (ballChart Q Ψ p))))
  rw [χ.right_inv hp]
  change ch.symm (Q.phys p) = ch.symm (Ψ (Ψ.symm (Q.phys p)))
  rw [Ψ.apply_symm_apply]

variable {Dm : SmoothDiskEmbedding (m+1)} (agree : EqOn Ψ Dm.ambientMap (closedBall 0 1))
include agree

theorem diffeo_boundary (n : Sph) : Ψ n.val = Dm.boundaryMap n := by
  rw [agree (sphere_subset_closedBall n.property)]
  exact Dm.ambientMap_coe (RoundBall.boundaryInclusion (m+1) n)

/-- **The ball chart maps the rounded middle onto the closed unit ball.** -/
theorem ballChart_image_middle (sub : Dm.image ⊆ T) :
    ballChart Q Ψ '' nativeMiddle Q Dm.image = closedBall (0:V) 1 := by
  have img : Ψ '' closedBall 0 1 = Dm.image := BridgeMarkedDiskAmbient.image_closedBall agree
  ext u
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have ht' : t.val ∈ Ψ '' closedBall 0 1 := by
      rw [img]
      exact ht
    obtain ⟨z,hz,eq⟩ := ht'
    change Ψ.symm t.val ∈ closedBall (0:V) 1
    rw [← eq,Ψ.symm_apply_apply]
    exact hz
  · intro hu
    have mem : Ψ u ∈ Dm.image := img ▸ mem_image_of_mem Ψ hu
    exact ⟨Q.tubePoint ⟨Ψ u,sub mem⟩,⟨⟨Ψ u,sub mem⟩,mem,rfl⟩,Ψ.symm_apply_apply u⟩

omit agree in
theorem polarCollar_zero (q : Sph) {ρ : ℝ} (hρ : 0 < ρ) (y : E) :
    BridgeSpine.TubeFaces.polarCollar q ρ hρ (0,y) = ((chartAt E q).symm (ρ • y)).val := by
  rw [BridgeSpine.TubeFaces.polarCollar_apply]
  simp

/-- **A face given as a chart cap is the closed unit disk of the zero
section of the polar collar, point for point.** -/
theorem ballChart_image_face (sub : Dm.image ⊆ T) (q : Sph) {ρ : ℝ} (hρ : 0 < ρ) {Fc : Set V}
    (hface : (fun y : E => Dm.boundaryMap ((chartAt E q).symm (ρ • y))) '' closedBall 0 1 = Fc) :
    ballChart Q Ψ '' nativeMiddle Q Fc =
      BridgeSpine.TubeFaces.polarCollar q ρ hρ '' (({0} : Set ℝ) ×ˢ closedBall (0:E) 1) := by
  ext u
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [← hface] at ht
    obtain ⟨y,hy,eq⟩ := ht
    refine ⟨(0,y),⟨rfl,hy⟩,?_⟩
    rw [polarCollar_zero]
    change _ = Ψ.symm t.val
    have eq' : Dm.boundaryMap ((chartAt E q).symm (ρ • y)) = t.val := eq
    rw [← eq',← diffeo_boundary agree,Ψ.symm_apply_apply]
  · rintro ⟨⟨s,y⟩,⟨hs0,hy⟩,rfl⟩
    obtain rfl : s = 0 := hs0
    have mem : Dm.boundaryMap ((chartAt E q).symm (ρ • y)) ∈ Fc := by
      rw [← hface]
      exact ⟨y,hy,rfl⟩
    have inD : Dm.boundaryMap ((chartAt E q).symm (ρ • y)) ∈ Dm.image :=
      ⟨RoundBall.boundaryInclusion (m+1) ((chartAt E q).symm (ρ • y)),rfl⟩
    refine ⟨Q.tubePoint ⟨_,sub inD⟩,⟨⟨_,sub inD⟩,mem,rfl⟩,?_⟩
    change Ψ.symm (Dm.boundaryMap ((chartAt E q).symm (ρ • y))) = _
    rw [← diffeo_boundary agree,Ψ.symm_apply_apply,polarCollar_zero]

end BallChart

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding (m+1))
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "ends" => raisedEndCaps F i ν hs tube b

/-- The part of the normal tube over cap `j` at heights in the strip of
height `2·γ·β` below the cut, outside the interior of `Dm`. -/
def lowStrip (j : Bool) (β γ : ℝ) (Dm : Set V) : Set V :=
  ray '' (cap i j ×ˢ Icc (7*β/16 - 2*(γ*β)) (7*β/16)) \ interior Dm

theorem isClosed_lowStrip (j : Bool) (β γ : ℝ) (Dm : Set V) :
    IsClosed (lowStrip F i ν hs tube j β γ Dm) := by
  have ct : Continuous ray := (F.boundaryMap.contMDiff.continuous.comp continuous_fst).add
    (continuous_snd.smul ((outN).map.contMDiff.continuous.comp continuous_fst))
  have closedCap : IsClosed (cap i j) := by
    cases j <;> first | exact isClosed_le (continuous_boundary_coordinate i) continuous_const
                      | exact isClosed_le continuous_const (continuous_boundary_coordinate i)
  exact ((closedCap.isCompact.prod isCompact_Icc).image ct).isClosed.sdiff isOpen_interior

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

/-- The closed end of the cover by the rounded middle: the original closed
end and all occurrences over the low strip. Along the rim it is cusped. -/
def nativeCuspEnd (Dm : Set V) (j : Bool) : Set Q.Bridge :=
  (endPiece ∩ Q.phys ⁻¹' (O j).image) ∪ Q.phys ⁻¹' lowStrip F i ν hs tube j b c Dm

/-! ### The closed cover -/

section Cover
variable (hc : c ≤ 1/128) (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
variable (Dm : Set (Ambient (m+1)))
include H hc small image nested buf apart

theorem isClosed_nativeCuspEnd (j : Bool) :
    IsClosed (nativeCuspEnd F i ν hs tube O I Q Dm j) := by
  obtain ⟨pieces,-,-⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  exact (pieces j).1.union ((isClosed_lowStrip F i ν hs tube j b c Dm).preimage Q.continuous_phys)

/-- The low strip of an end is in its outer disk. -/
theorem lowStrip_subset_outer (j : Bool) : lowStrip F i ν hs tube j b c Dm ⊆ (O j).image := by
  have hb := H.hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  rintro _ ⟨⟨⟨q,n⟩,⟨hq,hn⟩,rfl⟩,-⟩
  apply buf j
  apply mem_cthickening_of_dist_le _ (F.boundaryMap q) _ _
    (show F.boundaryMap q ∈ capImage F i j from ⟨q,hq,rfl⟩)
  exact (F.toImmersedRegion.normalTube_dist outN q n).trans_le
    (by rw [abs_of_pos (by linarith [hn.1])]; linarith [hn.2])

/-- The two closed ends are disjoint. -/
theorem nativeCuspEnd_disjoint :
    Disjoint (nativeCuspEnd F i ν hs tube O I Q Dm false)
      (nativeCuspEnd F i ν hs tube O I Q Dm true) := by
  have outer : ∀ j, ∀ p ∈ nativeCuspEnd F i ν hs tube O I Q Dm j, Q.phys p ∈ (O j).image := by
    rintro j p (hp|hp)
    · exact hp.2
    · exact lowStrip_subset_outer F i ν hs tube H O I hc hρ small image nested buf apart Dm j hp
  exact disjoint_left.mpr fun p hp hq =>
    disjoint_left.mp apart (outer false p hp) (outer true p hq)

/-- **The physical map is injective on each closed end.** -/
theorem phys_injOn_nativeCuspEnd (j : Bool) :
    InjOn Q.phys (nativeCuspEnd F i ν hs tube O I Q Dm j) := by
  have hb := H.hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have inj := cut_ends_injOn F i ν hs tube O I H hρ small image nested apart Q
  have strip : ∀ {p p' : Q.Bridge}, Q.phys p ∈ lowStrip F i ν hs tube j b c Dm →
      Q.phys p' = Q.phys p → p' = p := by
    intro p p' hp eq
    obtain ⟨⟨q,n⟩,⟨hq,hn⟩,e⟩ := hp.1
    have lo : 0 ≤ n := by linarith [hn.1]
    have hi : n < b/2 - b/32 := by linarith [hn.2]
    obtain ⟨⟨u,rfl⟩,-⟩ := fiber_over_low_cap F i ν hs tube O I H hρ small image nested apart Q
      hq lo hi e.symm
    obtain ⟨⟨u',rfl⟩,-⟩ := fiber_over_low_cap F i ν hs tube O I H hρ small image nested apart Q
      hq lo hi (eq.trans e.symm)
    exact congrArg Q.tubePoint (Subtype.ext eq)
  rintro p (hp|hp) p' (hp'|hp') eq
  · exact inj hp.1 hp'.1 eq
  · exact strip hp' eq
  · exact (strip hp eq.symm).symm
  · exact (strip hp eq.symm).symm

/-- **The rounded middle and the two closed ends cover the material.** -/
theorem native_ball_cover (hm : MiddleRounding F i ν hs tube b c Dm) (p : Q.Bridge) :
    p ∈ nativeMiddle Q Dm ∨ ∃ j, p ∈ nativeCuspEnd F i ν hs tube O I Q Dm j := by
  obtain ⟨-,-,cover⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  have all : p ∈ midPiece ∪ ((endPiece ∩ Q.phys ⁻¹' (O false).image) ∪
      (endPiece ∩ Q.phys ⁻¹' (O true).image)) := cover ▸ mem_univ p
  rcases all with ⟨t,ht,rfl⟩|hf|ht
  · by_cases kept : t.val ∈ Dm
    · exact Or.inl ⟨t,kept,rfl⟩
    · obtain ⟨q,n,j,hq,eq,lo,hi,-,-⟩ := hm.lost t.val ⟨⟨t.property,ht⟩,kept⟩
      exact Or.inr ⟨j,Or.inr ⟨⟨(q,n),⟨hq,⟨lo.le,hi⟩⟩,eq⟩,fun hint => kept (interior_subset hint)⟩⟩
  · exact Or.inr ⟨false,Or.inl hf⟩
  · exact Or.inr ⟨true,Or.inl ht⟩

/-- The contact of the rounded middle with a closed end consists of tube
occurrences of points of `Dm` over the cap in the low strip. -/
theorem contact_subset (hm : MiddleRounding F i ν hs tube b c Dm) (j : Bool) :
    nativeMiddle Q Dm ∩ nativeCuspEnd F i ν hs tube O I Q Dm j ⊆
      Q.tubePoint '' (Subtype.val ⁻¹'
        (Dm ∩ ray '' (cap i j ×ˢ Icc (7*b/16 - 2*(c*b)) (7*b/16)))) := by
  have pos := mul_pos H.hc0 H.hb
  obtain ⟨pieces,-,-⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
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
    exact ⟨u,⟨hu,(q,7*b/16),⟨hq,⟨by linarith,le_rfl⟩⟩,eq'⟩,rfl⟩
  · exact ⟨u,⟨hu,hstrip.1⟩,rfl⟩

/-- The lifted flat face is in the contact. -/
theorem face_subset_contact (j : Bool) (faceSub : cutFace F i ν hs tube j b c ⊆ Dm) :
    Q.tubePoint '' (Subtype.val ⁻¹' cutFace F i ν hs tube j b c) ⊆
      nativeMiddle Q Dm ∩ nativeCuspEnd F i ν hs tube O I Q Dm j := by
  obtain ⟨pieces,-,-⟩ := three_material_cut_pieces F i ν hs tube H O I buf apart Q
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨⟨u,faceSub hu,rfl⟩,Or.inl ?_⟩
  obtain ⟨q,hq,eq,-⟩ := (mem_cutFace_iff F i ν hs tube H j u.val).mp hu
  have disk : u.val ∈ attachingDisk F i ν hs tube j (7*b/8) (11/784) := by
    rw [← tube_cut_eq_disk F i ν hs tube H j]
    exact ⟨⟨q,hq,eq⟩,u.property⟩
  have both : Q.tubePoint u ∈ midPiece ∩ (endPiece ∩ Q.phys ⁻¹' (O j).image) := by
    rw [(pieces j).2.2]
    exact ⟨u,disk,rfl⟩
  exact both.2

end Cover

/-! ### The transition at a face -/

section Transition
variable {j : Bool} {ch : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))} (K : ContactCollar F i ν hs tube j b c ch)
  {Dm : SmoothDiskEmbedding (m+1)} {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)}
  (agree : EqOn Ψ Dm.ambientMap (closedBall 0 1))
include H K agree

/-- **The transition from the polar collar of the ball chart to the contact
collar chart.** It is smooth near the closed unit disk of the zero section,
maps that disk bijectively onto itself by the parametrizations of the face,
is sided over the closed disk, and has positive normal derivative on the
whole closed disk. -/
theorem ContactCollar.ball_transition (q : Sph) {ρ' : ℝ} (hρ' : 0 < ρ')
    (hface : (fun y : E => Dm.boundaryMap ((chartAt E q).symm (ρ' • y))) '' closedBall 0 1 =
      cutFace F i ν hs tube j b c)
    (germ : ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0:E) 1,
      (ch (t,x) ∈ Dm.image ↔ t ≤ 0)) :
    ∃ U : Set P, IsOpen U ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U ∧
      U ⊆ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ').source ∧
      ContDiffOn ℝ ∞ (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ') ch) U ∧
      BijOn (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ') ch)
        (({0} : Set ℝ) ×ˢ closedBall (0:E) 1) (({0} : Set ℝ) ×ˢ closedBall (0:E) 1) ∧
      (∀ y ∈ closedBall (0:E) 1, ch (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ') ch (0,y)) =
        Dm.boundaryMap ((chartAt E q).symm (ρ' • y))) ∧
      (∀ p ∈ U, (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ') ch p).2 ∈ closedBall (0:E) 1 →
        ((faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ') ch p).1 ≤ 0 ↔ p.1 ≤ 0)) ∧
      ∀ y ∈ closedBall (0:E) 1,
        (∀ w : E, (fderiv ℝ (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ') ch) (0,y) (0,w)).1 = 0) ∧
        0 < (fderiv ℝ (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ') ch) (0,y) (1,0)).1 := by
  have hb := H.hb
  have h0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,by linarith⟩
  let χ : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)) := BridgeSpine.TubeFaces.polarCollar q ρ' hρ'
  let C : P → P := faceTransition Ψ χ ch
  let G : P → P := χ.symm ∘ Ψ.symm ∘ ch
  have img : Ψ '' closedBall 0 1 = Dm.image := BridgeMarkedDiskAmbient.image_closedBall agree
  have src0 : ∀ x : E, ((0:ℝ),x) ∈ ch.source := fun x => by
    rw [K.source]
    exact ⟨h0,trivial⟩
  have χsrc : ∀ y : E, ((0:ℝ),y) ∈ χ.source := fun y =>
    ⟨show (-1:ℝ) < 0 by norm_num,mem_univ _⟩
  have capValue : ∀ y : E, Ψ (χ (0,y)) = Dm.boundaryMap ((chartAt E q).symm (ρ' • y)) := by
    intro y
    change Ψ (BridgeSpine.TubeFaces.polarCollar q ρ' hρ' (0,y)) = _
    rw [polarCollar_zero,diffeo_boundary agree]
  -- the two parametrizations of the face
  have capPoint : ∀ y ∈ closedBall (0:E) 1, ∃ x ∈ closedBall (0:E) 1, ch (0,x) = Ψ (χ (0,y)) := by
    intro y hy
    have mem : Ψ (χ (0,y)) ∈ ch '' (({0} : Set ℝ) ×ˢ closedBall (0:E) 1) := by
      rw [K.face,← hface,capValue y]
      exact ⟨y,hy,rfl⟩
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,e⟩ := mem
    obtain rfl : t = 0 := ht
    exact ⟨x,hx,e⟩
  have facePoint : ∀ x ∈ closedBall (0:E) 1, ∃ y ∈ closedBall (0:E) 1, Ψ (χ (0,y)) = ch (0,x) := by
    intro x hx
    have mem : ch (0,x) ∈ (fun y : E => Dm.boundaryMap ((chartAt E q).symm (ρ' • y))) ''
        closedBall 0 1 := by
      rw [hface,← K.face]
      exact ⟨(0,x),⟨rfl,hx⟩,rfl⟩
    obtain ⟨y,hy,e⟩ := mem
    exact ⟨y,hy,(capValue y).trans e⟩
  have valueC : ∀ {x y : E}, ch (0,x) = Ψ (χ (0,y)) → C (0,y) = (0,x) := by
    intro x y e
    change ch.symm (Ψ (χ (0,y))) = (0,x)
    rw [← e]
    exact ch.left_inv (src0 x)
  have valueG : ∀ {x y : E}, ch (0,x) = Ψ (χ (0,y)) → G (0,x) = (0,y) := by
    intro x y e
    change χ.symm (Ψ.symm (ch (0,x))) = (0,y)
    rw [e,Ψ.symm_apply_apply]
    exact χ.left_inv (χsrc y)
  have back : ∀ y ∈ closedBall (0:E) 1, ∃ x ∈ closedBall (0:E) 1,
      C (0,y) = (0,x) ∧ G (0,x) = (0,y) := by
    intro y hy
    obtain ⟨x,hx,e⟩ := capPoint y hy
    exact ⟨x,hx,valueC e,valueG e⟩
  have right : ∀ x ∈ closedBall (0:E) 1, ∃ y ∈ closedBall (0:E) 1,
      G (0,x) = (0,y) ∧ C (0,y) = (0,x) := by
    intro x hx
    obtain ⟨y,hy,e⟩ := facePoint x hx
    exact ⟨y,hy,valueG e.symm,valueC e.symm⟩
  -- the domain
  let U : Set P := χ.source ∩ (fun p => Ψ (χ p)) ⁻¹' ch.target
  have hU : IsOpen U :=
    χ.open_source.inter ((Ψ.continuous.comp (BridgeSpine.TubeFaces.contDiff_polarCollar q hρ').continuous).isOpen_preimage
      _ ch.open_target)
  have hFU : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    obtain rfl : t = 0 := ht
    obtain ⟨x,-,e⟩ := capPoint y hy
    refine ⟨χsrc y,?_⟩
    change Ψ (χ (0,y)) ∈ ch.target
    rw [← e]
    exact ch.map_source (src0 x)
  have hF0 : ∀ y ∈ closedBall (0:E) 1, ((0:ℝ),y) ∈ U := fun y hy => hFU ⟨rfl,hy⟩
  have hC : ContDiffOn ℝ ∞ C U :=
    K.smooth_symm.comp
      ((Ψ.contMDiff.contDiff.comp (BridgeSpine.TubeFaces.contDiff_polarCollar q hρ')).contDiffOn)
      (fun p hp => hp.2)
  have leftU : ∀ p ∈ U, G (C p) = p := by
    intro p hp
    change χ.symm (Ψ.symm (ch (ch.symm (Ψ (χ p))))) = p
    rw [ch.right_inv hp.2,Ψ.symm_apply_apply]
    exact χ.left_inv hp.1
  have dGx : ∀ x ∈ closedBall (0:E) 1, DifferentiableAt ℝ G (0,x) := by
    intro x hx
    obtain ⟨y,-,e⟩ := facePoint x hx
    have d1 : DifferentiableAt ℝ ch (0,x) :=
      (K.smooth.contDiffAt (ch.open_source.mem_nhds (src0 x))).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ Ψ.symm (ch (0,x)) :=
      (Ψ.symm.contMDiff.contDiff.differentiable (by simp)) _
    have tgt : Ψ.symm (ch (0,x)) ∈ χ.target := by
      rw [← e,Ψ.symm_apply_apply]
      exact χ.map_source (χsrc y)
    have d3 : DifferentiableAt ℝ χ.symm (Ψ.symm (ch (0,x))) :=
      ((BridgeSpine.TubeFaces.contDiffOn_polarCollar_symm q hρ').contDiffAt
        (χ.open_target.mem_nhds tgt)).differentiableAt (by simp)
    exact d3.comp (0,x) (d2.comp (0,x) d1)
  have dG : ∀ y ∈ closedBall (0:E) 1, DifferentiableAt ℝ G (C (0,y)) := by
    intro y hy
    obtain ⟨x,hx,e,-⟩ := back y hy
    rw [e]
    exact dGx x hx
  have contG : ContinuousOn (fun x : E => (G (0,x)).2) (closedBall 0 1) := by
    intro x hx
    have inc : ContinuousAt (fun x : E => ((0:ℝ),x)) x :=
      (continuous_const.prodMk continuous_id).continuousAt
    have cG : ContinuousAt (fun x : E => G (0,x)) x :=
      ContinuousAt.comp (g := G) (f := fun x : E => ((0:ℝ),x)) (dGx x hx).continuousAt inc
    exact (continuous_snd.continuousAt.comp cG).continuousWithinAt
  -- the two sides over the closed disk
  have sided : ∀ p ∈ U, (C p).2 ∈ closedBall (0:E) 1 → ((C p).1 ≤ 0 ↔ p.1 ≤ 0) := by
    intro p hp hball
    have inSource : C p ∈ ch.source := ch.map_target hp.2
    rw [K.source] at inSource
    have value : ch (C p) = Ψ (χ p) := ch.right_inv hp.2
    have norm : ‖χ p‖ = 1 + p.1 := BridgeSpine.DiskTube.norm_polarCollar q hρ' hp.1.1
    have iff := germ (C p).1 inSource.1 (C p).2 hball
    change (ch (C p) ∈ Dm.image ↔ (C p).1 ≤ 0) at iff
    rw [← iff,value,← img]
    constructor
    · rintro ⟨z,hz,eq⟩
      have same : z = χ p := Ψ.injective eq
      rw [same,mem_closedBall_zero_iff,norm] at hz
      linarith
    · intro neg
      exact mem_image_of_mem Ψ (by rw [mem_closedBall_zero_iff,norm]; linarith)
  have normal := normal_derivative_pos_of_sided hU hFU hC dG
    (fun y hy => by
      filter_upwards [hU.mem_nhds (hF0 y hy)] with p hp
      exact leftU p hp)
    contG right back (fun p hp neg hball => (sided p hp hball).mpr neg)
  refine ⟨U,hU,hFU,fun p hp => hp.1,hC,⟨?_,?_,?_⟩,?_,sided,normal⟩
  · rintro ⟨t,y⟩ ⟨ht,hy⟩
    obtain rfl : t = 0 := ht
    obtain ⟨x,hx,e,-⟩ := back y hy
    change C (0,y) ∈ _
    rw [e]
    exact ⟨rfl,hx⟩
  · rintro ⟨t,y⟩ ⟨ht,hy⟩ ⟨t',y'⟩ ⟨ht',hy'⟩ eq
    obtain rfl : t = 0 := ht
    obtain rfl : t' = 0 := ht'
    have e1 := leftU (0,y) (hF0 y hy)
    have e2 := leftU (0,y') (hF0 y' hy')
    have eq' : C (0,y) = C (0,y') := eq
    rw [← e1,← e2,eq']
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    obtain ⟨y,hy,-,e⟩ := right x hx
    exact ⟨(0,y),⟨rfl,hy⟩,e⟩
  · intro y hy
    have value : ch (C (0,y)) = Ψ (χ (0,y)) := ch.right_inv (hF0 y hy).2
    exact value.trans (capValue y)

end Transition

/-! ### Both faces -/

/-- The ball chart of the rounded middle on the native material with the
closed cover and the transitions at the two faces. The pole of face `j` is
`BridgeSpine.TubeFaces.facePole pole₀ j` and the chart radius of both caps is `ρ'`. -/
structure NativeBallChart (Dm : SmoothDiskEmbedding (m+1))
    (ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) (pole₀ : Sph) {ρ' : ℝ} (hρ' : 0 < ρ')
    (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) : Prop where
  agree : EqOn Ψ Dm.ambientMap (closedBall 0 1)
  closed_middle : IsClosed (nativeMiddle Q Dm.image)
  closed_end : ∀ j, IsClosed (nativeCuspEnd F i ν hs tube O I Q Dm.image j)
  cover : ∀ p, p ∈ nativeMiddle Q Dm.image ∨
    ∃ j, p ∈ nativeCuspEnd F i ν hs tube O I Q Dm.image j
  apart : Disjoint (nativeCuspEnd F i ν hs tube O I Q Dm.image false)
    (nativeCuspEnd F i ν hs tube O I Q Dm.image true)
  injOn_middle : InjOn (ballChart Q Ψ) (nativeMiddle Q Dm.image)
  /-- The ball chart is injective on each closed end. -/
  injOn_end : ∀ j, InjOn (ballChart Q Ψ) (nativeCuspEnd F i ν hs tube O I Q Dm.image j)
  /-- The middle goes onto the closed unit ball. -/
  ball : ballChart Q Ψ '' nativeMiddle Q Dm.image = closedBall (0:V) 1
  /-- Each lifted flat face is the unit disk of the polar collar. -/
  face : ∀ j, ballChart Q Ψ '' nativeMiddle Q (cutFace F i ν hs tube j b c) =
    BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ' '' (({0} : Set ℝ) ×ˢ closedBall (0:E) 1)
  face_contact : ∀ j, Q.tubePoint '' (Subtype.val ⁻¹' cutFace F i ν hs tube j b c) ⊆
    nativeMiddle Q Dm.image ∩ nativeCuspEnd F i ν hs tube O I Q Dm.image j
  contact : ∀ j, nativeMiddle Q Dm.image ∩ nativeCuspEnd F i ν hs tube O I Q Dm.image j ⊆
    Q.tubePoint '' (Subtype.val ⁻¹'
      (Dm.image ∩ ray '' (cap i j ×ˢ Icc (7*b/16 - 2*(c*b)) (7*b/16))))
  /-- The transition from the polar collar to the contact collar chart. -/
  transition : ∀ j, ∃ U : Set P, IsOpen U ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U ∧
    U ⊆ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ').source ∧
    ContDiffOn ℝ ∞ (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ') (ch j)) U ∧
    BijOn (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ') (ch j))
      (({0} : Set ℝ) ×ˢ closedBall (0:E) 1) (({0} : Set ℝ) ×ˢ closedBall (0:E) 1) ∧
    (∀ y ∈ closedBall (0:E) 1,
      ch j (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ') (ch j) (0,y)) =
        Dm.boundaryMap ((chartAt E (BridgeSpine.TubeFaces.facePole pole₀ j)).symm (ρ' • y))) ∧
    (∀ p ∈ U,
      (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ') (ch j) p).2 ∈ closedBall (0:E) 1 →
      ((faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ') (ch j) p).1 ≤ 0 ↔ p.1 ≤ 0)) ∧
    ∀ y ∈ closedBall (0:E) 1,
      (∀ w : E, (fderiv ℝ (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ') (ch j))
        (0,y) (0,w)).1 = 0) ∧
      0 < (fderiv ℝ (faceTransition Ψ (BridgeSpine.TubeFaces.polarCollar (BridgeSpine.TubeFaces.facePole pole₀ j) ρ' hρ') (ch j))
        (0,y) (1,0)).1

include H in
/-- **The ball chart of any rounded middle with round cut faces and contact
collar charts.** No presentation of the bridge and no embedding is
assumed. -/
theorem nativeBallChart_of (hc : c ≤ 1/128) (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    {Dm : SmoothDiskEmbedding (m+1)} (hm : MiddleRounding F i ν hs tube b c Dm.image)
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph)
    (first : Dm.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} =
      cutFace F i ν hs tube false b c)
    (second : Dm.boundaryMap '' {n : Sph | ⟪pole₀.val,n.val⟫_ℝ ≤ -a} =
      cutFace F i ν hs tube true b c)
    {ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
    (K : ∀ j, ContactCollar F i ν hs tube j b c (ch j))
    (germs : ∀ j, ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0:E) 1,
      (ch j (t,x) ∈ Dm.image ↔ t ≤ 0))
    {Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)} (agree : EqOn Ψ Dm.ambientMap (closedBall 0 1)) :
    NativeBallChart F i ν hs tube O I Q Dm ch pole₀
      (BridgeSpine.TubeFaces.capRadius_pos (by linarith : (-1:ℝ) < a) ha₁) Ψ := by
  have lo : (-1:ℝ) < a := by linarith
  have sub : Dm.image ⊆ T := fun x hx => (hm.subset hx).1
  have caps : ∀ j, Dm.boundaryMap '' {n : Sph | a ≤ ⟪(BridgeSpine.TubeFaces.facePole pole₀ j).val,n.val⟫_ℝ} =
      cutFace F i ν hs tube j b c := by
    intro j
    cases j
    · exact first
    · rw [← second]
      congr 1
      ext n
      change a ≤ ⟪-pole₀.val,n.val⟫_ℝ ↔ ⟪pole₀.val,n.val⟫_ℝ ≤ -a
      rw [inner_neg_left]
      constructor <;> intro h <;> linarith
  have chartCaps : ∀ j, (fun y : E => Dm.boundaryMap
      ((chartAt E (BridgeSpine.TubeFaces.facePole pole₀ j)).symm (BridgeSpine.TubeFaces.capRadius a • y))) '' closedBall 0 1 =
      cutFace F i ν hs tube j b c := by
    intro j
    rw [← caps j,← BridgeSpine.TubeFaces.stdCap_image (BridgeSpine.TubeFaces.facePole pole₀ j) lo ha₁,image_image]
    rfl
  have faceSub : ∀ j, cutFace F i ν hs tube j b c ⊆ Dm.image := by
    intro j x hx
    rw [← caps j] at hx
    obtain ⟨n,-,rfl⟩ := hx
    exact ⟨RoundBall.boundaryInclusion (m+1) n,rfl⟩
  have physInj := phys_injOn_nativeCuspEnd F i ν hs tube H O I Q hc hρ small image nested buf
    apart Dm.image
  exact
    { agree := agree
      closed_middle := isClosed_nativeMiddle Dm.isCompact_image.isClosed
      closed_end := isClosed_nativeCuspEnd F i ν hs tube H O I Q hc hρ small image nested buf
        apart Dm.image
      cover := native_ball_cover F i ν hs tube H O I Q hc hρ small image nested buf apart
        Dm.image hm
      apart := nativeCuspEnd_disjoint F i ν hs tube H O I Q hc hρ small image nested buf apart
        Dm.image
      injOn_middle := ballChart_injOn_tube.mono (nativeMiddle_subset_range Dm.image)
      injOn_end := fun j p hp p' hp' eq => physInj j hp hp' (Ψ.symm.injective eq)
      ball := ballChart_image_middle agree sub
      face := fun j => ballChart_image_face agree sub (BridgeSpine.TubeFaces.facePole pole₀ j) _ (chartCaps j)
      face_contact := fun j => face_subset_contact F i ν hs tube H O I Q hc hρ small image
        nested buf apart Dm.image j (faceSub j)
      contact := contact_subset F i ν hs tube H O I Q hc hρ small image nested buf apart
        Dm.image hm
      transition := fun j => (K j).ball_transition F i ν hs tube H agree (BridgeSpine.TubeFaces.facePole pole₀ j) _
        (chartCaps j) (germs j) }

include H in
/-- **The ball chart of the rounded middle of the merging bridge on its
native material**, for the same rounded pieces, contact collar charts,
standard attachment and lifted end shells as `exists_native_end_shells`. -/
theorem exists_native_ball_chart (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (shellBuf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph) :
    ∃ (Dm : SmoothDiskEmbedding (m+1)) (D : Bool → SmoothDiskEmbedding (m+1))
      (ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)),
      MiddleRounding F i ν hs tube b c Dm.image ∧
      Dm.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} =
        cutFace F i ν hs tube false b c ∧
      Dm.boundaryMap '' {n : Sph | ⟪pole₀.val,n.val⟫_ℝ ≤ -a} =
        cutFace F i ν hs tube true b c ∧
      (∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) ∧
      (∀ j, EndExact F i ν hs tube j b c (faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
        (D j).image) ∧
      (∀ j, (D j).image ⊆ interior (O j).image) ∧
      (∀ j, ContactCollar F i ν hs tube j b c (ch j)) ∧
      (∀ j, ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0:E) 1,
        (ch j (t,x) ∈ Dm.image ↔ t ≤ 0) ∧
        (ch j (t,x) ∈ (O j).image \ interior (D j).image ↔ 0 ≤ t) ∧
        (ch j (t,x) ∈ interior (D j).image ↔ t < 0)) ∧
      (∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → V),
        CutCollar F i ν hs tube j b c (b/32) R Φ →
        SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image
          ((O j).image \ interior (D j).image)) ∧
      (∃ S : BridgeSpine.CapHandle.StandardAttachment O D ch, S.Round) ∧
      NativeEndShells F i ν hs tube O I Q D Dm.image ch ∧
      NativeBallChart F i ν hs tube O I Q Dm ch pole₀
        (BridgeSpine.TubeFaces.capRadius_pos (by linarith : (-1:ℝ) < a) ha₁) Ψ := by
  have hb := H.hb
  obtain ⟨Dm,D,pole,ch,MR,first,second,hR,hE,-,nestedD,hch,-,germs,P32,-,round,native⟩ :=
    exists_native_end_shells F i ν hs tube H O I Q hb8 hc hρ small buf shellBuf apart image
      front ha ha₁ pole₀
  obtain ⟨Ψ,agree⟩ := BridgeMarkedDiskAmbient.exists_ambient_extension Dm
  have nestedI : ∀ j, (I j).image ⊆ (O j).image := fun j =>
    (self_subset_thickening hb _).trans (shellBuf j)
  have chart := nativeBallChart_of F i ν hs tube H O I Q hc hρ small buf nestedI apart image MR
    ha ha₁ pole₀ first second hch (fun j t ht x hx => (germs j t ht x hx).1) agree
  exact ⟨Dm,D,ch,Ψ,MR,first,second,hR,hE,nestedD,hch,germs,P32,round,native,chart⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contMDiff_ballChart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ballChart_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ballChart_injOn_tube,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contactCoord_eq_faceTransition,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ballChart_image_middle,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ballChart_image_face,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.isClosed_nativeCuspEnd,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeCuspEnd_disjoint,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.phys_injOn_nativeCuspEnd,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.native_ball_cover,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contact_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.face_subset_contact,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.ball_transition,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeBallChart_of,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_ball_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_ball_chart
