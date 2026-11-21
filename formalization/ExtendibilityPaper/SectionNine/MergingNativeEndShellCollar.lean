import ExtendibilityPaper.SectionNine.MergingNativeEndShell
import ExtendibilityPaper.SectionNine.MergingMarkedShellCollar

/-!
# The contact faces of the lifted end shells in the native material

For the flat contact collar chart `ch` of the cut of cap `j`
(`ContactCollar`), the *contact zone* is the set of all occurrences in the
native material `Q.Bridge` over `ch '' ((-b/48, b/48) × closedBall 0 1)`,
and the *contact coordinate* is `ch.symm ∘ Q.phys`.

* `ContactCollar.over_cap`: the chart over the unit ball is over the cap at
  the height of its first coordinate. This is derived from the germ field.
* `ContactCollar.fiber`: every occurrence of a chart point over the unit
  ball is its tube occurrence and is not an annulus occurrence.
* `ContactCollar.zone_injOn`, `zone_subset_tube`, `zone_not_annulus`: the
  zone is on the tube sheet only and the physical map is injective on it.
* `ContactCollar.coord_bijOn`: the contact coordinate is a bijection of the
  zone onto `(-b/48, b/48) × closedBall 0 1`, and `Q.phys = ch ∘ coordinate`
  on the zone (`zone_chart`).
* `ContactCollar.mem_shell_iff`, `mem_middle_iff`, `not_mem_other_shell`:
  in the zone the lifted shell of end `j` is the half `0 ≤ t`, the rounded
  middle is the half `t ≤ 0`, and the other shell is absent.
* `ContactCollar.face_eq`: the slice `t = 0` of the zone is the set of tube
  occurrences of the flat face.
* `ContactCollar.isOpen_openZone`: the occurrences over
  `ch '' ((-b/48, b/48) × ball 0 1)` form an open set of the material.
* `contMDiffOn_contactCoord`, `contactCoord_regular`: in every native atlas
  the contact coordinate is smooth with injective differential on the
  preimage of the chart target.
* `NativeEndShells`, `nativeEndShells_of`: the native statements for both
  ends in one structure.
* `exists_native_end_shells`: the rounded middle, the rounded fillings, the
  contact collar charts and the standard attachment in round normal form of
  `exists_merging_standard_attachment`, together with the seam profiles in
  all cut collars and with `NativeEndShells` for the same pieces.

Not proved here: a cylinder coordinate on the whole native tube; the
comparison of the fillets at the two rims with a groove chart; an instance
of `CollarAttachment` or `FilletAttachment`; the recognition of the bridge.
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

/-! ### The contact coordinate -/

section Coordinate
variable {T S K Wn Rg : Set (Ambient (m+1))} {r : ℝ} (Q : MaterialCollar.Overlap T S K Wn Rg r)
  (ch : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))

/-- The contact coordinate of the native material: the collar chart
coordinates of the physical point. -/
def contactCoord (p : Q.Bridge) : ℝ × Ambient m := ch.symm (Q.phys p)

/-- The contact zone: all occurrences over the collar chart of the closed
unit ball. -/
def contactZone (b : ℝ) : Set Q.Bridge :=
  Q.phys ⁻¹' (ch '' (Ioo (-(b/48)) (b/48) ×ˢ closedBall (0 : Ambient m) 1))

variable {Q ch}

theorem contactCoord_eq {p : Q.Bridge} {z : ℝ × Ambient m} (hz : z ∈ ch.source)
    (hp : Q.phys p = ch z) : contactCoord Q ch p = z := by
  unfold contactCoord
  rw [hp]
  exact ch.left_inv hz

theorem phys_eq_contactCoord {p : Q.Bridge} (hp : Q.phys p ∈ ch.target) :
    Q.phys p = ch (contactCoord Q ch p) := (ch.right_inv hp).symm

/-- In every native atlas the contact coordinate is smooth on the preimage
of the chart target. -/
theorem contMDiffOn_contactCoord (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys)
    (sms : ContDiffOn ℝ ∞ ch.symm ch.target) :
    letI := A.chartedSpace
    ContMDiffOn (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ (contactCoord Q ch) (Q.phys ⁻¹' ch.target) := by
  let := A.chartedSpace
  have ps : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ Q.phys := A.contMDiff_physical A.continuous_physical
  exact sms.contMDiffOn.comp ps.contMDiffOn (fun p hp => hp)

/-- In every native atlas the contact coordinate has injective differential
on the preimage of the chart target. -/
theorem contactCoord_regular (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys)
    (sm : ContDiffOn ℝ ∞ ch ch.source) (sms : ContDiffOn ℝ ∞ ch.symm ch.target)
    {p : Q.Bridge} (hp : Q.phys p ∈ ch.target) :
    letI := A.chartedSpace
    Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) (contactCoord Q ch) p) := by
  let := A.chartedSpace
  have ps : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ Q.phys := A.contMDiff_physical A.continuous_physical
  have dsym : DifferentiableAt ℝ ch.symm (Q.phys p) :=
    (sms.contDiffAt (ch.open_target.mem_nhds hp)).differentiableAt (by simp)
  have dch : DifferentiableAt ℝ ch (ch.symm (Q.phys p)) :=
    (sm.contDiffAt (ch.open_source.mem_nhds (ch.map_target hp))).differentiableAt (by simp)
  have inv : (fderiv ℝ ch (ch.symm (Q.phys p))).comp (fderiv ℝ ch.symm (Q.phys p)) =
      ContinuousLinearMap.id ℝ (Ambient (m+1)) := by
    have h1 : HasFDerivAt (ch ∘ ch.symm)
        ((fderiv ℝ ch (ch.symm (Q.phys p))).comp (fderiv ℝ ch.symm (Q.phys p))) (Q.phys p) :=
      HasFDerivAt.comp (g := ch) (f := ch.symm) (Q.phys p) dch.hasFDerivAt dsym.hasFDerivAt
    have h2 : HasFDerivAt (ch ∘ ch.symm) (ContinuousLinearMap.id ℝ (Ambient (m+1))) (Q.phys p) :=
      (hasFDerivAt_id (Q.phys p)).congr_of_eventuallyEq
        (by filter_upwards [ch.open_target.mem_nhds hp] with z hz; exact ch.right_inv hz)
    exact h1.unique h2
  have symInj : Injective (fderiv ℝ ch.symm (Q.phys p)) := by
    intro u w h
    have eu : fderiv ℝ ch (ch.symm (Q.phys p)) (fderiv ℝ ch.symm (Q.phys p) u) = u := by
      have := congrArg (fun L : Ambient (m+1) →L[ℝ] Ambient (m+1) => L u) inv
      simpa using this
    have ew : fderiv ℝ ch (ch.symm (Q.phys p)) (fderiv ℝ ch.symm (Q.phys p) w) = w := by
      have := congrArg (fun L : Ambient (m+1) →L[ℝ] Ambient (m+1) => L w) inv
      simpa using this
    rw [← eu,← ew,h]
  have key : mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) (ch.symm ∘ Q.phys) p =
      (mfderiv (𝓡 (m+1)) 𝓘(ℝ,ℝ × Ambient m) ch.symm (Q.phys p)).comp
        (mfderiv (𝓡∂ (m+1)) (𝓡 (m+1)) Q.phys p) :=
    mfderiv_comp p dsym.mdifferentiableAt (ps.mdifferentiableAt (x := p) (by simp))
  rw [mfderiv_eq_fderiv] at key
  intro u w h
  apply A.mfderiv_physical_injective A.continuous_physical p
  apply symInj
  have h' : mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) (ch.symm ∘ Q.phys) p u =
      mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) (ch.symm ∘ Q.phys) p w := h
  rw [key] at h'
  exact h'

end Coordinate

variable (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding (m+1))
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "ends" => raisedEndCaps F i ν hs tube b
local notation "U" => seamTop F outN outTube b
variable (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)
set_option quotPrecheck false in
local notation "endPiece" => (range Q.annulusPoint ∪ Q.tubePoint '' (Subtype.val ⁻¹' ends))
variable (D : Bool → SmoothDiskEmbedding (m+1))
set_option quotPrecheck false in
local notation "Shell" => nativeEndShell F i ν hs tube O I Q D

/-- The points of a normal ray over cap `j` at the height read from the
top function. -/
private def overCap (j : Bool) (β : ℝ) : Set (Ambient (m+1)) :=
  {y | ∃ q ∈ cap i j, ray (q,7*β/16 + (seamTop F outN outTube β y + β/16)) = y}

section Chart
variable {j : Bool} {ch : OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  (K : ContactCollar F i ν hs tube j b c ch)
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
include K

/-- **The contact collar chart over the unit ball is over the cap.** The
point of first coordinate `t` is on a normal ray over cap `j` at the height
`7b/16 + t`. -/
theorem ContactCollar.over_cap {t : ℝ} (ht : t ∈ Ioo (-(b/48)) (b/48)) {x : Ambient m}
    (hx : x ∈ closedBall (0 : Ambient m) 1) : ∃ q ∈ cap i j, ray (q,7*b/16 + t) = ch (t,x) := by
  have prof : ∀ (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
      CutCollar F i ν hs tube j b c (b/48) R Φ →
      SeamProfile F i ν hs tube j b c (b/48) R Φ
        {y | y ∈ overCap F i ν hs tube j b ∧ smoothMax (c*b) (U y + b/16) (V y) ≤ 0}
        {y | y ∈ overCap F i ν hs tube j b ∧ smoothMax (c*b) (-(U y + b/16)) (V y) ≤ 0} := by
    intro R Φ C
    have key : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
        ∀ τ ∈ Ioo (-(b/48)) (b/48),
        U (Φ (v,τ)) + b/16 = τ ∧ Φ (v,τ) ∈ overCap F i ν hs tube j b := by
      intro v hv τ hτ
      have e : U (Φ (v,τ)) + b/16 = τ := by
        rw [C.height v τ hτ]
        ring
      obtain ⟨q,hq,eq,-⟩ := C.over_cap F i ν hs tube hv hτ
      refine ⟨e,q,hq,?_⟩
      rw [e]
      exact eq
    constructor
    · intro v hv τ hτ
      obtain ⟨e,ov⟩ := key v hv τ hτ
      constructor
      · rintro ⟨-,h⟩
        rw [e] at h
        exact h
      · intro h
        exact ⟨ov,by rw [e]; exact h⟩
    · intro v hv τ hτ
      obtain ⟨e,ov⟩ := key v hv τ hτ
      constructor
      · rintro ⟨-,h⟩
        rw [e] at h
        exact h
      · intro h
        exact ⟨ov,by rw [e]; exact h⟩
  obtain ⟨g1,g2⟩ := K.germs _ _ prof t ht x hx
  have hU : U (ch (t,x)) + b/16 = t := by
    rw [K.height t ht x]
    ring
  have ov : ch (t,x) ∈ overCap F i ν hs tube j b := by
    rcases le_total t 0 with neg|pos
    · exact (g1.mpr neg).1
    · exact (g2.mpr pos).1
  obtain ⟨q,hq,eq⟩ := ov
  rw [hU] at eq
  exact ⟨q,hq,eq⟩

/-- The occurrences over the collar chart of the open unit ball form an
open set of the native material. -/
theorem ContactCollar.isOpen_openZone :
    IsOpen (Q.phys ⁻¹' (ch '' (Ioo (-(b/48)) (b/48) ×ˢ ball (0 : Ambient m) 1))) :=
  (ch.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_ball)
    (by rw [K.source]; exact prod_mono_right (subset_univ _))).preimage Q.continuous_phys

theorem ContactCollar.openZone_subset :
    Q.phys ⁻¹' (ch '' (Ioo (-(b/48)) (b/48) ×ˢ ball (0 : Ambient m) 1)) ⊆ contactZone Q ch b :=
  preimage_mono (image_mono (prod_mono_right ball_subset_closedBall))

section Facts
variable (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
include H small image nested apart

/-- **Over the contact collar the material has only the tube sheet.** -/
theorem ContactCollar.fiber {t : ℝ} (ht : t ∈ Ioo (-(b/48)) (b/48)) {x : Ambient m}
    (hx : x ∈ closedBall (0 : Ambient m) 1) {p : Q.Bridge} (hp : Q.phys p = ch (t,x)) :
    p = Q.tubePoint ⟨ch (t,x),(K.deep t ht x hx).1⟩ ∧ p ∉ range Q.annulusPoint := by
  have hb := H.hb
  obtain ⟨q,hq,eq⟩ := K.over_cap F i ν hs tube ht hx
  have lo : 0 ≤ 7*b/16 + t := by linarith [ht.1]
  have hi : 7*b/16 + t < b/2 - b/32 := by linarith [ht.2]
  obtain ⟨⟨u,rfl⟩,notAnn⟩ := fiber_over_low_cap F i ν hs tube O I H hρ small image nested apart Q
    hq lo hi (hp.trans eq.symm)
  exact ⟨congrArg Q.tubePoint (Subtype.ext hp),notAnn⟩

/-- A point of the contact zone, in coordinates. -/
theorem ContactCollar.zone_point {p : Q.Bridge} (hp : p ∈ contactZone Q ch b) :
    ∃ t ∈ Ioo (-(b/48)) (b/48), ∃ x ∈ closedBall (0 : Ambient m) 1,
      contactCoord Q ch p = (t,x) ∧ Q.phys p = ch (t,x) ∧
      (∃ hT : ch (t,x) ∈ T, p = Q.tubePoint ⟨ch (t,x),hT⟩) ∧ p ∉ range Q.annulusPoint := by
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,eq⟩ := hp
  have src : (t,x) ∈ ch.source := by
    rw [K.source]
    exact ⟨ht,trivial⟩
  obtain ⟨e,notAnn⟩ := K.fiber F i ν hs tube H O I Q hρ small image nested apart ht hx eq.symm
  exact ⟨t,ht,x,hx,contactCoord_eq src eq.symm,eq.symm,⟨(K.deep t ht x hx).1,e⟩,notAnn⟩

theorem ContactCollar.zone_subset_tube : contactZone Q ch b ⊆ range Q.tubePoint := by
  intro p hp
  obtain ⟨t,-,x,-,-,-,⟨hT,rfl⟩,-⟩ := K.zone_point F i ν hs tube H O I Q hρ small image nested
    apart hp
  exact mem_range_self _

theorem ContactCollar.zone_not_annulus :
    Disjoint (contactZone Q ch b) (range Q.annulusPoint) :=
  disjoint_left.mpr fun _ hp =>
    (K.zone_point F i ν hs tube H O I Q hρ small image nested apart hp).choose_spec.2.choose_spec.2.2.2.2

/-- The physical map is injective on the contact zone. -/
theorem ContactCollar.zone_injOn : InjOn Q.phys (contactZone Q ch b) := by
  rintro p ⟨⟨t,x⟩,⟨ht,hx⟩,eq⟩ p' - same
  have e1 := (K.fiber F i ν hs tube H O I Q hρ small image nested apart ht hx eq.symm).1
  have e2 := (K.fiber F i ν hs tube H O I Q hρ small image nested apart ht hx
    (same.symm.trans eq.symm)).1
  exact e1.trans e2.symm

/-- On the contact zone the physical map is the collar chart in the contact
coordinate. -/
theorem ContactCollar.zone_chart {p : Q.Bridge} (hp : p ∈ contactZone Q ch b) :
    Q.phys p = ch (contactCoord Q ch p) := by
  obtain ⟨t,-,x,-,co,ph,-,-⟩ := K.zone_point F i ν hs tube H O I Q hρ small image nested apart hp
  rw [co,ph]

/-- **The contact coordinate is a bijection of the contact zone onto the
product of the open interval and the closed unit ball.** -/
theorem ContactCollar.coord_bijOn :
    BijOn (contactCoord Q ch) (contactZone Q ch b)
      (Ioo (-(b/48)) (b/48) ×ˢ closedBall (0 : Ambient m) 1) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,x,hx,co,-,-,-⟩ := K.zone_point F i ν hs tube H O I Q hρ small image nested
      apart hp
    rw [co]
    exact ⟨ht,hx⟩
  · intro p hp p' hp' eq
    apply K.zone_injOn F i ν hs tube H O I Q hρ small image nested apart hp hp'
    rw [K.zone_chart F i ν hs tube H O I Q hρ small image nested apart hp,
      K.zone_chart F i ν hs tube H O I Q hρ small image nested apart hp',eq]
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    have src : (t,x) ∈ ch.source := by
      rw [K.source]
      exact ⟨ht,trivial⟩
    exact ⟨Q.tubePoint ⟨ch (t,x),(K.deep t ht x hx).1⟩,⟨(t,x),⟨ht,hx⟩,rfl⟩,
      contactCoord_eq src rfl⟩

/-- **In the contact zone the lifted shell is the half `0 ≤ t`.** -/
theorem ContactCollar.mem_shell_iff
    (germ : ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      (ch (t,x) ∈ (O j).image \ interior (D j).image ↔ 0 ≤ t))
    {p : Q.Bridge} (hp : p ∈ contactZone Q ch b) :
    p ∈ Shell j ↔ 0 ≤ (contactCoord Q ch p).1 := by
  have hb := H.hb
  obtain ⟨t,ht,x,hx,co,ph,⟨hT,rfl⟩,-⟩ := K.zone_point F i ν hs tube H O I Q hρ small image
    nested apart hp
  rw [co]
  constructor
  · intro h
    exact (germ t ht x hx).mp h.2
  · intro pos
    obtain ⟨q,hq,eq⟩ := K.over_cap F i ν hs tube ht hx
    have raised : ch (t,x) ∈ ends :=
      ⟨j,q,hq,7*b/16 + t,⟨by linarith [show (0:ℝ) ≤ t from pos],by linarith [ht.2]⟩,eq⟩
    exact ⟨Or.inr ⟨⟨ch (t,x),hT⟩,raised,rfl⟩,(germ t ht x hx).mpr pos⟩

/-- **In the contact zone the rounded middle is the half `t ≤ 0`.** -/
theorem ContactCollar.mem_middle_iff {Dm : Set (Ambient (m+1))}
    (germ : ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      (ch (t,x) ∈ Dm ↔ t ≤ 0))
    {p : Q.Bridge} (hp : p ∈ contactZone Q ch b) :
    p ∈ Q.tubePoint '' (Subtype.val ⁻¹' Dm) ↔ (contactCoord Q ch p).1 ≤ 0 := by
  obtain ⟨t,ht,x,hx,co,ph,⟨hT,rfl⟩,-⟩ := K.zone_point F i ν hs tube H O I Q hρ small image
    nested apart hp
  rw [co,← germ t ht x hx]
  constructor
  · rintro ⟨u,hu,eq⟩
    have same : u = ⟨ch (t,x),hT⟩ := Q.tubePoint_injective eq
    rw [same] at hu
    exact hu
  · intro h
    exact ⟨⟨ch (t,x),hT⟩,h,rfl⟩

/-- The lifted shell of the other end does not meet the contact zone. -/
theorem ContactCollar.not_mem_other_shell
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image) {k : Bool} (ne : k ≠ j)
    {p : Q.Bridge} (hp : p ∈ contactZone Q ch b) : p ∉ Shell k := by
  intro hk
  have hb := H.hb
  obtain ⟨t,ht,x,hx,-,ph,-,-⟩ := K.zone_point F i ν hs tube H O I Q hρ small image nested
    apart hp
  obtain ⟨q,hq,e⟩ := K.over_cap F i ν hs tube ht hx
  have outer : ch (t,x) ∈ (O j).image := by
    rw [← e]
    apply buf j
    apply mem_cthickening_of_dist_le _ (F.boundaryMap q) _ _
      (show F.boundaryMap q ∈ capImage F i j from ⟨q,hq,rfl⟩)
    exact (F.toImmersedRegion.normalTube_dist outN q _).trans_le
      (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
  have other : ch (t,x) ∈ (O k).image := ph ▸ hk.2.1
  have dj : Disjoint (O k).image (O j).image := by
    cases j <;> cases k <;> first | exact (ne rfl).elim | exact apart | exact apart.symm
  exact disjoint_left.mp dj other outer

/-- **The slice `t = 0` of the contact zone is the set of tube occurrences
of the flat face.** -/
theorem ContactCollar.face_eq :
    Q.tubePoint '' (Subtype.val ⁻¹' cutFace F i ν hs tube j b c) =
      {p | p ∈ contactZone Q ch b ∧ (contactCoord Q ch p).1 = 0} := by
  have hb := H.hb
  have h0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,by linarith⟩
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hu' : u.val ∈ ch '' ({0} ×ˢ closedBall (0 : Ambient m) 1) := by
      rw [K.face]
      exact hu
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,eq⟩ := hu'
    obtain rfl : t = 0 := ht
    have src : ((0:ℝ),x) ∈ ch.source := by
      rw [K.source]
      exact ⟨h0,trivial⟩
    refine ⟨⟨(0,x),⟨h0,hx⟩,eq⟩,?_⟩
    rw [contactCoord_eq (Q := Q) (p := Q.tubePoint u) src eq.symm]
  · rintro ⟨hp,zero⟩
    obtain ⟨t,ht,x,hx,co,ph,⟨hT,rfl⟩,-⟩ := K.zone_point F i ν hs tube H O I Q hρ small image
      nested apart hp
    rw [co] at zero
    obtain rfl : t = 0 := zero
    refine ⟨⟨ch (0,x),hT⟩,?_,rfl⟩
    change ch (0,x) ∈ cutFace F i ν hs tube j b c
    rw [← K.face]
    exact ⟨(0,x),⟨rfl,hx⟩,rfl⟩

end Facts
end Chart

/-! ### Both ends -/

/-- The two lifted rounded end shells of the native material and their
contact zones with the rounded middle `Dm`. -/
structure NativeEndShells (Dm : Set (Ambient (m+1)))
    (ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))) : Prop where
  compact : ∀ j, IsCompact (Shell j)
  disjoint : Disjoint (Shell false) (Shell true)
  /-- The physical map is injective on the union of the shells. -/
  injOn : InjOn Q.phys (⋃ j, Shell j)
  /-- The physical image of a shell is the rounded shell. -/
  image : ∀ j, Q.phys '' Shell j = (O j).image \ interior (D j).image
  /-- The contact zone has only tube occurrences. -/
  zone_tube : ∀ j, contactZone Q (ch j) b ⊆ range Q.tubePoint
  zone_not_annulus : ∀ j, Disjoint (contactZone Q (ch j) b) (range Q.annulusPoint)
  zone_injOn : ∀ j, InjOn Q.phys (contactZone Q (ch j) b)
  /-- The contact coordinate identifies the zone with the product. -/
  coord_bijOn : ∀ j, BijOn (contactCoord Q (ch j)) (contactZone Q (ch j) b)
    (Ioo (-(b/48)) (b/48) ×ˢ closedBall (0 : Ambient m) 1)
  chart : ∀ j, ∀ p ∈ contactZone Q (ch j) b, Q.phys p = ch j (contactCoord Q (ch j) p)
  /-- The rounded middle is the lower half of each zone. -/
  middle : ∀ j, ∀ p ∈ contactZone Q (ch j) b,
    (p ∈ Q.tubePoint '' (Subtype.val ⁻¹' Dm) ↔ (contactCoord Q (ch j) p).1 ≤ 0)
  /-- The shell of the end is the upper half of its zone. -/
  shell : ∀ j, ∀ p ∈ contactZone Q (ch j) b,
    (p ∈ Shell j ↔ 0 ≤ (contactCoord Q (ch j) p).1)
  other : ∀ j k, k ≠ j → Disjoint (contactZone Q (ch j) b) (Shell k)
  /-- The common slice is the lifted flat face. -/
  face : ∀ j, Q.tubePoint '' (Subtype.val ⁻¹' cutFace F i ν hs tube j b c) =
    {p | p ∈ contactZone Q (ch j) b ∧ (contactCoord Q (ch j) p).1 = 0}
  /-- Over the open unit ball the zone is open in the material. -/
  open_zone : ∀ j, IsOpen (Q.phys ⁻¹' (ch j '' (Ioo (-(b/48)) (b/48) ×ˢ ball (0 : Ambient m) 1)))

include H in
/-- **The native end shells of any rounded fillings with contact collar
charts.** No presentation of the bridge and no statement on occurrences is
assumed. -/
theorem nativeEndShells_of (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (nested : ∀ j, (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (hD : ∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image)
    {Dm : Set (Ambient (m+1))}
    {ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
    (K : ∀ j, ContactCollar F i ν hs tube j b c (ch j))
    (germs : ∀ j, ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      (ch j (t,x) ∈ Dm ↔ t ≤ 0) ∧ (ch j (t,x) ∈ (O j).image \ interior (D j).image ↔ 0 ≤ t)) :
    NativeEndShells F i ν hs tube O I Q D Dm ch where
  compact := isCompact_nativeEndShell F i ν hs tube O I Q D
  disjoint := nativeEndShell_disjoint F i ν hs tube O I Q D apart
  injOn := phys_injOn_nativeEndShells F i ν hs tube H O I Q D hρ small image nested apart
  image := phys_image_nativeEndShell F i ν hs tube H O I Q D hρ small image nested buf apart hD
  zone_tube := fun j => (K j).zone_subset_tube F i ν hs tube H O I Q hρ small image nested apart
  zone_not_annulus := fun j =>
    (K j).zone_not_annulus F i ν hs tube H O I Q hρ small image nested apart
  zone_injOn := fun j => (K j).zone_injOn F i ν hs tube H O I Q hρ small image nested apart
  coord_bijOn := fun j => (K j).coord_bijOn F i ν hs tube H O I Q hρ small image nested apart
  chart := fun j _ hp => (K j).zone_chart F i ν hs tube H O I Q hρ small image nested apart hp
  middle := fun j _ hp => (K j).mem_middle_iff F i ν hs tube H O I Q hρ small image nested apart
    (fun t ht x hx => (germs j t ht x hx).1) hp
  shell := fun j _ hp => (K j).mem_shell_iff F i ν hs tube H O I Q D hρ small image nested apart
    (fun t ht x hx => (germs j t ht x hx).2) hp
  other := fun j _ ne => disjoint_left.mpr fun _ hp =>
    (K j).not_mem_other_shell F i ν hs tube H O I Q D hρ small image nested apart buf ne hp
  face := fun j => (K j).face_eq F i ν hs tube H O I Q hρ small image nested apart
  open_zone := fun j => (K j).isOpen_openZone F i ν hs tube O I Q

include H in
/-- **The rounded pieces of the merging bridge with the ambient standard
attachment and the native end shells.** For the same rounded middle `Dm`,
rounded fillings `D j` and contact collar charts `ch j`: the ambient data
of `exists_merging_standard_attachment`, the exact seam profiles of `Dm`
and of both shells in every cut collar of width `b/32` and of width `b/48`,
and the two lifted shells in the native material with their contact
zones. -/
theorem exists_native_end_shells (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (hρ : 0 < ρ)
    (small : ρ ≤ b/2/16384)
    (buf : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (shellBuf : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (apart : Disjoint (O false).image (O true).image)
    (image : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (front : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (pole₀ : Sph) :
    ∃ (Dm : SmoothDiskEmbedding (m+1)) (D : Bool → SmoothDiskEmbedding (m+1))
      (pole : Bool → Sph)
      (ch : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))),
      MiddleRounding F i ν hs tube b c Dm.image ∧
      Dm.boundaryMap '' {n : Sph | a ≤ ⟪pole₀.val,n.val⟫_ℝ} =
        cutFace F i ν hs tube false b c ∧
      Dm.boundaryMap '' {n : Sph | ⟪pole₀.val,n.val⟫_ℝ ≤ -a} =
        cutFace F i ν hs tube true b c ∧
      (∀ j, EndRounding F i ν hs tube j b c (O j).image (I j).image (D j).image) ∧
      (∀ j, EndExact F i ν hs tube j b c (faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
        (D j).image) ∧
      (∀ j, (D j).boundaryMap '' {n : Sph | 0 ≤ ⟪(pole j).val,n.val⟫_ℝ} =
        cutFace F i ν hs tube j b c) ∧
      (∀ j, (D j).image ⊆ interior (O j).image) ∧
      (∀ j, ContactCollar F i ν hs tube j b c (ch j)) ∧
      (∀ j, ∀ x ∈ closedBall (0 : Ambient m) 1, ch j (0,x) ∈ frontier (D j).image) ∧
      (∀ j, ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
        (ch j (t,x) ∈ Dm.image ↔ t ≤ 0) ∧
        (ch j (t,x) ∈ (O j).image \ interior (D j).image ↔ 0 ≤ t) ∧
        (ch j (t,x) ∈ interior (D j).image ↔ t < 0)) ∧
      (∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
        CutCollar F i ν hs tube j b c (b/32) R Φ →
        SeamProfile F i ν hs tube j b c (b/32) R Φ Dm.image
          ((O j).image \ interior (D j).image)) ∧
      (∀ (j : Bool) (R : ℝ) (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)),
        CutCollar F i ν hs tube j b c (b/48) R Φ →
        SeamProfile F i ν hs tube j b c (b/48) R Φ Dm.image
          ((O j).image \ interior (D j).image)) ∧
      (∃ S : BridgeSpine.CapHandle.StandardAttachment O D ch, S.Round) ∧
      NativeEndShells F i ν hs tube O I Q D Dm.image ch := by
  have hb := H.hb
  have hη0 : (0:ℝ) < b/48 := by positivity
  have h0 : (0:ℝ) ∈ Ioo (-(b/48)) (b/48) := ⟨by linarith,hη0⟩
  obtain ⟨Dm,D,pole,MR,first,second,hR,hE,hcap,-,P32,P48⟩ :=
    exists_marked_middle_and_end_shells F i ν hs tube H hb8 hc hρ small O I buf image front
      ha ha₁ pole₀
  have collars (j : Bool) := exists_contact_collar F i ν hs tube H hc j
  choose ch hch using collars
  have nestedI : ∀ j, (I j).image ⊆ (O j).image := fun j =>
    (self_subset_thickening hb _).trans (shellBuf j)
  have nested : ∀ j, (D j).image ⊆ interior (O j).image := fun j =>
    ((hR j).subset.trans (self_subset_thickening hb _)).trans
      (interior_maximal (shellBuf j) isOpen_thickening)
  have face : ∀ j, ∀ x ∈ closedBall (0 : Ambient m) 1, ch j (0,x) ∈ frontier (D j).image := by
    intro j x hx
    have hmem : ch j (0,x) ∈ cutFace F i ν hs tube j b c := by
      rw [← (hch j).face]
      exact mem_image_of_mem _ ⟨rfl,hx⟩
    rw [← hcap j] at hmem
    obtain ⟨n,-,hn⟩ := hmem
    rw [← (D j).boundaryMap_range_eq_frontier]
    exact ⟨n,hn⟩
  have germs : ∀ j, ∀ t ∈ Ioo (-(b/48)) (b/48), ∀ x ∈ closedBall (0 : Ambient m) 1,
      (ch j (t,x) ∈ Dm.image ↔ t ≤ 0) ∧
      (ch j (t,x) ∈ (O j).image \ interior (D j).image ↔ 0 ≤ t) ∧
      (ch j (t,x) ∈ interior (D j).image ↔ t < 0) := by
    intro j t ht x hx
    obtain ⟨g1,g2⟩ := (hch j).germs Dm.image ((O j).image \ interior (D j).image)
      (fun R Φ C => P48 j R Φ C) t ht x hx
    exact ⟨g1,g2,(hch j).filling (O j).image _ (D j).image (buf j) (hE j) t ht x hx⟩
  have cover : ∀ j, ({0} : Set ℝ) ×ˢ closedBall (0 : Ambient m) 1 ⊆ (ch j).source := by
    rintro j ⟨t,x⟩ ⟨ht,-⟩
    obtain rfl : t = 0 := ht
    rw [(hch j).source]
    exact ⟨h0,trivial⟩
  have side : ∀ j x, x ∈ closedBall (0 : Ambient m) 1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ch j (t,x) ∉ interior (D j).image := by
    intro j x hx
    filter_upwards [Ioo_mem_nhdsGT hη0] with t ht hint
    have hneg := ((germs j t ⟨by linarith [ht.1],ht.2⟩ x hx).2.2).mp hint
    linarith [ht.1]
  obtain ⟨S,hS⟩ := BridgeSpine.CapHandle.standard_attachment_exists_round O D nested ch cover
    (fun j => (hch j).smooth) (fun j => (hch j).smooth_symm) (fun j x hx => face j x hx) side
  have native := nativeEndShells_of F i ν hs tube H O I Q D hρ small buf nestedI apart image hR
    hch (fun j t ht x hx => ⟨(germs j t ht x hx).1,(germs j t ht x hx).2.1⟩)
  exact ⟨Dm,D,pole,ch,MR,first,second,hR,hE,hcap,nested,hch,face,germs,P32,P48,⟨S,hS⟩,native⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contMDiffOn_contactCoord,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contactCoord_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.over_cap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.isOpen_openZone,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.fiber,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.zone_injOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.coord_bijOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.mem_shell_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.mem_middle_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.not_mem_other_shell,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.ContactCollar.face_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeEndShells_of,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_end_shells] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_native_end_shells
