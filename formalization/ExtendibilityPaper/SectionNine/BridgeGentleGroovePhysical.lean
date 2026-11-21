import ExtendibilityPaper.SectionNine.BridgeGentleGrooveAtlas

/-! Gentle grooves at the two rims of the capped handle.

The wall function and the cap function are a face chart on the band
`| |t| - 3 | < 1 / 10` of the two rim heights. A point of the band at
which both functions are smaller than `b ≤ 1 / 4` in absolute value lies
within `2 b` of a rim, because the difference of the two functions is the
height offset times a factor at least one.

The wall groove `wallGroove n P` is the body grooved along the wall,
keeping the caps: on the band it is the nonpositive set of
`capFun - P (capFun - wallFun)`. Each cap sphere continues into the tube
and then bends back to the wall. The cap groove `capGroove n P` exchanges
the two faces. Both are contained in the capped handle, and for a profile
of band `b ≤ 1 / 4` they agree with it off the neighborhood of radius
`2 b` of the rims.

There are a radius `grooveRadius n` and a tilt `grooveTilt n` such that
for every groove profile with tilt at most `grooveTilt n` and band `b`
with `2 b < grooveRadius n`, both bodies are images of the closed unit
ball under global diffeomorphisms. Such profiles exist for every positive
band, so both grooves exist in every neighborhood of the rims. With the
same constants, a closed body which is the capped handle off a small
neighborhood of the rims and at each frontier point there is grooved
along the wall or along the cap, with any smooth profile of that tilt at
the point, is a disk.

A standard handle presentation whose capped body is one of these bodies
has the unmarked two-holed disk presentation. Whether the capped body of
a given smooth attachment is of this form is not addressed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry DiagonalCorner
namespace GentleGroove
variable {n : ℕ}
local notation "X" => ℝ × Ambient (n+1)

/-! ### The band of the two rim heights -/

/-- The band of the two rim heights on which the grooves are cut. -/
def grooveBand (n : ℕ) : Set (ℝ × Ambient (n+1)) := {q | abs (|q.1| - 3) < 1 / 10}

theorem isOpen_grooveBand : IsOpen (grooveBand n) :=
  isOpen_lt ((continuous_fst.abs.sub continuous_const).abs) continuous_const

theorem rims_subset_grooveBand : attachingRims (n+1) ⊆ grooveBand n := by
  intro p hp
  obtain ⟨height,-⟩ := FaceTransition.rim_height hp
  change abs (|p.1| - 3) < 1 / 10
  rw [height]
  norm_num

theorem grooveBand_height_ne {q : X} (hq : q ∈ grooveBand n) : q.1 ≠ 0 := by
  intro h
  have band : abs (|q.1| - 3) < 1 / 10 := hq
  rw [h] at band
  norm_num at band

theorem grooveBand_body {q : X} (hq : q ∈ grooveBand n) :
    q ∈ handleBody (n+1) ↔ wallFun q ≤ 0 ∨ capFun q ≤ 0 :=
  SphericalCorner.handleBody_iff_wall_or_cap
    ((show abs (|q.1| - 3) < 1 / 10 from hq).trans (by norm_num))

theorem contDiffOn_wallFun_band : ContDiffOn ℝ ∞ (wallFun : X → ℝ) (grooveBand n) :=
  contDiff_wallFun.contDiffOn

theorem contDiffOn_capFun_band : ContDiffOn ℝ ∞ (capFun : X → ℝ) (grooveBand n) :=
  fun _ hq => (contDiffAt_capFun (grooveBand_height_ne hq)).contDiffWithinAt

/-- A point of the band at which the wall function and the cap function
are both smaller than `b` in absolute value lies within `2 b` of a rim. -/
theorem near_rims {q : X} (hq : q ∈ grooveBand n) {b : ℝ} (hb : b ≤ 1 / 4)
    (wall : |wallFun q| < b) (cap : |capFun q| < b) :
    q ∈ thickening (2 * b) (attachingRims (n+1)) := by
  have band : abs (|q.1| - 3) < 1 / 10 := hq
  have slope := (SphericalCorner.gapSlope_bounds band.le).1
  have gap := SphericalCorner.gap_eq q
  have s0 := abs_nonneg (|q.1| - 3)
  obtain ⟨wl,wh⟩ := abs_lt.mp wall
  obtain ⟨cl,ch⟩ := abs_lt.mp cap
  have height : abs (|q.1| - 3) < 2 * b := by
    have prod : abs (|q.1| - 3) * SphericalCorner.gapSlope (|q.1| - 3) =
        |wallFun q - capFun q| := by
      rw [gap,abs_mul,abs_of_pos (by linarith : 0 < SphericalCorner.gapSlope (|q.1| - 3))]
    have diff : |wallFun q - capFun q| < 2 * b := abs_lt.mpr ⟨by linarith,by linarith⟩
    have step : abs (|q.1| - 3) ≤ abs (|q.1| - 3) * SphericalCorner.gapSlope (|q.1| - 3) :=
      le_mul_of_one_le_right s0 slope
    linarith
  have sq : (|q.1| - 3) ^ 2 ≤ abs (|q.1| - 3) * (1 / 10) := by
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left band.le s0
  have capEq : capFun q = ‖q.2‖ ^ 2 - (1 - (|q.1| - 3) ^ 2) := rfl
  have x0 := norm_nonneg q.2
  have radius2 : abs (‖q.2‖ ^ 2 - 1) < 2 * b := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (|q.1| - 3)]
  have factor : abs (‖q.2‖ ^ 2 - 1) = abs (‖q.2‖ - 1) * (‖q.2‖ + 1) := by
    rw [show ‖q.2‖ ^ 2 - 1 = (‖q.2‖ - 1) * (‖q.2‖ + 1) by ring,abs_mul,
      abs_of_pos (by linarith : 0 < ‖q.2‖ + 1)]
  have step : abs (‖q.2‖ - 1) ≤ abs (‖q.2‖ - 1) * (‖q.2‖ + 1) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have radius : abs (‖q.2‖ - 1) < 2 * b := by linarith
  exact ReferenceFillet.rimWindow_subset_thickening (m:=n+1) (δ:=2 * b) (by linarith)
    ⟨height,radius⟩

/-! ### The two grooved bodies -/

/-- The body grooved along the wall, keeping the two caps. -/
def wallGroove (n : ℕ) (P : ℝ → ℝ) : Set (ℝ × Ambient (n+1)) :=
  grooveBody n (grooveBand n) (grooveFun P wallFun capFun)

/-- The body grooved along the caps, keeping the wall. -/
def capGroove (n : ℕ) (P : ℝ → ℝ) : Set (ℝ × Ambient (n+1)) :=
  grooveBody n (grooveBand n) (grooveFun P capFun wallFun)

section Bodies
variable {P : ℝ → ℝ} {b ε : ℝ}

theorem wallGroove_subset (P : ℝ → ℝ) : wallGroove n P ⊆ handleBody (n+1) :=
  grooveBody_subset _ _

theorem capGroove_subset (P : ℝ → ℝ) : capGroove n P ⊆ handleBody (n+1) :=
  grooveBody_subset _ _

/-- On the band the wall groove is the nonpositive set of
`capFun - P (capFun - wallFun)`. -/
theorem mem_wallGroove_iff (H : GrooveProfile P b ε) {q : X} (hq : q ∈ grooveBand n) :
    q ∈ wallGroove n P ↔ capFun q - P (capFun q - wallFun q) ≤ 0 :=
  mem_grooveBody_iff H (fun _ h => grooveBand_body h) hq

/-- On the band the cap groove is the nonpositive set of
`wallFun - P (wallFun - capFun)`. -/
theorem mem_capGroove_iff (H : GrooveProfile P b ε) {q : X} (hq : q ∈ grooveBand n) :
    q ∈ capGroove n P ↔ wallFun q - P (wallFun q - capFun q) ≤ 0 :=
  mem_grooveBody_iff H (fun _ h => (grooveBand_body h).trans or_comm) hq

/-- The wall groove contains the two round caps. -/
theorem caps_subset_wallGroove (H : GrooveProfile P b ε) :
    {q : X | capFun q ≤ 0} ⊆ wallGroove n P := by
  intro q hq
  have cap : capFun q ≤ 0 := hq
  refine mem_grooveBody_of_face H (Or.inr ?_) (fun _ => cap)
  have capEq : capFun q = ‖q.2‖ ^ 2 - (1 - (|q.1| - 3) ^ 2) := rfl
  change (|q.1| - 3) ^ 2 + ‖q.2‖ ^ 2 ≤ 1
  linarith

/-- The cap groove contains every point of the capped handle which, if it
lies in the band, is inside the wall. -/
theorem mem_capGroove_of_wall (H : GrooveProfile P b ε) {q : X} (body : q ∈ handleBody (n+1))
    (wall : q ∈ grooveBand n → wallFun q ≤ 0) : q ∈ capGroove n P :=
  mem_grooveBody_of_face H body wall

theorem wall_region_near (hb : b ≤ 1 / 4) {q : X} (hq : q ∈ grooveBand n)
    (wall : wallFun q ≤ 0) (cap : 0 < capFun q) (lt : capFun q - wallFun q < b) :
    q ∈ thickening (2 * b) (attachingRims (n+1)) :=
  near_rims hq hb (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem cap_region_near (hb : b ≤ 1 / 4) {q : X} (hq : q ∈ grooveBand n)
    (cap : capFun q ≤ 0) (wall : 0 < wallFun q) (lt : wallFun q - capFun q < b) :
    q ∈ thickening (2 * b) (attachingRims (n+1)) :=
  near_rims hq hb (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)

/-- The wall groove is the capped handle off the neighborhood of radius
`2 b` of the rims. -/
theorem wallGroove_agree (H : GrooveProfile P b ε) (hb : b ≤ 1 / 4) {p : X}
    (hp : p ∉ thickening (2 * b) (attachingRims (n+1))) :
    p ∈ wallGroove n P ↔ p ∈ handleBody (n+1) :=
  grooveBody_agree H (fun _ h => grooveBand_body h)
    (fun _ hq wall cap lt => wall_region_near hb hq wall cap lt) hp

/-- The cap groove is the capped handle off the neighborhood of radius
`2 b` of the rims. -/
theorem capGroove_agree (H : GrooveProfile P b ε) (hb : b ≤ 1 / 4) {p : X}
    (hp : p ∉ thickening (2 * b) (attachingRims (n+1))) :
    p ∈ capGroove n P ↔ p ∈ handleBody (n+1) :=
  grooveBody_agree H (fun _ h => (grooveBand_body h).trans or_comm)
    (fun _ hq cap wall lt => cap_region_near hb hq cap wall lt) hp

end Bodies

/-! ### The radius and the tilt -/

/-- The radius and the tilt of the grooves at the two physical faces. -/
theorem exists_physical_groove_constants (n : ℕ) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ε ∧
      (∀ Ω : Set (ℝ × Ambient (n+1)), IsClosed Ω → ∀ η : ℝ, η < δ →
        (∀ p, p ∉ cthickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1))) →
        (∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims (n+1)) →
          GrooveGerm ε Ω wallFun capFun q ∨ GrooveGerm ε Ω capFun wallFun q) →
        ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] (ℝ × Ambient (n+1)), Z '' closedBall 0 1 = Ω) ∧
      ∀ (P : ℝ → ℝ) (b ε' : ℝ), GrooveProfile P b ε' → ε' ≤ ε → 2 * b < δ →
        (∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] (ℝ × Ambient (n+1)),
          Z '' closedBall 0 1 = wallGroove n P) ∧
        ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] (ℝ × Ambient (n+1)),
          Z '' closedBall 0 1 = capGroove n P := by
  obtain ⟨δ₀,ε₀,hδ₀,hε₀,-,germs⟩ := disk_of_face_atlas_grooves (n:=n) (ι:=Unit)
    (O:=fun _ => grooveBand n) (C:=fun _ => attachingRims (n+1))
    (U':=fun _ => wallFun) (V':=fun _ => capFun)
    (fun _ => isOpen_grooveBand) (fun _ => ReferenceFillet.isCompact_attachingRims)
    (fun _ => rims_subset_grooveBand) (fun _ => subset_rfl)
    (fun _ => contDiffOn_wallFun_band) (fun _ => contDiffOn_capFun_band)
    (fun _ _ hq => grooveBand_body hq) (fun _ _ hp => FaceTransition.faces_zero hp)
    (fun _ _ hp => FaceTransition.faces_regular hp)
  obtain ⟨δ₁,ε₁,hδ₁,hε₁,-,wall⟩ := disk_of_rim_chart_groove (n:=n) (U:=wallFun) (V:=capFun)
    isOpen_grooveBand rims_subset_grooveBand contDiffOn_wallFun_band contDiffOn_capFun_band
    (fun _ hq => grooveBand_body hq) (fun _ hp => FaceTransition.faces_zero hp)
    (fun _ hp => FaceTransition.faces_regular hp)
  obtain ⟨δ₂,ε₂,hδ₂,hε₂,-,cap⟩ := disk_of_rim_chart_groove (n:=n) (U:=capFun) (V:=wallFun)
    isOpen_grooveBand rims_subset_grooveBand contDiffOn_capFun_band contDiffOn_wallFun_band
    (fun _ hq => (grooveBand_body hq).trans or_comm)
    (fun _ hp => (FaceTransition.faces_zero hp).symm)
    (fun _ hp => (FaceTransition.faces_regular hp).symm)
  have le₀ : min (min δ₀ (min δ₁ δ₂)) (1 / 2) ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have le₁ : min (min δ₀ (min δ₁ δ₂)) (1 / 2) ≤ δ₁ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have le₂ : min (min δ₀ (min δ₁ δ₂)) (1 / 2) ≤ δ₂ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min (min δ₀ (min δ₁ δ₂)) (1 / 2),min ε₀ (min ε₁ ε₂),
    lt_min (lt_min hδ₀ (lt_min hδ₁ hδ₂)) (by norm_num),min_le_right _ _,
    lt_min hε₀ (lt_min hε₁ hε₂),?_,?_⟩
  · intro Ω closed η hη agree germ
    refine germs Ω closed η (hη.trans_le le₀) agree ?_
    intro q fr near
    refine ⟨(),cthickening_subset_thickening' hδ₀ (hη.trans_le le₀) _ near,?_⟩
    rcases germ q fr near with g|g
    · exact Or.inl (g.mono (min_le_left _ _))
    · exact Or.inr (g.mono (min_le_left _ _))
  · intro P b ε' H le small
    have hb : b ≤ 1 / 4 := by
      have := min_le_right (min δ₀ (min δ₁ δ₂)) (1 / 2)
      linarith
    constructor
    · exact (wall P b ε' (2 * b) H (le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (small.trans_le le₁)
        (fun _ hq w c lt => wall_region_near hb hq w c lt)).2.2
    · exact (cap P b ε' (2 * b) H (le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (small.trans_le le₂)
        (fun _ hq c w lt => cap_region_near hb hq c w lt)).2.2

/-- The radius of the grooves at the two physical faces. -/
def grooveRadius (n : ℕ) : ℝ := (exists_physical_groove_constants n).choose

/-- The tilt of the grooves at the two physical faces. -/
def grooveTilt (n : ℕ) : ℝ := (exists_physical_groove_constants n).choose_spec.choose

theorem grooveRadius_pos (n : ℕ) : 0 < grooveRadius n :=
  (exists_physical_groove_constants n).choose_spec.choose_spec.1

theorem grooveRadius_le (n : ℕ) : grooveRadius n ≤ 1 / 2 :=
  (exists_physical_groove_constants n).choose_spec.choose_spec.2.1

theorem grooveTilt_pos (n : ℕ) : 0 < grooveTilt n :=
  (exists_physical_groove_constants n).choose_spec.choose_spec.2.2.1

/-- Disk recognition for a body grooved at the two physical faces. A closed
body which is the capped handle off a closed metric neighborhood of the
rims of radius less than `grooveRadius n`, and which at each of its
frontier points in that neighborhood is grooved with tilt `grooveTilt n`
along the wall or along the cap, is the image of the closed unit ball
under a global diffeomorphism. The kept face and the profile may change
from point to point. -/
theorem disk_of_physical_grooves {Ω : Set X} (closed : IsClosed Ω) {η : ℝ}
    (hη : η < grooveRadius n)
    (agree : ∀ p, p ∉ cthickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1)))
    (germ : ∀ q ∈ frontier Ω, q ∈ cthickening η (attachingRims (n+1)) →
      GrooveGerm (grooveTilt n) Ω wallFun capFun q ∨
        GrooveGerm (grooveTilt n) Ω capFun wallFun q) :
    ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = Ω :=
  (exists_physical_groove_constants n).choose_spec.choose_spec.2.2.2.1 Ω closed η hη agree germ

section Disks
variable {P : ℝ → ℝ} {b ε : ℝ}

/-- The wall groove of a profile of small tilt and band is a disk. -/
theorem wallGroove_disk (H : GrooveProfile P b ε) (hε : ε ≤ grooveTilt n)
    (hb : 2 * b < grooveRadius n) :
    ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = wallGroove n P :=
  ((exists_physical_groove_constants n).choose_spec.choose_spec.2.2.2.2 P b ε H hε hb).1

/-- The cap groove of a profile of small tilt and band is a disk. -/
theorem capGroove_disk (H : GrooveProfile P b ε) (hε : ε ≤ grooveTilt n)
    (hb : 2 * b < grooveRadius n) :
    ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = capGroove n P :=
  ((exists_physical_groove_constants n).choose_spec.choose_spec.2.2.2.2 P b ε H hε hb).2

end Disks

/-- A band which is admissible for the grooves and fits in a prescribed
neighborhood of the rims. -/
theorem exists_band {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧ 2 * b < grooveRadius n ∧ 2 * b ≤ η := by
  have r := grooveRadius_pos n
  have r' := grooveRadius_le n
  refine ⟨min (grooveRadius n) η / 4,by positivity,?_,?_,?_⟩
  · have := min_le_left (grooveRadius n) η
    linarith
  · have := min_le_left (grooveRadius n) η
    linarith
  · have := min_le_right (grooveRadius n) η
    have := lt_min r hη
    linarith

/-- A subtractive smooth groove along the wall in every neighborhood of
the rims. For every `η > 0` there is a body contained in the capped
handle, containing the two round caps, equal to the capped handle off the
neighborhood of radius `η` of the rims, and equal to the image of the
closed unit ball under a global diffeomorphism. -/
theorem exists_wallGroove {η : ℝ} (hη : 0 < η) :
    ∃ Ω : Set X, Ω ⊆ handleBody (n+1) ∧ {q : X | capFun q ≤ 0} ⊆ Ω ∧
      (∀ p, p ∉ thickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1))) ∧
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = Ω := by
  obtain ⟨b,hb,quarter,small,le⟩ := exists_band (n:=n) hη
  obtain ⟨P,H⟩ := exists_grooveProfile hb (grooveTilt_pos n)
  exact ⟨wallGroove n P,wallGroove_subset P,caps_subset_wallGroove H,
    fun p hp => wallGroove_agree H quarter (fun h => hp (thickening_mono le _ h)),
    wallGroove_disk H le_rfl small⟩

/-- A subtractive smooth groove along the caps in every neighborhood of
the rims. For every `η > 0` there is a body contained in the capped
handle, containing every point of the capped handle which is inside the
wall or off the band of the rim heights, equal to the capped handle off
the neighborhood of radius `η` of the rims, and equal to the image of the
closed unit ball under a global diffeomorphism. -/
theorem exists_capGroove {η : ℝ} (hη : 0 < η) :
    ∃ Ω : Set X, Ω ⊆ handleBody (n+1) ∧
      (∀ q ∈ handleBody (n+1), (q ∈ grooveBand n → wallFun q ≤ 0) → q ∈ Ω) ∧
      (∀ p, p ∉ thickening η (attachingRims (n+1)) → (p ∈ Ω ↔ p ∈ handleBody (n+1))) ∧
      ∃ Z : Ambient ((n+1)+1) ≃ₘ[ℝ] X, Z '' closedBall 0 1 = Ω := by
  obtain ⟨b,hb,quarter,small,le⟩ := exists_band (n:=n) hη
  obtain ⟨P,H⟩ := exists_grooveProfile hb (grooveTilt_pos n)
  exact ⟨capGroove n P,capGroove_subset P,fun _ body wall => mem_capGroove_of_wall H body wall,
    fun p hp => capGroove_agree H quarter (fun h => hp (thickening_mono le _ h)),
    capGroove_disk H le_rfl small⟩

end GentleGroove

/-! ### The source of a handle presentation -/

variable {n : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace ((n+1)+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (((n+1)+1)-1)) N] [T2Space M] [CompactSpace M]
  {f : ImmersedRegion ((n+1)+1) M N}

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is grooved at the two physical
faces: it is the capped handle off a small closed neighborhood of the
rims, and at each of its frontier points there it is grooved with tilt
`grooveTilt n` along the wall or along the cap. -/
theorem StandardHandlePresentation.puncturedPresentation_of_physical_grooves
    (A : StandardHandlePresentation (m:=n+1) f) {η : ℝ} (hη : η < GentleGroove.grooveRadius n)
    (agree : ∀ p, p ∉ cthickening η (attachingRims (n+1)) →
      (p ∈ A.cappedBody ↔ p ∈ handleBody (n+1)))
    (germ : ∀ q ∈ frontier A.cappedBody, q ∈ cthickening η (attachingRims (n+1)) →
      GentleGroove.GrooveGerm (GentleGroove.grooveTilt n) A.cappedBody wallFun capFun q ∨
        GentleGroove.GrooveGerm (GentleGroove.grooveTilt n) A.cappedBody capFun wallFun q) :
    Nonempty (PuncturedPresentation ((n+1)+1) M N) :=
  A.puncturedPresentation_of_disk
    (GentleGroove.disk_of_physical_grooves A.compact_cappedBody.isClosed hη agree germ)

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is the wall groove of a profile of
small tilt and band. -/
theorem StandardHandlePresentation.puncturedPresentation_of_wallGroove
    (A : StandardHandlePresentation (m:=n+1) f) {P : ℝ → ℝ} {b ε : ℝ}
    (H : GentleGroove.GrooveProfile P b ε) (hε : ε ≤ GentleGroove.grooveTilt n)
    (hb : 2 * b < GentleGroove.grooveRadius n)
    (eq : A.cappedBody = GentleGroove.wallGroove n P) :
    Nonempty (PuncturedPresentation ((n+1)+1) M N) :=
  A.puncturedPresentation_of_disk (by
    rw [eq]
    exact GentleGroove.wallGroove_disk H hε hb)

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is the cap groove of a profile of
small tilt and band. -/
theorem StandardHandlePresentation.puncturedPresentation_of_capGroove
    (A : StandardHandlePresentation (m:=n+1) f) {P : ℝ → ℝ} {b ε : ℝ}
    (H : GentleGroove.GrooveProfile P b ε) (hε : ε ≤ GentleGroove.grooveTilt n)
    (hb : 2 * b < GentleGroove.grooveRadius n)
    (eq : A.cappedBody = GentleGroove.capGroove n P) :
    Nonempty (PuncturedPresentation ((n+1)+1) M N) :=
  A.puncturedPresentation_of_disk (by
    rw [eq]
    exact GentleGroove.capGroove_disk H hε hb)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in [``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.near_rims,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.disk_of_physical_grooves,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.wallGroove_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.capGroove_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.exists_wallGroove,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.GentleGroove.exists_capGroove,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_physical_grooves,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_wallGroove,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_capGroove] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
