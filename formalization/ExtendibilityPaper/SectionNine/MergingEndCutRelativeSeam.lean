import ExtendibilityPaper.SectionNine.MergingEndCutRelativeProfile

/-!
# The seam between the rounded middle and a rounded end shell

In a whole-disk cut collar `Φ` the rounded middle and the rounded shell of
end `j` are the nonpositive sets of the two complementary roundings

  `smoothMax (c·b) t V_j`   and   `smoothMax (c·b) (-t) V_j`

of the collar parameter and the wall function (`SeamProfile`). Everything
about the seam follows from these two formulas.

* `SeamProfile.contact_iff`, `contact_eq_cutFace`: the two rounded pieces
  meet, inside the collar, exactly in the flat face `cutFace j`, the part
  `V_j ≤ -c·b` of the central slice.
* `cut_disk_eq_face_union_strip`: the whole cutting disk, the interface of
  the unrounded middle and end, is the flat face together with the annular
  strip `-c·b < V_j ≤ 0` of the central slice.
* `SeamProfile.strip`: no point of that strip is in either rounded piece.
* `SeamProfile.gap`, `collar_subset_pieces_union_cylinder`: a collar point in
  neither rounded piece has `|t| < c·b` and `V_j > -c·b`. So the collar is
  covered by the two rounded pieces and the open cylinder of half-height
  `c·b`, which is inside every cylinder of half-height at least `c·b`, in
  particular `3b/128`.
* `SeamProfile.middle_below`, `shell_above`, `not_shell_below`,
  `not_middle_above`: below `-c·b` the collar is in the middle and not in
  the shell, above `c·b` it is in the shell and not in the middle. These are
  the residual pieces after removing a cylinder: full product slabs.
* `seamProfile_of_roundings`, `seamProfile_of_roundings_narrow`: the actual
  rounded middle `loweredBody χ (b/16)` and the actual shell
  `O \ interior D` of an exact rounded filling have these profiles in every
  cut collar of width `b/32`, and in every cut collar of width `b/48`.
* `cutFace_subset_frontier_filling`: the flat face lies in the frontier of
  the rounded filling, the inner boundary of the shell.
* `cutFace_subset_interior_outer`: the flat face lies in the interior of the
  outer disk, so it does not meet the outer boundary of the shell.
* `SeamProfile.face_germs`: in an adapted collar, over the face, the middle
  is `t ≤ 0` and the shell is `0 ≤ t` on the whole collar interval. The two
  pieces are product collars of their common face in one chart.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-- In the cut collar `Φ` of width `η` the set `Dm` has the profile of the
rounded middle and the set `Sh` the profile of the rounded end shell. -/
structure SeamProfile (j : Bool) (b c η R : ℝ)
    (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d) (Dm Sh : Set (Ambient d)) : Prop where
  middle : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
    (Φ (v,t) ∈ Dm ↔ smoothMax (c*b) t
      (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) ≤ 0)
  shell : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-η) η,
    (Φ (v,t) ∈ Sh ↔ smoothMax (c*b) (-t)
      (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) ≤ 0)

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c

section Collar
variable {j : Bool} {η R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c η R Φ)
include H C

/-- The central slice of a cut collar of any width. -/
theorem collar_center_slice' (hη0 : 0 < η) :
    Φ '' (closedBall 0 R ×ˢ {0}) = (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) ∩ T := by
  have h := C.slice 0 ⟨by linarith,hη0⟩
  rwa [add_zero] at h

/-- The face is the central slice at depth at least `c·b`, in a cut collar
of any width. -/
theorem mem_cutFace_collar' (hη0 : 0 < η) {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ closedBall 0 R) :
    Φ (v,0) ∈ cutFace F i ν hs tube j b c ↔
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b) := by
  constructor
  · intro hx
    obtain ⟨q,-,-,hw⟩ := (mem_cutFace_iff F i ν hs tube H j _).mp hx
    exact hw
  · intro hw
    have hmem : Φ (v,0) ∈ (F.outerBoundaryMap ν hs tube (7*b/16) '' cap i j) ∩ T := by
      rw [← collar_center_slice' F i ν hs tube H C hη0]
      exact ⟨(v,0),⟨hv,rfl⟩,rfl⟩
    obtain ⟨⟨q,hq,hqe⟩,-⟩ := hmem
    exact (mem_cutFace_iff F i ν hs tube H j _).mpr ⟨q,hq,hqe,hw⟩

/-- Every point of the face is a point of the central slice. -/
theorem cutFace_subset_center (hη0 : 0 < η) {x : Ambient d}
    (hx : x ∈ cutFace F i ν hs tube j b c) :
    ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, Φ (v,0) = x ∧
      seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b) := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  obtain ⟨q,hq,rfl,hw⟩ := (mem_cutFace_iff F i ν hs tube H j x).mp hx
  have hT : F.outerBoundaryMap ν hs tube (7*b/16) q ∈ T :=
    mem_tube_of_wall_nonpos F i ν hs tube H j hq (n := 7*b/16)
      (by rw [sub_self,abs_zero]; positivity) (hw.trans (by linarith))
  have hmem : F.outerBoundaryMap ν hs tube (7*b/16) q ∈ Φ '' (closedBall 0 R ×ˢ {0}) := by
    rw [collar_center_slice' F i ν hs tube H C hη0]
    exact ⟨⟨q,hq,rfl⟩,hT⟩
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,heq⟩ := hmem
  obtain rfl : t = 0 := ht
  exact ⟨v,hv,heq,by rw [heq]; exact hw⟩

/-- **The cutting disk is the flat face and the rim strip.** -/
theorem cut_disk_eq_face_union_strip (hη0 : 0 < η) :
    Φ '' (closedBall 0 R ×ˢ {0}) = cutFace F i ν hs tube j b c ∪
      {x | ∃ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, Φ (v,0) = x ∧
        -(c*b) < seamWall F outN outTube (F.boundaryMap '' rim i j) b x} := by
  ext x
  constructor
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain rfl : t = 0 := ht
    by_cases hw : seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b)
    · exact Or.inl ((mem_cutFace_collar' F i ν hs tube H C hη0 hv).mpr hw)
    · exact Or.inr ⟨v,hv,rfl,not_le.mp hw⟩
  · rintro (hx | ⟨v,hv,rfl,-⟩)
    · obtain ⟨v,hv,rfl,-⟩ := cutFace_subset_center F i ν hs tube H C hη0 hx
      exact ⟨(v,0),⟨hv,rfl⟩,rfl⟩
    · exact ⟨(v,0),⟨hv,rfl⟩,rfl⟩

omit C in
/-- The flat face lies in the interior of the outer disk of its end. -/
theorem cutFace_subset_interior_outer {O : Set (Ambient d)}
    (buf : cthickening b (capImage F i j) ⊆ O) :
    cutFace F i ν hs tube j b c ⊆ interior O := by
  have hb := H.hb
  have hbs := H.hbs
  intro x hx
  obtain ⟨q,hq,rfl,-⟩ := (mem_cutFace_iff F i ν hs tube H j x).mp hx
  have hns : |7*b/16| < s := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hdist : infDist (ray (q,7*b/16)) (capImage F i j) = |7*b/16| :=
    infDist_normalTube_capImage F i j outN outTube hq hns
  rw [abs_of_pos (by positivity)] at hdist
  have hthick : ray (q,7*b/16) ∈ thickening b (capImage F i j) :=
    (mem_thickening_iff_infDist_lt (capImage_nonempty F i j)).mpr (by rw [hdist]; linarith)
  exact interior_maximal ((thickening_subset_cthickening _ _).trans buf) isOpen_thickening hthick

/-- **The flat face lies in the inner boundary of the shell**: the frontier
of the rounded filling. -/
theorem cutFace_subset_frontier_filling (hη0 : 0 < η) (hη : η ≤ b/32) (hc : c ≤ 1/128)
    {O I₁ D : Set (Ambient d)} (buf : cthickening b (capImage F i j) ⊆ O)
    (E : EndExact F i ν hs tube j b c I₁ D) :
    cutFace F i ν hs tube j b c ⊆ frontier D := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  intro x hx
  obtain ⟨v,hv,rfl,hw⟩ := cutFace_subset_center F i ν hs tube H C hη0 hx
  have h0 : (0:ℝ) ∈ Ioo (-η) η := ⟨by linarith,hη0⟩
  have hcont : ContinuousAt (fun t : ℝ => Φ (v,t)) 0 := by
    have hΦ : ContinuousAt Φ (v,0) :=
      (C.smooth.continuousOn.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,h0⟩))
    exact hΦ.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨?_,fun hint => ?_⟩
  · rw [mem_closure_iff_nhds]
    intro N hN
    have hev : ∀ᶠ t in 𝓝[<] (0:ℝ), Φ (v,t) ∈ N :=
      (hcont.eventually hN).filter_mono nhdsWithin_le_nhds
    have hneg : ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ioo (-η) 0 := Ioo_mem_nhdsLT (by linarith)
    obtain ⟨t,htN,htI⟩ := (hev.and hneg).exists
    have ht : t ∈ Ioo (-η) η := ⟨htI.1,by linarith [htI.2]⟩
    have hin : Φ (v,t) ∈ interior D :=
      (filling_interior_iff F i ν hs tube H j C hη hc buf E hv ht).mpr
        (lt_of_lt_of_le (by linarith [htI.2]) (le_smoothMax_left pos _ _))
    exact ⟨Φ (v,t),htN,interior_subset hin⟩
  · have h := (filling_interior_iff F i ν hs tube H j C hη hc buf E hv h0).mp hint
    rw [neg_zero] at h
    exact (not_le.mpr h) ((smoothMax_zero_left_nonpos_iff pos).mpr hw)

end Collar

/-! ### Consequences of the two profiles -/

namespace SeamProfile
variable {j : Bool} {η R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  {Dm Sh : Set (Ambient d)} (C : CutCollar F i ν hs tube j b c η R Φ)
  (P : SeamProfile F i ν hs tube j b c η R Φ Dm Sh)
include H C P

/-- The rounded pieces meet exactly at the flat part of the central slice. -/
theorem contact_iff {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) :
    (Φ (v,t) ∈ Dm ∧ Φ (v,t) ∈ Sh) ↔
      t = 0 ∧ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) ≤ -(c*b) := by
  rw [P.middle v hv t ht,P.shell v hv t ht]
  exact CutReassembly.rounded_inter_iff (mul_pos H.hc0 H.hb)

/-- **Inside the collar the two rounded pieces meet exactly in the flat
face.** -/
theorem contact_eq_cutFace (hη0 : 0 < η) :
    (Dm ∩ Sh) ∩ Φ '' (closedBall 0 R ×ˢ Ioo (-η) η) = cutFace F i ν hs tube j b c := by
  have pos := mul_pos H.hc0 H.hb
  have h0 : (0:ℝ) ∈ Ioo (-η) η := ⟨by linarith,hη0⟩
  ext x
  constructor
  · rintro ⟨⟨hm,hsh⟩,⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    obtain ⟨rfl,hw⟩ := (contact_iff F i ν hs tube H C P hv ht).mp ⟨hm,hsh⟩
    exact (mem_cutFace_collar' F i ν hs tube H C hη0 hv).mpr hw
  · intro hx
    obtain ⟨v,hv,rfl,hw⟩ := cutFace_subset_center F i ν hs tube H C hη0 hx
    exact ⟨(contact_iff F i ν hs tube H C P hv h0).mpr ⟨rfl,hw⟩,(v,0),⟨hv,h0⟩,rfl⟩

/-- A collar point in neither rounded piece is in the open box of
half-height `c·b` across the cut and depth `c·b` at the wall. -/
theorem gap {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (hm : Φ (v,t) ∉ Dm) (hsh : Φ (v,t) ∉ Sh) :
    |t| < c*b ∧ -(c*b) < seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) :=
  CutReassembly.gap_of_halfPlane (mul_pos H.hc0 H.hb)
    (C.wall_nonpos F i ν hs tube H.hc0 H.hb hv ht)
    (fun h => hm ((P.middle v hv t ht).mpr h)) (fun h => hsh ((P.shell v hv t ht).mpr h))

/-- **The collar is covered by the two rounded pieces and the open cylinder
of half-height `c·b`.** -/
theorem collar_subset_pieces_union_cylinder :
    Φ '' (closedBall 0 R ×ˢ Ioo (-η) η) ⊆
      (Dm ∪ Sh) ∪ Φ '' (closedBall 0 R ×ˢ Ioo (-(c*b)) (c*b)) := by
  rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
  by_cases hm : Φ (v,t) ∈ Dm
  · exact Or.inl (Or.inl hm)
  by_cases hsh : Φ (v,t) ∈ Sh
  · exact Or.inl (Or.inr hsh)
  exact Or.inr ⟨(v,t),⟨hv,abs_lt.mp (gap F i ν hs tube H C P hv ht hm hsh).1⟩,rfl⟩

/-- Below the rounding strip the collar is in the middle. -/
theorem middle_below {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (hlow : t ≤ -(c*b)) : Φ (v,t) ∈ Dm := by
  have pos := mul_pos H.hc0 H.hb
  rw [P.middle v hv t ht]
  exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith)
    (C.wall_nonpos F i ν hs tube H.hc0 H.hb hv ht) (Or.inl hlow)

/-- Above the rounding strip the collar is in the shell. -/
theorem shell_above {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (hhigh : c*b ≤ t) : Φ (v,t) ∈ Sh := by
  have pos := mul_pos H.hc0 H.hb
  rw [P.shell v hv t ht]
  exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith)
    (C.wall_nonpos F i ν hs tube H.hc0 H.hb hv ht) (Or.inl (by linarith))

/-- No collar point below the cut is in the shell. -/
theorem not_shell_below {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (hneg : t < 0) : Φ (v,t) ∉ Sh := by
  have pos := mul_pos H.hc0 H.hb
  intro hmem
  have h := (P.shell v hv t ht).mp hmem
  linarith [(le_smoothMax_left pos (-t) _).trans h]

/-- No collar point above the cut is in the middle. -/
theorem not_middle_above {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) (hpos : 0 < t) : Φ (v,t) ∉ Dm := by
  have pos := mul_pos H.hc0 H.hb
  intro hmem
  have h := (P.middle v hv t ht).mp hmem
  linarith [(le_smoothMax_left pos t _).trans h]

/-- No point of the rim strip of the cutting disk is in a rounded piece. -/
theorem strip (hη0 : 0 < η) {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R)
    (hw : -(c*b) < seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0))) :
    Φ (v,0) ∉ Dm ∧ Φ (v,0) ∉ Sh := by
  have pos := mul_pos H.hc0 H.hb
  have h0 : (0:ℝ) ∈ Ioo (-η) η := ⟨by linarith,hη0⟩
  constructor
  · intro hmem
    have h := (P.middle v hv 0 h0).mp hmem
    exact (not_le.mpr hw) ((smoothMax_zero_left_nonpos_iff pos).mp h)
  · intro hmem
    have h := (P.shell v hv 0 h0).mp hmem
    rw [neg_zero] at h
    exact (not_le.mpr hw) ((smoothMax_zero_left_nonpos_iff pos).mp h)

/-- **Both germs at the common face in an adapted collar.** Over the flat
face the middle is the lower half and the shell the upper half of the whole
collar interval. -/
theorem face_germs (hη : η = b/48) (hc : c ≤ 1/128)
    (A : WallConstant F i ν hs tube j b (b/48) (b/24) R Φ)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R)
    (hw : seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b)) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) :
    (Φ (v,t) ∈ Dm ↔ t ≤ 0) ∧ (Φ (v,t) ∈ Sh ↔ 0 ≤ t) := by
  subst hη
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hwt : seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) ≤ -(c*b) := by
    by_cases h : -(b/24) ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ∨
        -(b/24) ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))
    · rw [A v hv t ht h]
      exact hw
    · rw [not_or,not_le,not_le] at h
      linarith [h.2]
  rw [P.middle v hv t ht,P.shell v hv t ht]
  refine ⟨CutReassembly.rounded_iff_of_low pos hwt,?_⟩
  rw [CutReassembly.rounded_iff_of_low pos hwt]
  constructor <;> intro h <;> linarith

end SeamProfile

/-! ### The actual rounded pieces -/

section Actual
variable {j : Bool} {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
include H

/-- **The seam profile of the actual rounded pieces** in a cut collar of
width `b/32`. -/
theorem seamProfile_of_roundings (C : CutCollar F i ν hs tube j b c (b/32) R Φ)
    (hc : c ≤ 1/128) {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) {O I₁ D : Set (Ambient d)}
    (buf : cthickening b (capImage F i j) ⊆ O) (E : EndExact F i ν hs tube j b c I₁ D) :
    SeamProfile F i ν hs tube j b c (b/32) R Φ (loweredBody F i ν hs tube b c χ (b/16))
      (O \ interior D) :=
  ⟨fun _ hv _ ht => lowered_iff_rounded_wide F i ν hs tube H j C hc bound sel hv ht,
    fun _ hv _ ht => shell_iff_rounded_in_collar F i ν hs tube H j C le_rfl hc buf E hv ht⟩

/-- The same in a cut collar of width `b/48`, in particular an adapted
one. -/
theorem seamProfile_of_roundings_narrow (C : CutCollar F i ν hs tube j b c (b/48) R Φ)
    (hc : c ≤ 1/128) {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) {O I₁ D : Set (Ambient d)}
    (buf : cthickening b (capImage F i j) ⊆ O) (E : EndExact F i ν hs tube j b c I₁ D) :
    SeamProfile F i ν hs tube j b c (b/48) R Φ (loweredBody F i ν hs tube b c χ (b/16))
      (O \ interior D) :=
  ⟨fun _ hv _ ht => lowered_iff_rounded_in_collar F i ν hs tube H bound sel C hv ht,
    fun _ hv _ ht => shell_iff_rounded_in_collar F i ν hs tube H j C
      (by linarith [H.hb] : b/48 ≤ b/32) hc buf E hv ht⟩

end Actual

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cut_disk_eq_face_union_strip,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutFace_subset_interior_outer,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.cutFace_subset_frontier_filling,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.SeamProfile.contact_eq_cutFace,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.SeamProfile.collar_subset_pieces_union_cylinder,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.SeamProfile.strip,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.SeamProfile.face_germs,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.seamProfile_of_roundings,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.seamProfile_of_roundings_narrow] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
