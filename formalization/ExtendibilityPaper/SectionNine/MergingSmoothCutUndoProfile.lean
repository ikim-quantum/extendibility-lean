import ExtendibilityPaper.SectionNine.MergingSmoothCutUndoCollar
import ExtendibilityPaper.SectionNine.MergingCentralRounding

/-!
# The exact rounded profile of the physical middle disk in a cut collar

The rounded middle of the merging tube is the lowered body
`loweredBody χ (b/16)`, a smooth disk. Inside any whole-disk cut collar of
width `b/48` it is described by one formula in the two physical functions:

* `lowered_iff_rounded_in_collar`: a collar point `Φ (v,t)` is in the rounded
  middle exactly when `smoothMax (c·b) t (V_j (Φ (v,t))) ≤ 0`, where `t` is
  the collar parameter, i.e. the height `U + b/16` measured from the cut.
  This holds on the whole closed disk times the whole interval, not only
  near the rim: away from the rim the selector of the lowering is one and
  the smooth maximum is the height.

In an adapted collar the wall function may be evaluated on the central
slice:

* `rounded_profile_eq`: for every level `L` with `|L| ≤ b/96` the rounding
  function `smoothMax (c·b) (t - L) (V_j (Φ (v,t)))` of the cut at level `L`
  equals `smoothMax (c·b) (t - L) (V_j (Φ (v,0)))`.
* `lowered_iff_profile`: the rounded middle is
  `smoothMax (c·b) t (V_j (Φ (v,0))) ≤ 0` in the adapted collar. The profile
  depends on the disk variable only through the central wall value, so
  translation of the collar parameter carries it to the rounding of the cut
  at any other level.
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

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c
include H

/-- A tube point over a cap is far from the rim of the other cap. -/
theorem far_other_rim_of_cap (j : Bool) {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (hn0 : 0 < n) (hn : n ≤ b/2) :
    5*b/8 ≤ infDist (F.outerBoundaryMap ν hs tube n q) (F.boundaryMap '' rim i (!j)) := by
  have hb := H.hb
  have hbs := H.hbs
  have near : dist (F.outerBoundaryMap ν hs tube n q) (F.boundaryMap q) = n :=
    (F.toImmersedRegion.normalTube_dist outN q n).trans (abs_of_pos hn0)
  apply (le_infDist (physical_rim_nonempty F i H.dim (!j))).mpr
  intro y hy
  have hc := rimImage_subset_capImage F i (!j) hy
  have sep : s ≤ dist (F.boundaryMap q) y := by
    cases j
    · exact H.sep _ ⟨q,hq,rfl⟩ _ hc
    · exact dist_comm y _ ▸ H.sep _ hc _ ⟨q,hq,rfl⟩
  have tri := dist_triangle y (F.outerBoundaryMap ν hs tube n q) (F.boundaryMap q)
  rw [near,dist_comm y (F.outerBoundaryMap ν hs tube n q),dist_comm y (F.boundaryMap q)] at tri
  linarith

/-- Far from a rim its wall function is below the top function by the whole
rounding width. -/
theorem wall_add_le_top_of_far {k : Bool} {x : Ambient d}
    (far : 5*b/8 ≤ infDist x (F.boundaryMap '' rim i k)) :
    seamWall F outN outTube (F.boundaryMap '' rim i k) b x + c*b ≤
      seamTop F outN outTube b x := by
  have hb := H.hb
  have sq := mul_self_le_mul_self (show 0 ≤ 5*b/8 by positivity) far
  rw [seamWall,seamTop,trenchFunction,div_add' _ _ _ hb.ne',div_le_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right H.hc1 (sq_nonneg b)]

/-- **The rounded middle in a cut collar.** On the whole collar the lowered
body is the nonpositive set of the smooth maximum of the collar parameter
and the wall function. -/
theorem lowered_iff_rounded_in_collar {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ) {j : Bool} {R : ℝ}
    {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
    (C : CutCollar F i ν hs tube j b c (b/48) R Φ)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/48)) (b/48)) :
    Φ (v,t) ∈ loweredBody F i ν hs tube b c χ (b/16) ↔
      smoothMax (c*b) t (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) ≤ 0 := by
  have hb := H.hb
  have hbs := H.hbs
  have pos := mul_pos H.hc0 hb
  have hmem : Φ (v,t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
    rw [← C.slice t ht]
    exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
  obtain ⟨⟨q,hq,hqe⟩,hT⟩ := hmem
  have hn0 : 0 < 7*b/16 + t := by linarith [ht.1]
  have hnb : 7*b/16 + t ≤ b/2 := by linarith [ht.2]
  have hx : Φ (v,t) ∈ thickening s (range F.boundaryMap) := by
    rw [← hqe]
    exact mem_thickening_iff.mpr ⟨_,mem_range_self q,
      ((F.toImmersedRegion.normalTube_dist outN q (7*b/16 + t)).trans
        (abs_of_pos hn0)).trans_lt (by linarith)⟩
  have hU := C.height v t ht
  have hVj := C.wall_nonpos F i ν hs tube H.hc0 hb hv ht
  have far : 5*b/8 ≤ infDist (Φ (v,t)) (F.boundaryMap '' rim i (!j)) := by
    rw [← hqe]
    exact far_other_rim_of_cap F i ν hs tube H j hq hn0 hnb
  have hother := wall_add_le_top_of_far F i ν hs tube H far
  rw [hU] at hother
  have walls : ∀ k, seamWall F outN outTube (F.boundaryMap '' rim i k) b
      (F.outerBoundaryMap ν hs tube (7*b/16 + t) q) ≤ b/32 := by
    intro k
    rw [hqe]
    by_cases hk : k = j
    · subst hk
      linarith
    · have e : k = !j := by cases j <;> cases k <;> simp_all
      subst e
      linarith [ht.2]
  have hχ : χ (Φ (v,t)) = 1 := by
    have h1 := (sel q (7*b/16 + t) (by
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2]) walls).1 ⟨j,hq⟩
    rw [hqe] at h1
    exact h1.self_of_nhds
  rw [mem_loweredBody_iff_of_tube F i ν hs tube H bound
    (show b/16 ∈ Icc 0 (b/16) from ⟨by positivity,le_rfl⟩) hx]
  have ha : b/16 * χ (Φ (v,t)) = b/16 := by rw [hχ,mul_one]
  have hlwo : loweredWall F i ν hs tube b c (fun y => b/16*χ y) (!j) (Φ (v,t)) =
      seamTop F outN outTube b (Φ (v,t)) + b/16 * χ (Φ (v,t)) := by
    apply smoothMax_of_le pos
    change seamWall F outN outTube (F.boundaryMap '' rim i (!j)) b (Φ (v,t)) + c*b ≤
      seamTop F outN outTube b (Φ (v,t)) + b/16 * χ (Φ (v,t))
    rw [ha,hU]
    linarith
  have hlwj : seamTop F outN outTube b (Φ (v,t)) + b/16 * χ (Φ (v,t)) ≤
      loweredWall F i ν hs tube b c (fun y => b/16*χ y) j (Φ (v,t)) := le_smoothMax_left pos _ _
  have htop : loweredTop F i ν hs tube b c (fun y => b/16*χ y) (Φ (v,t)) =
      loweredWall F i ν hs tube b c (fun y => b/16*χ y) j (Φ (v,t)) := by
    unfold loweredTop
    cases j
    · rw [Bool.not_false] at hlwo
      exact max_eq_left (by rw [hlwo]; exact hlwj)
    · rw [Bool.not_true] at hlwo
      exact max_eq_right (by rw [hlwo]; exact hlwj)
  rw [htop]
  have harg : seamTop F outN outTube b (Φ (v,t)) + b/16 * χ (Φ (v,t)) = t := by
    rw [hU,ha]
    ring
  change smoothMax (c*b) (seamTop F outN outTube b (Φ (v,t)) + b/16 * χ (Φ (v,t)))
    (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) ≤ 0 ↔ _
  rw [harg]

section Adapted
variable {j : Bool} {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (A : WallConstant F i ν hs tube j b (b/48) (b/24) R Φ)
include A

/-- **Rounding functions in an adapted collar.** The rounding function of
the cut at level `L` may be computed with the wall value on the central
slice. -/
theorem rounded_profile_eq (hc : c ≤ 1/128) {v : normalHyperplane (capAxis i j)}
    (hv : v ∈ closedBall 0 R) {t : ℝ} (ht : t ∈ Ioo (-(b/48)) (b/48)) {L : ℝ}
    (hL : |L| ≤ b/96) :
    smoothMax (c*b) (t - L) (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) =
      smoothMax (c*b) (t - L)
        (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0))) := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have hcb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  obtain ⟨Llo,Lhi⟩ := abs_le.mp hL
  by_cases h : -(b/24) ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ∨
      -(b/24) ≤ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))
  · rw [A v hv t ht h]
  · rw [not_or,not_le,not_le] at h
    rw [smoothMax_of_le pos (by linarith [h.2,ht.1]),smoothMax_of_le pos (by linarith [h.1,ht.1])]

/-- **The rounded middle in an adapted collar.** -/
theorem lowered_iff_profile (hc : c ≤ 1/128) {χ : Ambient d → ℝ} (bound : ∀ y,χ y ∈ Icc 0 1)
    (sel : SelectsCutCaps F i ν hs tube b χ)
    (C : CutCollar F i ν hs tube j b c (b/48) R Φ)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/48)) (b/48)) :
    Φ (v,t) ∈ loweredBody F i ν hs tube b c χ (b/16) ↔
      smoothMax (c*b) t (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0))) ≤ 0 := by
  have hb := H.hb
  rw [lowered_iff_rounded_in_collar F i ν hs tube H bound sel C hv ht]
  have h := rounded_profile_eq F i ν hs tube H A hc hv ht (L := 0)
    (by rw [abs_zero]; positivity)
  simp only [sub_zero] at h
  rw [h]

end Adapted

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lowered_iff_rounded_in_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.rounded_profile_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lowered_iff_profile] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
