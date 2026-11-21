import ExtendibilityPaper.SectionNine.MergingTwoCutRelativeFaces
import ExtendibilityPaper.SectionNine.MergingEndRoundingComparison

/-!
# The exact profile of a rounded end shell in a cut collar

The rounded filling `D` of end `j` is described exactly on the whole end
window by the planar shear of the end profile (`EndExact`). Every point of a
whole-disk cut collar of width `b/32` is in that window, and there the
height is so far below the old top that the profile reduces to the reflected
rounding of the cut.

* `EndExact`: the interior of the filling is the strict sublevel of the end
  profile on the window and the interior of the original filling off it.
* `exists_end_rounding_exact`: the rounded filling of
  `exists_end_rounding_comparison`, with the `EndRounding` comparison and the
  exact description together. It can be used in place of that theorem.
* `collar_mem_window`: every point of a cut collar of width `b/32` over the
  closed disk is in the end window.
* `shell_iff_rounded_in_collar`: on the whole closed disk times `(-b/32,b/32)`
  the shell `O \ interior D` is the nonpositive set of
  `smoothMax (c·b) (-t) (V_j (Φ (v,t)))`, the rounding of the end quadrant.
* `lowered_iff_rounded_wide`: the corresponding statement for the rounded
  middle on the same wide collar, extending `lowered_iff_rounded_in_collar`
  from width `b/48`.

The two formulas hold on a collar which contains the cylinders cut at
heights `±3b/128`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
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

/-- The filling `D` of end `j` is exactly the rounded indentation of the
original filling `I₀`: on the end window its interior is the strict sublevel
of the end profile in the height and wall functions, and off the window it
is the interior of `I₀`. -/
structure EndExact (j : Bool) (b c : ℝ) (I₀ D : Set (Ambient d)) : Prop where
  window : ∀ x ∈ cutEndWindow F i ν hs tube j b, (x ∈ interior D ↔
    smoothMin (c*b) (seamTop F outN outTube b x + b/16)
      (smoothMax (c*b) (seamTop F outN outTube b x)
        (-seamWall F outN outTube (F.boundaryMap '' rim i j) b x)) < 0)
  outside : ∀ x, x ∉ cutEndWindow F i ν hs tube j b → (x ∈ interior D ↔ x ∈ interior I₀)

variable {b c ρ : ℝ} (H : TubeData F i ν s b c) (j : Bool) (hρ : 0 < ρ)
local notation "U" => seamTop F outN outTube b
local notation "V" => seamWall F outN outTube (F.boundaryMap '' rim i j) b
local notation "W" => cutEndWindow F i ν hs tube j b
local notation "faceF" => faceFunction F i j (b/2) ρ (half_pos H.hb) hρ
local notation "I₀" => faceBody F i j (b/2) ρ (half_pos H.hb) hρ
local notation "T" => roundedTubeBody F i ν hs tube b c

include H in
/-- **The rounded filling with its comparison and its exact description.** -/
theorem exists_end_rounding_exact (small : ρ ≤ b/2/16384) (hc : c ≤ 1/128)
    (I : SmoothDiskEmbedding d) (init : I.image = I₀) {O : Set (Ambient d)}
    (buf : cthickening b (capImage F i j) ⊆ O) (front : frontier I₀ = {y | faceF y = b/2}) :
    ∃ D : SmoothDiskEmbedding d, EndRounding F i ν hs tube j b c O I.image D.image ∧
      EndExact F i ν hs tube j b c I₀ D.image := by
  have hb := H.hb
  have bs := H.hbs
  have he : 0 < c*b := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have wide : 8*(c*b) ≤ b/16 := by linarith
  have inside := interior_faceBody_of_frontier F i ν H j hρ front
  have outer : W ⊆ O := (cutEndWindow_subset_cthickening F i ν hs tube H j).trans buf
  obtain ⟨D,sub,onW,offW⟩ := exists_rounded_end_exact F i ν hs tube H j hρ small hc I init inside
  have rEq (x : Ambient d) := reentrantTrench_eq_neg_smoothMax F outN outTube
    (F.boundaryMap '' rim i j) b c x
  refine ⟨D,?_,⟨onW,offW⟩⟩
  rw [init]
  refine ⟨init ▸ sub,?_,?_,?_⟩
  · rintro x ⟨xO,xD⟩
    by_cases hit : x ∈ W
    · rw [physicalCutEnd_on_window F i ν hs tube H j hρ buf inside front small hc hit,rEq x]
      have kept := (roundedEnd_planar (u := U x) (v := V x) he wide).1
        (not_lt.mp fun h => xD ((onW x hit).mpr h))
      exact ⟨by linarith [kept.1],by linarith [kept.2]⟩
    · exact (physicalCutEnd_of_not_window F i ν hs tube H j hit).mpr
        ⟨xO,fun h => xD ((offW x hit).mpr h)⟩
  · intro x phys gone
    by_cases hit : x ∈ W
    · obtain ⟨above,mat⟩ := (physicalCutEnd_on_window F i ν hs tube H j hρ buf inside front
        small hc hit).mp phys
      rw [rEq x] at mat
      have filled : x ∈ interior D.image := by
        by_contra no
        exact gone ⟨outer hit,no⟩
      obtain ⟨nearCut,wallLow,wallHigh⟩ := (roundedEnd_planar (u := U x) (v := V x) he wide).2
        (by linarith) (by linarith) ((onW x hit).mp filled)
      obtain ⟨q,hq,n,hn,eq,_⟩ := hit
      have ns : |n| < s := abs_lt.mpr ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩
      have height : U x = n-b/2 := eq ▸ congrArg (fun z : ℝ => z-b/2)
        (F.signedNormalHeight_normalTube outN outTube q n ns)
      exact ⟨q,hq,n,eq,by linarith,by linarith,wallLow,wallHigh⟩
    · have shell := (physicalCutEnd_of_not_window F i ν hs tube H j hit).mp phys
      exact (gone ⟨shell.1,fun h => shell.2 ((offW x hit).mp h)⟩).elim
  · intro q hq n hn hv
    obtain ⟨nlo,nhi⟩ := abs_lt.mp hn
    have ns : |n| < s := abs_lt.mpr ⟨by linarith,by linarith⟩
    have height : U (ray (q,n)) = n-b/2 := congrArg (fun z : ℝ => z-b/2)
      (F.signedNormalHeight_normalTube outN outTube q n ns)
    have hit : ray (q,n) ∈ W := mem_cutEndWindow_of_cap F i ν hs tube H j hq
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith [(abs_lt.mp hv).2])
    have op := (exists_endSelector F i ν hs tube H j).1
    have wd := endWindow_data F i ν hs tube H j hρ hit small
    have con := continuousAt_seam F i ν hs tube H j wd.1
    have hu : |U (ray (q,n))+b/16| < c*b := by
      rw [height]
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    filter_upwards [op.mem_nhds hit,(con.1.add continuousAt_const).abs.eventually (gt_mem_nhds hu),
      con.2.abs.eventually (gt_mem_nhds hv)] with y hy uy vy
    have seam := (cutEndShear_at_seams he wide (u := U y) (v := V y) (le_of_lt vy)).2 (le_of_lt uy)
    rw [cutEndShear_profile] at seam
    rw [← seam]
    change (y ∈ O ∧ ¬y ∈ interior D.image) ↔ _
    rw [and_iff_right (outer hy),onW y hy,not_lt,neg_nonpos]

section Collar
variable {η R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c η R Φ) (hη : η ≤ b/32)
include H C hη

/-- A collar point over the closed disk, as a point of the raised cap. -/
theorem collar_point {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) :
    ∃ q ∈ interior (cap i j), ray (q,7*b/16 + t) = Φ (v,t) ∧ Φ (v,t) ∈ T := by
  have hmem : Φ (v,t) ∈ (F.outerBoundaryMap ν hs tube (7*b/16 + t) '' cap i j) ∩ T := by
    rw [← C.slice t ht]
    exact ⟨(v,t),⟨hv,rfl⟩,rfl⟩
  obtain ⟨⟨q,hq,hqe⟩,hT⟩ := hmem
  have ht32 : |t| ≤ b/32 := (abs_lt.mpr ht).le.trans hη
  have noRim : q ∈ rim i j → False := fun hr =>
    not_mem_tube_of_rim F i ν hs tube H j hr ht32 (hqe ▸ hT)
  have hoc : q ∈ cutOpenCap i j := by
    cases j
    · exact lt_of_le_of_ne hq (fun eq => noRim eq)
    · exact lt_of_le_of_ne hq (fun eq => noRim eq.symm)
  exact ⟨q,interior_maximal (cutOpenCap_subset i j) (isOpen_cutOpenCap i j) hoc,hqe,hT⟩

/-- Every collar point over the closed disk is in the end window. -/
theorem collar_mem_window {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) : Φ (v,t) ∈ W := by
  have hb := H.hb
  obtain ⟨q,hq,hqe,-⟩ := collar_point F i ν hs tube H j C hη hv ht
  refine ⟨q,hq,7*b/16 + t,?_,hqe,?_⟩
  · rw [abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  · linarith [C.wall_nonpos F i ν hs tube H.hc0 hb hv ht]

/-- **The rounded shell in a cut collar.** On the whole collar the shell is
the nonpositive set of the smooth maximum of the reflected collar parameter
and the wall function. -/
theorem shell_iff_rounded_in_collar (hc : c ≤ 1/128) {O I₁ D : Set (Ambient d)}
    (buf : cthickening b (capImage F i j) ⊆ O) (E : EndExact F i ν hs tube j b c I₁ D)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) :
    Φ (v,t) ∈ O \ interior D ↔
      smoothMax (c*b) (-t) (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) ≤ 0 := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hW := collar_mem_window F i ν hs tube H j C hη hv ht
  have hO : Φ (v,t) ∈ O := buf (cutEndWindow_subset_cthickening F i ν hs tube H j hW)
  have hU := C.height v t ht
  have hV := C.wall_nonpos F i ν hs tube H.hc0 hb hv ht
  have hmax : smoothMax (c*b) (seamTop F outN outTube b (Φ (v,t)))
      (-seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) =
      -seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t)) := by
    apply smoothMax_of_ge pos
    rw [hU]
    linarith [ht.2]
  have harg : seamTop F outN outTube b (Φ (v,t)) + b/16 = t := by
    rw [hU]
    ring
  have key := E.window (Φ (v,t)) hW
  rw [hmax,harg] at key
  change (Φ (v,t) ∈ O ∧ ¬Φ (v,t) ∈ interior D) ↔ _
  rw [and_iff_right hO,key,not_lt,smoothMin,neg_neg,neg_nonneg]

/-- The interior of the rounded filling in a cut collar. -/
theorem filling_interior_iff (hc : c ≤ 1/128) {O I₁ D : Set (Ambient d)}
    (buf : cthickening b (capImage F i j) ⊆ O) (E : EndExact F i ν hs tube j b c I₁ D)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-η) η) :
    Φ (v,t) ∈ interior D ↔
      0 < smoothMax (c*b) (-t)
        (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) := by
  have hW := collar_mem_window F i ν hs tube H j C hη hv ht
  have hO : Φ (v,t) ∈ O := buf (cutEndWindow_subset_cthickening F i ν hs tube H j hW)
  have key := shell_iff_rounded_in_collar F i ν hs tube H j C hη hc buf E hv ht
  rw [← not_le,← key]
  constructor
  · intro hint hsh
    exact hsh.2 hint
  · intro hn
    by_contra hnot
    exact hn ⟨hO,hnot⟩

end Collar

section Wide
variable {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c (b/32) R Φ)
include H C

/-- **The rounded middle on the wide collar.** -/
theorem lowered_iff_rounded_wide (hc : c ≤ 1/128) {χ : Ambient d → ℝ}
    (bound : ∀ y,χ y ∈ Icc 0 1) (sel : SelectsCutCaps F i ν hs tube b χ)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/32)) (b/32)) :
    Φ (v,t) ∈ loweredBody F i ν hs tube b c χ (b/16) ↔
      smoothMax (c*b) t (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) ≤ 0 := by
  have hb := H.hb
  have hbs := H.hbs
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hV := C.wall_nonpos F i ν hs tube H.hc0 hb hv ht
  by_cases hin : t ∈ Ioo (-(b/48)) (b/48)
  · exact lowered_iff_rounded_in_collar F i ν hs tube H bound sel
      (C.mono F i ν hs tube (by linarith : b/48 ≤ b/32)) hv hin
  · rcases le_or_gt t (-(b/48)) with hlow | hhigh
    · -- deep below the cut: both sides hold
      refine iff_of_true ?_ (CutReassembly.smoothMax_nonpos_of_deep pos (by linarith) hV
        (Or.inl (by linarith)))
      obtain ⟨q,hq,hqe,-⟩ := collar_point F i ν hs tube H j C le_rfl hv ht
      have hn0 : 0 < 7*b/16 + t := by linarith [ht.1]
      have hnb : 7*b/16 + t ≤ b/2 := by linarith [ht.2]
      have hx : Φ (v,t) ∈ thickening s (range F.boundaryMap) := by
        rw [← hqe]
        exact mem_thickening_iff.mpr ⟨_,mem_range_self q,
          ((F.toImmersedRegion.normalTube_dist outN q (7*b/16 + t)).trans
            (abs_of_pos hn0)).trans_lt (by linarith)⟩
      have hU := C.height v t ht
      have far : 5*b/8 ≤ infDist (Φ (v,t)) (F.boundaryMap '' rim i (!j)) := by
        rw [← hqe]
        exact far_other_rim_of_cap F i ν hs tube H j (interior_subset hq) hn0 hnb
      have hother := wall_add_le_top_of_far F i ν hs tube H far
      rw [hU] at hother
      rw [mem_loweredBody_iff_of_tube F i ν hs tube H bound
        (show b/16 ∈ Icc 0 (b/16) from ⟨by positivity,le_rfl⟩) hx]
      have hχ := bound (Φ (v,t))
      have hup : seamTop F outN outTube b (Φ (v,t)) + b/16 * χ (Φ (v,t)) ≤ -(c*b) := by
        rw [hU]
        nlinarith [mul_le_mul_of_nonneg_left hχ.2 (show (0:ℝ) ≤ b/16 by positivity)]
      have each : ∀ k, loweredWall F i ν hs tube b c (fun y => b/16*χ y) k (Φ (v,t)) ≤ 0 := by
        intro k
        change smoothMax (c*b) (seamTop F outN outTube b (Φ (v,t)) + b/16 * χ (Φ (v,t)))
          (seamWall F outN outTube (F.boundaryMap '' rim i k) b (Φ (v,t))) ≤ 0
        apply CutReassembly.smoothMax_nonpos_of_deep pos (by linarith) ?_ (Or.inl hup)
        by_cases hk : k = j
        · subst hk
          exact hV
        · have e : k = !j := by cases j <;> cases k <;> simp_all
          subst e
          linarith [ht.2]
      exact max_le (each false) (each true)
    · -- above the collar of width `b/48`: both sides fail
      have hpos : b/48 ≤ t := by
        by_contra hlt
        exact hin ⟨hhigh,lt_of_not_ge hlt⟩
      refine iff_of_false ?_ ?_
      · intro hmem
        have hmid := lowered_subset_middle F i ν hs tube H bound sel hmem
        have := (C.middle v hv t ht).mp hmid
        linarith
      · intro h
        linarith [(le_smoothMax_left pos t _).trans h]

end Wide

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_end_rounding_exact,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.collar_mem_window,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.shell_iff_rounded_in_collar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.filling_interior_iff,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.lowered_iff_rounded_wide] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
