import ExtendibilityPaper.SectionNine.MergingCutEnds

/-!
# One sheet of the native material over the raised cap

The native material `Q.Bridge` of the merging bridge is the tube sheet glued
to the annulus sheet over the cores of the two windows. A physical point
can therefore have two occurrences. This file proves that over the part of
the tube above a cap there is only one.

* `low_cap_in_filling`: every point of a normal ray over cap `j` at a height
  in `[0, b/2 - b/32)` is in the interior of the original filling of end `j`.
  No membership in the tube is used.
* `low_cap_not_annulus`: such a point is not in the annulus piece, so it has
  no occurrence on the annulus sheet.
* `fiber_over_low_cap`: every occurrence of such a point is a tube occurrence
  and is not an annulus occurrence.
* `fiber_over_cap`: for every tube point over cap `j` at a height in
  `[0, b/2]`, every occurrence is the tube occurrence. Up to the height
  `b/2` the tube point may be in the core of the window, where the two
  sheets are glued, and the statement is that the glued point is the only
  one.
* `fiber_subsingleton_over_cap`: two occurrences of such a point are equal.

The heights `7b/16 + t`, `|t| < b/32`, of the cut collars are below
`b/2 - b/32`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "ray" => WorkingCollar.normalTube F.toImmersedRegion outN

/-- Over a cap, below the height `b/2 - b/32`, every point of a normal ray
is strictly inside the original filling of that end. -/
theorem low_cap_in_filling {b c ρ : ℝ} (H : TubeData F i ν s b c) (j : Bool)
    (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384) {q : Boundary d} (hq : q ∈ cap i j)
    {n : ℝ} (lo : 0 ≤ n) (hi : n < b/2 - b/32) :
    ray (q,n) ∈ interior (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) := by
  let f := faceFunction F i j (b/2) ρ (half_pos H.hb) hρ
  have hb := H.hb
  have bs := H.hbs
  have hn : |n| < s := by rw [abs_of_nonneg lo]; linarith
  have cf : Continuous f := by
    exact (contDiff_smoothDistance _ ρ hρ).continuous.add
      ((contDiff_faceCutoff F i j (b/2) ρ (half_pos hb) hρ).continuous.mul
        ((continuous_infDist_pt _).sub (contDiff_smoothDistance _ ρ hρ).continuous))
  apply interior_maximal (show {y | f y < b/2} ⊆ faceBody F i j (b/2) ρ (half_pos hb) hρ from
    fun y h => (show f y ≤ b/2 from (show f y < b/2 from h).le)) (isOpen_lt cf continuous_const)
  change f (ray (q,n)) < b/2
  have err := (abs_le.mp (abs_faceFunction_sub_le F i j (b/2) ρ (half_pos hb) hρ (ray (q,n)))).2
  have dist : infDist (ray (q,n)) (capImage F i j) = n :=
    (infDist_normalTube_capImage F i j outN outTube hq hn).trans (abs_of_nonneg lo)
  change f (ray (q,n)) - infDist (ray (q,n)) (capImage F i j) ≤ ρ at err
  linarith

variable (O I : Bool → SmoothDiskEmbedding d)
variable {b c ρ r : ℝ} (H : TubeData F i ν s b c) (hρ : 0 < ρ) (hρw : ρ ≤ b/2/16384)
    (inner : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (nested : ∀ j, (I j).image ⊆ (O j).image) (apart : Disjoint (O false).image (O true).image)
    {W R : Set (Ambient d)}
    (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image) (⋃ j, windowCore F i ν hs tube j b) W R r)
include H hρw inner nested apart

/-- A point strictly inside the original filling of an end is in no shell. -/
theorem not_shell_of_mem_filling {j : Bool} {x : Ambient d} (hx : x ∈ interior (I j).image) :
    x ∉ ⋃ k, (O k).image \ interior (I k).image := by
  intro shell
  obtain ⟨k,hk⟩ := mem_iUnion.mp shell
  by_cases same : j = k
  · subst k
    exact hk.2 hx
  · have dj : Disjoint (O j).image (O k).image := by
      cases j <;> cases k <;> first | exact (same rfl).elim | exact apart | exact apart.symm
    exact disjoint_left.mp dj (nested j (interior_subset hx)) hk.1

/-- Over a cap, below the height `b/2 - b/32`, a point of a normal ray is
not in the annulus piece. -/
theorem low_cap_not_annulus {j : Bool} {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (lo : 0 ≤ n) (hi : n < b/2 - b/32) : ray (q,n) ∉ Q.annulusPiece := by
  have hb := H.hb
  have bs := H.hbs
  have hn : |n| < s := by rw [abs_of_nonneg lo]; linarith
  have inside := low_cap_in_filling F i ν hs tube H j hρ hρw hq lo hi
  rw [← inner j] at inside
  rintro (shell|⟨-,core⟩)
  · exact not_shell_of_mem_filling F i ν O I H hρ hρw inner nested apart inside shell
  · obtain ⟨k,hk⟩ := mem_iUnion.mp core
    have top := hk.2.1
    change |F.signedNormalHeight outN outTube (ray (q,n)) - b/2| ≤ b/64 at top
    rw [F.signedNormalHeight_normalTube outN outTube q n hn] at top
    linarith [(abs_le.mp top).1]

/-- **Below the window, over a cap, the material has only the tube sheet.**
Every occurrence of a point of a normal ray over a cap at a height in
`[0, b/2 - b/32)` is a tube occurrence and is not an annulus occurrence. -/
theorem fiber_over_low_cap {j : Bool} {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (lo : 0 ≤ n) (hi : n < b/2 - b/32) {p : Q.Bridge} (hp : Q.phys p = ray (q,n)) :
    p ∈ range Q.tubePoint ∧ p ∉ range Q.annulusPoint := by
  have none := low_cap_not_annulus F i ν hs tube O I H hρ hρw inner nested apart Q hq lo hi
  have notAnn : p ∉ range Q.annulusPoint := by
    rintro ⟨y,rfl⟩
    apply none
    have h : y.val = ray (q,n) := hp
    rw [← h]
    exact y.property
  refine ⟨?_,notAnn⟩
  rcases Q.bridge_cover p with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact mem_range_self x
  · exact (notAnn (mem_range_self y)).elim

/-- **Over a cap the tube point is the only occurrence.** For a tube point
over cap `j` at a height in `[0, b/2]`, every occurrence of that physical
point in the native material is its tube occurrence. -/
theorem fiber_over_cap {j : Bool} {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (lo : 0 ≤ n) (hi : n ≤ b/2) (hT : ray (q,n) ∈ roundedTubeBody F i ν hs tube b c)
    {p : Q.Bridge} (hp : Q.phys p = ray (q,n)) : p = Q.tubePoint ⟨ray (q,n),hT⟩ := by
  rcases Q.bridge_cover p with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact congrArg Q.tubePoint (Subtype.ext hp)
  · have eq : y.val = ray (q,n) := hp
    have hy : ray (q,n) ∈ Q.annulusPiece := eq ▸ y.property
    have core : ray (q,n) ∈ ⋃ j, windowCore F i ν hs tube j b := by
      rcases tube_end_in_filling F i ν hs tube H j hρ hρw hq lo hi hT with inside|core
      · rw [← inner j] at inside
        rcases hy with shell|core
        · exact (not_shell_of_mem_filling F i ν O I H hρ hρw inner nested apart
            inside shell).elim
        · exact core.2
      · exact mem_iUnion.mpr ⟨j,core⟩
    exact (Q.tubePoint_eq_annulusPoint_iff.mpr ⟨eq.symm,core⟩).symm

/-- Two occurrences of a tube point over a cap at a height in `[0, b/2]`
are equal. -/
theorem fiber_subsingleton_over_cap {j : Bool} {q : Boundary d} (hq : q ∈ cap i j) {n : ℝ}
    (lo : 0 ≤ n) (hi : n ≤ b/2) (hT : ray (q,n) ∈ roundedTubeBody F i ν hs tube b c)
    {p p' : Q.Bridge} (hp : Q.phys p = ray (q,n)) (hp' : Q.phys p' = ray (q,n)) : p = p' :=
  (fiber_over_cap F i ν hs tube O I H hρ hρw inner nested apart Q hq lo hi hT hp).trans
    (fiber_over_cap F i ν hs tube O I H hρ hρw inner nested apart Q hq lo hi hT hp').symm

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.low_cap_in_filling,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.low_cap_not_annulus,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fiber_over_low_cap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fiber_over_cap,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fiber_subsingleton_over_cap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.fiber_over_cap
