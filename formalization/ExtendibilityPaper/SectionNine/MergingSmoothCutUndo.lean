import ExtendibilityPaper.SectionNine.MergingSmoothCutUndoShift

/-!
# Undoing a rounded cut of the merging tube: the middle disk

This module assembles the results of the `MergingSmoothCutUndo*` files for
the actual tube.

* `exists_shifted_middle_disk`: for the cut of cap `j` and every level `L`
  with `|L| ≤ b/16384` there are
  - the selector `χ` and the physical rounded middle `loweredBody χ (b/16)`,
    the image of a smooth disk `D`;
  - an adapted cut collar `Φ` of width `b/48`: the height is the collar
    parameter and the wall function is constant along the collar lines in
    the zone of depth `b/24` at the rim;
  - an ambient diffeomorphism `G`, preserving the tube, fixing every tube
    point outside the collar and translating the collar by `L` for
    `|t| ≤ b/64`;
  - a smooth disk `D'` with image the middle rounded at level `L`,
    `shiftedMiddle L`, and `G '' D.image = D'.image`.

So moving the cutting face by `L` and rounding the new corner with the same
physical rounding function gives the same smooth disk, by an ambient
diffeomorphism which is a translation of the collar near the cut. Above its
level the shifted disk meets the collar exactly in the flat disk
`{V_j ≤ -c·b} × {L}` (`shiftedMiddle_above`), and below `L - c·b` it is the
whole product (`shiftedMiddle_below`).

## What is and is not established

Proved: the statements above for the middle disk at either cut. The shift
`exists_cut_shift` itself does not refer to the middle and applies to any
piece of the tube.

Not proved here:
* the corresponding identification of a rounded end shell with a shifted
  rounding. It needs the exact profile of the shell on the whole collar, as
  `lowered_iff_rounded_in_collar` gives for the middle; the existing end
  comparison describes the shell only near the rim and through its defect;
* any statement relative to both cuts at once, in particular that the
  rounded middle with its two flat faces is a standard cylinder;
* the gluing of the pieces by handles and the recognition of the result.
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

/-- **The rounded middle with its cut moved to level `L` is the same smooth
disk.** -/
theorem exists_shifted_middle_disk (hb8 : b ≤ s/8) (hc : c ≤ 1/128) (j : Bool) {L : ℝ}
    (hL : |L| ≤ b/16384) :
    ∃ χ : Ambient d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y,χ y ∈ Icc 0 1) ∧
      SelectsCutCaps F i ν hs tube b χ ∧
      ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d, ContDiff ℝ ∞ Φ ∧
        CutCollar F i ν hs tube j b c (b/48) R Φ ∧
        WallConstant F i ν hs tube j b (b/48) (b/24) R Φ ∧
        ∃ D D' : SmoothDiskEmbedding d, ∃ G : Ambient d ≃ₘ[ℝ] Ambient d,
          D.image = loweredBody F i ν hs tube b c χ (b/16) ∧
          D'.image = shiftedMiddle F i ν hs tube χ j R Φ b c L ∧
          G '' D.image = D'.image ∧ G '' T = T ∧
          (∀ y ∈ T, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
            Ioo (-(b/48)) (b/48)) → G y = y) ∧
          (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t, |t| ≤ b/64 →
            G (Φ (v,t)) = Φ (v,t + L)) := by
  obtain ⟨χ,sc,bound,sel,D,hD⟩ := loweredBody_smooth_disk F i ν hs tube H hb8 hc
  obtain ⟨R,hR,Φ,hΦ,C,A⟩ := exists_adapted_cut_collar F i ν hs tube H j
  obtain ⟨G,hGT,hfix,htrans,hGD⟩ :=
    exists_shifted_rounded_middle F i ν hs tube H C hc bound sel hR hΦ A hL
  refine ⟨χ,sc,bound,sel,R,hR,Φ,hΦ,C,A,D,D.postcompose G,G,hD,?_,?_,hGT,hfix,htrans⟩
  · rw [SmoothDiskEmbedding.postcompose_image,hD,hGD]
  · rw [SmoothDiskEmbedding.postcompose_image]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_shifted_middle_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_shifted_middle_disk
