import ExtendibilityPaper.SectionNine.MergingSmallRatioScales
import ExtendibilityPaper.SectionNine.MergingManuscriptExteriorAnnulus

/-! # Theorem 9.16 at a fixed small ratio: the exterior annulus

`exterior_annulus_readout` supplies the complementary disk `G ⊂ CDE` of the
`A`, `B` readout and the reference annulus around it, for a sphere with the
physical data at `640a ≤ s`. `exterior_annulus` states it for the manuscript
family `Δ_m(s)` at `a ≤ ratio d * s`, with every width a fixed multiple of
`a`:

| quantity | value |
|---|---|
| erosion `w₀` of the hole | `a/1024` |
| readout scale `b` of the hole | `a/8192` |
| tame radius of the hole `G` | `a/2097152` |
| reach of the eroded core | `a/2048` |
| tame radius `Q` of the reference annulus | any `Q` with `4194304 Q ≤ a` |
| witness radius `r` | any `r` with `16 r ≤ a` |
| buffer of the middle band inside `G` | `a/2+2r` |
| distance from the caps of the filled sphere outside `G` | `a+a/1024` |

The outer radius `L₀` of the holed ball in `HasTerminalAnnulus` is
existential. It depends on the sphere, as the radius of the ball `Y` does
in the manuscript, and enters no scale condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReadoutSeed

/-- **The exterior annulus at small ratio.** For a sphere in `Δ_m(s)` and
`0 < a ≤ ratio * s` the complementary region is a tame disk inside `BCDE`
that misses `B` and contains the `(a/2+2r)`-buffer of the middle band, and
the holed ball around it has a native reference at tame radius `Q` with a
round terminal path at every centre. -/
theorem exterior_annulus {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d) {s a Q r : ℝ}
    (fam : Family F i s) (dim : 2 ≤ d) (ha : 0 < a) (small : a ≤ ratio d * s)
    (hQ : 0 < Q) (hQa : 4194304*Q ≤ a) (hr : 0 ≤ r) (hra : 16*r ≤ a) (c : Ambient d) :
    ∃ (hb : 0 < a/8192) (fit : a/8192 ≤ a/1024/2/4),
    (∃ D : SmoothDiskEmbedding d,
      D.image={z | patchReadoutFunction (exteriorCore F i a a (a/1024)) (a/8192) hb z ≤
        2*(a/8192)/4} ∧
      D.IsTameBoundary (a/2097152) ∧
      D.image ⊆ (configuration F i a).support ∧
      Disjoint D.image (configuration F i a).B ∧
      cthickening (a/2+2*r) (F.boundaryMap '' band i) ⊆ D.image ∧
      Disjoint (thickening (2*r) D.imageᶜ) (thickening (a/2) (F.boundaryMap '' band i)) ∧
      F.image \ D.image ⊆ thickening (a+a/1024) (capPair F i)) ∧
    ∃ reach : HasReach (exteriorCore F i a a (a/1024)) (a/1024/2),
      HasTerminalAnnulus (exteriorCore F i a a (a/1024)) (isCompact_exteriorCore F i a a (a/1024))
        reach (a/8192) hb fit Q hQ c := by
  have hb : 0 < a/8192 := by positivity
  obtain ⟨⟨D,image,tame,rest⟩,reach,annulus⟩ := exterior_annulus_readout F i
    (fam.physical dim ha small) (wide small) (w₀:=a/1024) (by positivity) le_rfl hb
    (by linarith) hQ (by linarith) hr (by linarith) c
  refine ⟨hb,by linarith,⟨D,image,?_,rest⟩,reach,annulus⟩
  exact tame.mono (by positivity) (by linarith)

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exterior_annulus] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exterior_annulus
