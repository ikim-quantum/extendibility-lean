import ExtendibilityPaper.SectionNine.MergingNativeSlabUnionThird
import ExtendibilityPaper.SectionNine.MergingStandardFromThirdFilling

/-! # Theorem 9.16 for the standard merging configurations

`merging_standard` is Theorem 9.16 for the standard merging configurations
at thickness `a ≤ s/640`, with no hypothesis beyond its statement. It is
`merging_standard_of_third_filling` applied to `InnerCap.nativeThirdFilling`.

Differences from the manuscript statement, all listed on page 6 of
`lean-paper-guide.pdf`: the thickness ratio is
`a ≤ ratio (d+2) * s` with `ratio = 1/640`; the ambient dimension is `d+2`,
at least two; the local dimension is bounded by `D`; the rims of the family
are tame by reach at least `s`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace
  GeometricCollar ImmersedConstraints BridgeSpine PuncturedOldHost SectionEight
  WorkingCollar ImmersedRegion TameStateFamily SectionEight.ExtensionSide BridgeAttachment
  ImmersedHalfSpaceAtlas MaterialCollar InnerCap
open FiniteSystem FiniteEmbeddedWitness MarkovTensor LocalPurifiabilityEntropy
universe q

/-- **Theorem 9.16 for the standard merging configurations.** -/
theorem merging_standard {d : ℕ} (F : SmoothDiskEmbedding (d+2))
    (i : Fin (d+2)) {s a : ℝ} (fam : Family F i s) (ha : 0 < a) (small : a ≤ ratio (d+2) * s)
    (H : AmbientSpinSystem.{0,q} (Ambient (d+2))) (σ : GlobalState H.siteBasis)
    {micro r R : ℝ} (hm : 0 < micro) (hr : 0 < r)
    (microscopic : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (ext : MicroExtendible H σ micro r) (outer : r ≤ R)
    (thick : mergingThicknessMultiplier d * R ≤ a) (D : ℕ)
    (dimD : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    ∀ hb : Bornology.IsBounded (configuration F i a).support,
      let regs := (configuration F i a).ambientConfiguration H hb
      ∃ T : QChannel (Basis H.siteBasis regs.B × Basis H.siteBasis regs.E)
          (Basis H.siteBasis regs.B × Basis H.siteBasis regs.C),
        Merges ((QChannel.reindex (regs.supportCoordinates H.siteBasis)).mapState
          (σ.state regs.support)) T :=
  merging_standard_of_third_filling nativeThirdFilling F i fam ha small
    H σ hm hr microscopic ext outer thick D dimD

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_standard] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
