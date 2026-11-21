import ExtendibilityPaper.SectionNine.MergingNativeLinkThird
import ExtendibilityPaper.SectionNine.MergingNativeSlabUnion

/-!
# The native third filling

`slabProfileUnion`: the proposition `SlabProfileUnion m` of
`MergingNativeLinkProfile.lean` (the union of two smooth disks in slab
position with the profile form is a smooth disk) is `disk_union_of_profile`.

`nativeThirdFilling`: `SmallRatio.NativeThirdFilling m`, by
`nativeThirdFilling_of_slabProfileUnion`.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry

variable {m : ℕ} [NeZero m]

/-- **The union of two smooth disks in slab position with the profile form
is a smooth disk.** -/
theorem slabProfileUnion : SlabProfileUnion m :=
  fun D₁ D₂ _ _ _ _ _ S P => disk_union_of_profile D₁ D₂ S P

/-- **The native third filling.** -/
theorem nativeThirdFilling : SmallRatio.NativeThirdFilling m :=
  nativeThirdFilling_of_slabProfileUnion slabProfileUnion

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.slabProfileUnion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.nativeThirdFilling] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
