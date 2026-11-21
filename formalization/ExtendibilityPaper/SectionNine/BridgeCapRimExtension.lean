import ExtendibilityPaper.SectionNine.BridgeCapRimChart
import ExtendibilityPaper.SectionNine.BridgeCapRimExtensionBall

/-! Every smooth disk embedding extends smoothly across each rim point.
The extension uses only smoothness of the ambient representative on the
closed unit ball. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]

/-- The ambient representative of a smooth disk embedding has an ordinary
smooth extension on an open neighborhood of every rim point. -/
theorem extendsAtDiskRim_ambientMap (F : SmoothDiskEmbedding m) : ExtendsAtDiskRim F.ambientMap :=
  fun _ hx => RimExtension.exists_local_extension_at_sphere (mem_sphere_zero_iff_norm.mp hx)
    F.contDiffOn_ambientMap

/-- The attaching chart on an open neighborhood of the closed disk, with no
extension hypothesis. -/
theorem chart_of_disk_embedding (F : SmoothDiskEmbedding m) :
    ∃ e : OpenPartialHomeomorph (Ambient m) (Ambient m), closedBall 0 1 ⊆ e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn e F.ambientMap (closedBall 0 1) :=
  chart_of_disk_rim_extensions F (extendsAtDiskRim_ambientMap F)

end ExtendibilityPaper.SectionNine.BridgeSpine
