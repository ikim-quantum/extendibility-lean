import ExtendibilityPaper.SectionNine.ReverseScaledStandard
import ExtendibilityPaper.SectionNine.MergingSmallRatioExterior

/-! A dimension-only thickness multiplier for both merging readouts and
the bridge vacuum. Forward extendibility supplies a new pair of working
scales at which the deeper hairpin also fits. The input state stays fixed. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe ImmersedConstraints ReversePhysical
universe u

/-- The factor converts the original microscopic data radius to the width
needed for one eighth of the tame radius of the material bridge. -/
def mergingThicknessMultiplier (d : ℕ) : ℝ :=
  16384000 * resetRadiusFactor d / (MainScales.constants (d+2)).macroscopic

theorem mergingThicknessMultiplier_pos (d : ℕ) : 0 < mergingThicknessMultiplier d :=
  div_pos (mul_pos (by norm_num) (resetRadiusFactor_pos d)) (MainScales.constants _).macroscopic_pos

/-- With the manuscript's microscopic scale hypothesis, one dimension-only
multiple of the original outer scale suffices for all three uses of
extendibility. The same state is extendible on the new microscopic pair.
The two geometric readouts can use tame radius `a / 16384000`. -/
theorem exists_common_working_scales {d : ℕ}
    (H : AmbientSpinSystem.{0,u} (Ambient (d+2))) (σ : GlobalState H.siteBasis)
    {micro r R a : ℝ} (hm : 0 < micro) (hr : 0 < r)
    (microscopic : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (ext : MicroExtendible H σ micro r) (outer : r ≤ R)
    (thick : mergingThicknessMultiplier d * R ≤ a) :
    ∃ μ t : ℝ, 0 < μ ∧ 0 < t ∧ MicroExtendible H σ μ t ∧
      μ ≤ (MainScales.constants (d+2)).microscopic*t ∧
      μ ≤ t*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)) ∧
      t ≤ (MainScales.constants (d+2)).macroscopic*(a/16384000) ∧
      4194304*(a/16384000) ≤ a ∧ 524288*(a/16384000) ≤ a ∧
      256*t ≤ a/2048000 ∧ 2*t+a/1024 ≤ a/4 := by
  let μ := MainLargerMicroScales.C (d+2)*r
  let t := resetRadiusFactor d*r
  have hμ : 0 < μ := mul_pos (MainLargerMicroScales.C_pos _) hr
  have ht : 0 < t := mul_pos (resetRadiusFactor_pos _) hr
  have ext' : MicroExtendible H σ μ t :=
    LargerMicroRecovery.larger_micro_of_thickness hm hr microscopic le_rfl ext
  have four : 4*μ = (MainScales.constants (d+2)).microscopic*t := by
    dsimp only [μ,t,resetRadiusFactor]
    field_simp [(MainScales.constants (d+2)).microscopic_pos.ne']
  have hM := (MainScales.constants (d+2)).macroscopic_pos
  have hwidth := (mul_le_mul_of_nonneg_left outer (mergingThicknessMultiplier_pos d).le).trans thick
  have hprod : (16384000 * t)/(MainScales.constants (d+2)).macroscopic ≤ a := by
    unfold mergingThicknessMultiplier at hwidth
    dsimp only [t]
    convert hwidth using 1
    ring
  have fit : t ≤ (MainScales.constants (d+2)).macroscopic*(a/16384000) := by
    linarith [(div_le_iff₀ hM).mp hprod]
  have reserve := MainScales.constants_annulus_scale ht fit
  refine ⟨μ,t,hμ,ht,ext',by linarith,step_of_fourfold four.le,fit,?_,?_,?_,?_⟩ <;>
    linarith

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exists_common_working_scales
