import ExtendibilityPaper.Geometry.SmoothDiskParallelTameness
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift

/-!
# Smooth dependence of the actual parallel disk family

The ambient normal motion is affine in its offset. Its coefficient is an
actual globally smooth displacement field, obtained from one nonzero smooth
motion. Consequently smooth bounded offset families give continuous families
in the genuine compact-open C¹ tame-parameter topology.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- One actual smooth normal motion determines the whole affine offset family. -/
def outwardDisplacementField (z : Ambient d) : Ambient d :=
  (R/4)⁻¹ • (F.smoothOutwardMotion normal hR hTube (R/4)
    (by rw [abs_of_pos (by positivity : 0 < R/4)]) z-z)

theorem outwardDisplacementField_normalRay (x : RoundBall.Boundary d)
    (t : ℝ) (ht : |t| < R) :
    F.outwardDisplacementField normal hR hTube
      (F.normalRay (F.outwardNormal normal hR hTube) x t) =
      SmoothNormalReparametrization.cutoff (half_pos hR) t •
        (F.outwardNormal normal hR hTube).map x := by
  rw [outwardDisplacementField,F.smoothOutwardMotion_apply_normalRay normal hR hTube _ _ x t ht,
    outwardScalarMotion_apply,SmoothNormalReparametrization.reparametrize]
  change (R/4)⁻¹ • ((F.boundaryMap x+
    (t+(R/4)*SmoothNormalReparametrization.cutoff (half_pos hR) t) •
      (F.outwardNormal normal hR hTube).map x)-
    (F.boundaryMap x+t • (F.outwardNormal normal hR hTube).map x)) = _
  rw [add_smul,← add_assoc,add_sub_cancel_left,smul_smul]
  congr 1
  field_simp

theorem outwardDisplacementField_eq_zero {z : Ambient d}
    (hz : z ∉ cthickening (5*R/8) (range F.boundaryMap)) :
    F.outwardDisplacementField normal hR hTube z = 0 := by
  rw [outwardDisplacementField,F.smoothOutwardMotion_fixed normal hR hTube _ _ hz,
    sub_self,smul_zero]

theorem smoothOutwardMotion_eq_affine (a : ℝ) (ha : |a| ≤ R/4) (z : Ambient d) :
    F.smoothOutwardMotion normal hR hTube a ha z =
      z+a • F.outwardDisplacementField normal hR hTube z := by
  by_cases hz : z ∈ thickening R (range F.boundaryMap)
  · let e := F.outwardTubeProductHomeomorph normal hR hTube
    let p := e.symm ⟨z,hz⟩
    have he : F.normalRay (F.outwardNormal normal hR hTube) p.1 p.2.val = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
    rw [← he,F.smoothOutwardMotion_apply_normalRay normal hR hTube a ha p.1 p.2.val
      (abs_lt.mpr p.2.property),
      F.outwardDisplacementField_normalRay normal hR hTube p.1 p.2.val
        (abs_lt.mpr p.2.property),outwardScalarMotion_apply,
      SmoothNormalReparametrization.reparametrize]
    change F.boundaryMap p.1+(_+_) • _ = (F.boundaryMap p.1+_ • _)+_ • (_ • _)
    rw [add_smul,smul_smul,add_assoc]
  · have hzK : z ∉ cthickening (5*R/8) (range F.boundaryMap) :=
      fun h => hz (cthickening_subset_thickening' hR (by linarith : 5*R/8 < R) _ h)
    rw [F.smoothOutwardMotion_fixed normal hR hTube a ha hzK,
      F.outwardDisplacementField_eq_zero normal hR hTube hzK,smul_zero,add_zero]

@[simp] theorem smoothOutwardMotion_zero (z : Ambient d) :
    F.smoothOutwardMotion normal hR hTube 0 (by simp; positivity) z = z := by
  rw [F.smoothOutwardMotion_eq_affine,zero_smul,add_zero]

variable (hc : F.toImmersedRegion.CurvatureBound normal R)

include hc in
theorem contDiff_outwardDisplacementField :
    ContDiff ℝ ∞ (F.outwardDisplacementField normal hR hTube) := by
  unfold outwardDisplacementField
  exact (contDiff_const (c := (R/4)⁻¹)).smul
    ((F.contDiff_smoothOutwardMotion normal hR hTube (R/4)
      (by rw [abs_of_pos (by positivity : 0 < R/4)]) hc).sub contDiff_id)

include hc in
/-- A genuine smooth ambient family, agreeing with every admissible normal motion. -/
theorem contDiff_parallelAmbientFamily :
    ContDiff ℝ ∞ (fun p : ℝ × Ambient d =>
      p.2+p.1 • F.outwardDisplacementField normal hR hTube p.2) :=
  contDiff_snd.add (contDiff_fst.smul
    ((F.contDiff_outwardDisplacementField normal hR hTube hc).comp contDiff_snd))

section Family
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
variable (a : P → ℝ) (ha : ∀ p, |a p| ≤ R/4)
variable (hsmooth : ContMDiff IP 𝓘(ℝ,ℝ) ∞ a)

include hsmooth in
/-- The literal source maps are jointly smooth in every smooth bounded offset family. -/
theorem contMDiff_smoothParallelPoint_map :
    ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞ (fun p : P × RoundBall.Source d =>
      (F.smoothParallelPoint normal hR hTube (a p.1) (ha p.1) hc).f.map p.2) := by
  have hparam : ContMDiff (IP.prod (𝓡∂ d)) 𝓘(ℝ,ℝ × Ambient d) ∞
      (fun p : P × RoundBall.Source d => (a p.1,F.map p.2)) :=
    (hsmooth.comp contMDiff_fst).prodMk_space (F.map.contMDiff.comp contMDiff_snd)
  have h := (F.contDiff_parallelAmbientFamily normal hR hTube hc).contMDiff.comp hparam
  apply h.congr
  intro p
  exact F.smoothOutwardMotion_eq_affine normal hR hTube (a p.1) (ha p.1) (F.map p.2)

variable [IsManifold IP ∞ P]

include hsmooth in
/-- Continuity is in the actual compact-open topology of maps and first derivatives. -/
theorem continuous_smoothParallelPoint :
    Continuous (fun p => F.smoothParallelPoint normal hR hTube (a p) (ha p) hc) :=
  TameParameterSpace.Point.continuous_of_jointly_smooth_immersion _
    (F.contMDiff_smoothParallelPoint_map normal hR hTube hc a ha hsmooth)

end Family
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardDisplacementField_normalRay,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outwardDisplacementField_eq_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion_eq_affine,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOutwardMotion_zero,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_outwardDisplacementField,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_parallelAmbientFamily,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiff_smoothParallelPoint_map,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.continuous_smoothParallelPoint] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
