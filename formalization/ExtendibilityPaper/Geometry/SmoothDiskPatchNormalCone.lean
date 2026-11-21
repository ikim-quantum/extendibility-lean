import ExtendibilityPaper.Geometry.SmoothDiskPatchConormal
import ExtendibilityPaper.Geometry.NearestPointRegularNormal

/-!
# Actual first-order normal cones of smooth closed hemisphere patches

In the actual normal chart the patch has signed height zero and squared
horizontal radius at most one. Differentiating those two real constraints
proves that any nonnegative outward conormal plus any hypersurface normal is
a first-order regular normal. The resulting epsilon-delta statement is the
one used by the proved reach-to-nearest-ray theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry

/-- A differentiable scalar constraint gives a genuine first-order normal
inequality, without any second-derivative or inverse-Lipschitz premise. -/
theorem regular_normal_of_differentiable_constraint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {g : E → ℝ} {p w : E}
    (hD : HasFDerivAt g (innerSL ℝ w) p) (hle : ∀ y ∈ S, g y ≤ g p) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ S, dist y p < δ → ⟪w,y-p⟫_ℝ ≤ ε*‖y-p‖ := by
  intro ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hD.isLittleO.bound hε)
  refine ⟨δ,hδ,?_⟩
  intro y hy hyd
  have hb := hball (mem_ball.mpr hyd)
  change ‖g y - g p - ⟪w,y-p⟫_ℝ‖ ≤ ε*‖y-p‖ at hb
  have hl := neg_le_abs (g y - g p - ⟪w,y-p⟫_ℝ)
  rw [Real.norm_eq_abs] at hb
  linarith [hle y hy]

namespace SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

/-- The actual squared radial constraint in the global stereographic normal chart. -/
def patchRadiusConstraint (z : Ambient d) : ℝ :=
  (1/2:ℝ) * ‖((F.stereographicNormalChart normal n hn hc hTube).symm z).1‖^2

include hc hR hTube

/-- At every zero-height chart point, the radius constraint is its literal source radius. -/
theorem patchRadiusConstraint_boundaryParam (v : normalHyperplane n) :
    F.patchRadiusConstraint normal n hn hc hTube (F.stereographicBoundaryParam n hn v) =
      (1/2:ℝ)*‖v‖^2 := by
  let e := F.stereographicNormalChart normal n hn hc hTube
  have hs : (v,0) ∈ e.source := ⟨trivial,by simpa using neg_neg_of_pos hR,hR⟩
  have he : e (v,0) = F.stereographicBoundaryParam n hn v := by
    change F.stereographicNormalMap normal n hn (v,0) = _
    simp only [stereographicNormalMap,zero_smul,add_zero]
  change (1/2:ℝ)*‖(e.symm (F.stereographicBoundaryParam n hn v)).1‖^2 = _
  rw [← he,e.left_inv hs]

/-- The actual radius constraint has exactly the transported radial covector
as its differential at every zero-height point. -/
theorem hasFDerivAt_patchRadiusConstraint (v : normalHyperplane n) :
    HasFDerivAt (F.patchRadiusConstraint normal n hn hc hTube)
      (F.patchRadialCovector normal n hn v) (F.stereographicBoundaryParam n hn v) := by
  let e := F.stereographicNormalChart normal n hn hc hTube
  let D := F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR)
  have hs : (v,0) ∈ e.source := ⟨trivial,by simpa using neg_neg_of_pos hR,hR⟩
  have he : e (v,0) = F.stereographicBoundaryParam n hn v := by
    change F.stereographicNormalMap normal n hn (v,0) = _
    simp only [stereographicNormalMap,zero_smul,add_zero]
  have htarget : F.stereographicBoundaryParam n hn v ∈ e.target := he ▸ e.map_source hs
  have hinv : e.symm (F.stereographicBoundaryParam n hn v) = (v,0) := by
    rw [← he,e.left_inv hs]
  have hde : HasFDerivAt e.symm D.symm.toContinuousLinearMap (F.stereographicBoundaryParam n hn v) := by
    apply e.hasFDerivAt_symm htarget
    rw [hinv]
    exact F.hasFDerivAt_stereographicNormalMap normal n hn hc (v,0) (by simpa using hR)
  have hξ := hasFDerivAt_fst.comp (F.stereographicBoundaryParam n hn v) hde
  have hQ := hξ.norm_sq.const_smul (1/2:ℝ)
  convert hQ using 1
  · funext z
    rfl
  · rw [F.patchRadialCovector_eq normal n hn hc hR]
    ext u
    simp only [ContinuousLinearMap.comp_apply,smul_apply,innerSL_apply_apply,
      ContinuousLinearMap.coe_fst',Function.comp_apply,hinv,smul_eq_mul]
    dsimp only [D]
    ring

/-- The actual closed patch satisfies both the radial inequality and the
signed-height equality, with no coordinate-membership assumptions left over. -/
theorem patch_constraints {y : Ambient d}
    (hy : y ∈ F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1) :
    F.patchRadiusConstraint normal n hn hc hTube y ≤ 1/2 ∧
      F.signedNormalHeight normal hTube y = 0 := by
  obtain ⟨u,hu,rfl⟩ := hy
  constructor
  · rw [F.patchRadiusConstraint_boundaryParam normal n hn hc hR hTube]
    have hnorm := mem_closedBall_zero_iff.mp hu
    nlinarith [norm_nonneg u]
  · simpa only [WorkingCollar.normalTube,zero_smul,add_zero,
      stereographicBoundaryParam,stereographicNormal,boundaryMap] using
      F.signedNormalHeight_normalTube normal hTube (inverseStereoSphere n hn u) 0 (by simpa using hR)

/-- Both hypersurface-normal directions are first-order normals to the patch
at every patch point, in particular at every relative interior point. -/
theorem patch_normalLine_regular (v : normalHyperplane n) (t : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1,
        dist y (F.stereographicBoundaryParam n hn v) < δ →
        ⟪t • F.stereographicNormal normal n hn v,y-F.stereographicBoundaryParam n hn v⟫_ℝ ≤
          ε*‖y-F.stereographicBoundaryParam n hn v‖ := by
  have hτ : HasFDerivAt (F.signedNormalHeight normal hTube)
      (innerSL ℝ (F.stereographicNormal normal n hn v)) (F.stereographicBoundaryParam n hn v) := by
    simpa only [WorkingCollar.normalTube,zero_smul,add_zero,
      stereographicBoundaryParam,stereographicNormal,boundaryMap] using
      F.hasFDerivAt_signedNormalHeight_normalTube normal hTube hc (inverseStereoSphere n hn v) 0
        (by simpa using hR)
  have hD : HasFDerivAt (fun z => t * F.signedNormalHeight normal hTube z)
      (innerSL ℝ (t • F.stereographicNormal normal n hn v)) (F.stereographicBoundaryParam n hn v) := by
    convert hτ.const_smul t using 1
    ext u
    simp
  apply regular_normal_of_differentiable_constraint hD
  intro y hy
  have hy0 := (F.patch_constraints normal n hn hc hR hTube hy).2
  have hp0 : F.signedNormalHeight normal hTube (F.stereographicBoundaryParam n hn v) = 0 := by
    simpa only [WorkingCollar.normalTube,zero_smul,add_zero,
      stereographicBoundaryParam,stereographicNormal,boundaryMap] using
      F.signedNormalHeight_normalTube normal hTube (inverseStereoSphere n hn v) 0 (by simpa using hR)
  rw [hy0,hp0]

/-- Every outward conormal combination at the actual patch rim is a genuine
first-order regular normal. No unit-length assumption is needed here. -/
theorem patch_normalCone_regular {v : normalHyperplane n} (hv : ‖v‖ = 1)
    (t s : ℝ) (hs : 0 ≤ s) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ F.stereographicBoundaryParam n hn '' closedBall (0 : normalHyperplane n) 1,
        dist y (F.stereographicBoundaryParam n hn v) < δ →
        ⟪t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v,
          y-F.stereographicBoundaryParam n hn v⟫_ℝ ≤ ε*‖y-F.stereographicBoundaryParam n hn v‖ := by
  let c := s * ‖F.patchConormalRaw normal n hn v‖⁻¹
  let G := fun z => t * F.signedNormalHeight normal hTube z +
    c * F.patchRadiusConstraint normal n hn hc hTube z
  have hc0 : 0 ≤ c := mul_nonneg hs (inv_nonneg.mpr (norm_nonneg _))
  have hτ : HasFDerivAt (F.signedNormalHeight normal hTube)
      (innerSL ℝ (F.stereographicNormal normal n hn v)) (F.stereographicBoundaryParam n hn v) := by
    simpa only [WorkingCollar.normalTube,zero_smul,add_zero,
      stereographicBoundaryParam,stereographicNormal,boundaryMap] using
      F.hasFDerivAt_signedNormalHeight_normalTube normal hTube hc (inverseStereoSphere n hn v) 0
        (by simpa using hR)
  have hQ := F.hasFDerivAt_patchRadiusConstraint normal n hn hc hR hTube v
  have hD : HasFDerivAt G
      (innerSL ℝ (t • F.stereographicNormal normal n hn v + s • F.patchConormal normal n hn v))
      (F.stereographicBoundaryParam n hn v) := by
    convert (hτ.const_smul t).add (hQ.const_smul c) using 1
    ext u
    simp only [innerSL_apply_apply,inner_add_left,real_inner_smul_left,patchConormal,
      add_apply,smul_apply,smul_eq_mul,F.inner_patchConormalRaw normal n hn]
    dsimp only [c]
    ring
  apply regular_normal_of_differentiable_constraint hD
  intro y hy
  obtain ⟨hyQ,hyτ⟩ := F.patch_constraints normal n hn hc hR hTube hy
  have hpτ : F.signedNormalHeight normal hTube (F.stereographicBoundaryParam n hn v) = 0 := by
    simpa only [WorkingCollar.normalTube,zero_smul,add_zero,
      stereographicBoundaryParam,stereographicNormal,boundaryMap] using
      F.signedNormalHeight_normalTube normal hTube (inverseStereoSphere n hn v) 0 (by simpa using hR)
  dsimp only [G]
  rw [hyτ,hpτ,F.patchRadiusConstraint_boundaryParam normal n hn hc hR hTube,hv]
  norm_num only [mul_zero,zero_add,one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left hyQ hc0

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.regular_normal_of_differentiable_constraint,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchRadiusConstraint,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchRadiusConstraint_boundaryParam,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasFDerivAt_patchRadiusConstraint,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_constraints,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_normalLine_regular,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patch_normalCone_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
