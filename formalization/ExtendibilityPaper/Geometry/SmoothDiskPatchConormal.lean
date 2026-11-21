import ExtendibilityPaper.Geometry.SmoothDiskStereographicNormalChart
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistanceRegularity
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The actual smooth outward conormal of a stereographic disk patch

Pulling the source radial covector through the actual inverse normal-coordinate
derivative defines the physical conormal. Its normalized Riesz representative
is tangent to the hypersurface and pairs positively with the outward radial
direction. The construction is smooth away from the source origin, including
the entire unit-disk boundary. No extra dimension hypothesis is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

/-- The radial source covector transported by the actual normal derivative. -/
def patchRadialCovector (v : normalHyperplane n) : Ambient d →L[ℝ] ℝ :=
  (innerSL ℝ v).comp ((ContinuousLinearMap.fst ℝ (normalHyperplane n) ℝ).comp
    (ContinuousLinearMap.inverse (fderiv ℝ (F.stereographicNormalMap normal n hn) (v,0))))

/-- The physical Riesz representative of the transported radial covector. -/
def patchConormalRaw (v : normalHyperplane n) : Ambient d :=
  (InnerProductSpace.toDual ℝ (Ambient d)).symm (F.patchRadialCovector normal n hn v)

/-- The unit outward conormal; it is used away from the source origin. -/
def patchConormal (v : normalHyperplane n) : Ambient d :=
  ‖F.patchConormalRaw normal n hn v‖⁻¹ • F.patchConormalRaw normal n hn v

theorem inner_patchConormalRaw (v : normalHyperplane n) (u : Ambient d) :
    ⟪F.patchConormalRaw normal n hn v,u⟫_ℝ = F.patchRadialCovector normal n hn v u := by
  exact congrArg (fun L : Ambient d →L[ℝ] ℝ => L u)
    ((InnerProductSpace.toDual ℝ (Ambient d)).apply_symm_apply (F.patchRadialCovector normal n hn v))

variable {R : ℝ} (hc : F.toImmersedRegion.CurvatureBound normal R) (hR : 0 < R)
include hc hR

/-- The inverse in the definition is the actual proved derivative equivalence. -/
theorem patchRadialCovector_eq (v : normalHyperplane n) :
    F.patchRadialCovector normal n hn v =
      (innerSL ℝ v).comp ((ContinuousLinearMap.fst ℝ (normalHyperplane n) ℝ).comp
        (F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR)).symm.toContinuousLinearMap) := by
  unfold patchRadialCovector
  have he : fderiv ℝ (F.stereographicNormalMap normal n hn) (v,0) =
      (F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR)).toContinuousLinearMap := rfl
  rw [he,ContinuousLinearMap.inverse_equiv]

/-- The zero-height normal derivative separates tangent and normal increments. -/
theorem stereographicNormalDerivativeEquiv_zero_apply
    (v : normalHyperplane n) (u : normalHyperplane n × ℝ) :
    F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR) u =
      fderiv ℝ (F.stereographicBoundaryParam n hn) v u.1 +
        u.2 • F.stereographicNormal normal n hn v := by
  have hA := ((F.contDiff_stereographicBoundaryParam n hn).differentiable (by simp) v).hasFDerivAt
  have hB := ((F.contDiff_stereographicNormal normal n hn).differentiable (by simp) v).hasFDerivAt
  have hD : fderiv ℝ (F.stereographicNormalMap normal n hn) (v,0) =
      jointNormalDerivative (fderiv ℝ (F.stereographicBoundaryParam n hn) v)
        (fderiv ℝ (F.stereographicNormal normal n hn) v)
        (F.stereographicNormal normal n hn v) 0 :=
    (hasFDerivAt_normalOffset hA hB (p := (v,0))).fderiv
  change fderiv ℝ (F.stereographicNormalMap normal n hn) (v,0) u = _
  rw [hD,jointNormalDerivative_apply,zero_smul,add_zero]

/-- The physical conormal recovers exactly the source radial pairing. -/
theorem patchConormalRaw_pairing (v u : normalHyperplane n) :
    ⟪F.patchConormalRaw normal n hn v,
      fderiv ℝ (F.stereographicBoundaryParam n hn) v u⟫_ℝ = ⟪v,u⟫_ℝ := by
  rw [F.inner_patchConormalRaw normal n hn,F.patchRadialCovector_eq normal n hn hc hR]
  let e := F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR)
  have he : e (u,0) = fderiv ℝ (F.stereographicBoundaryParam n hn) v u := by
    simpa only [Prod.fst,Prod.snd,zero_smul,add_zero] using
      F.stereographicNormalDerivativeEquiv_zero_apply normal n hn hc hR v (u,0)
  change ⟪v,(e.symm (fderiv ℝ (F.stereographicBoundaryParam n hn) v u)).1⟫_ℝ = _
  rw [← he,e.symm_apply_apply]

/-- The conormal is perpendicular to the actual hypersurface unit normal. -/
theorem patchConormalRaw_orthogonal (v : normalHyperplane n) :
    ⟪F.patchConormalRaw normal n hn v,F.stereographicNormal normal n hn v⟫_ℝ = 0 := by
  rw [F.inner_patchConormalRaw normal n hn,F.patchRadialCovector_eq normal n hn hc hR]
  let e := F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR)
  have he : e (0,1) = F.stereographicNormal normal n hn v := by
    simpa only [Prod.fst,Prod.snd,map_zero,one_smul,zero_add] using
      F.stereographicNormalDerivativeEquiv_zero_apply normal n hn hc hR v (0,1)
  change ⟪v,(e.symm (F.stereographicNormal normal n hn v)).1⟫_ℝ = 0
  rw [← he,e.symm_apply_apply]
  exact inner_zero_right _

theorem patchConormalRaw_ne_zero {v : normalHyperplane n} (hv : v ≠ 0) :
    F.patchConormalRaw normal n hn v ≠ 0 := by
  intro hq
  have hp := F.patchConormalRaw_pairing normal n hn hc hR v v
  rw [hq,inner_zero_left,real_inner_self_eq_norm_sq] at hp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

theorem norm_patchConormal {v : normalHyperplane n} (hv : v ≠ 0) :
    ‖F.patchConormal normal n hn v‖ = 1 := by
  have hq := F.patchConormalRaw_ne_zero normal n hn hc hR hv
  rw [patchConormal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

theorem patchConormal_orthogonal (v : normalHyperplane n) :
    ⟪F.patchConormal normal n hn v,F.stereographicNormal normal n hn v⟫_ℝ = 0 := by
  rw [patchConormal,real_inner_smul_left,F.patchConormalRaw_orthogonal normal n hn hc hR,mul_zero]

/-- Exact normalized pairing, so every source disk-boundary tangent is annihilated. -/
theorem patchConormal_pairing (v u : normalHyperplane n) :
    ⟪F.patchConormal normal n hn v,
      fderiv ℝ (F.stereographicBoundaryParam n hn) v u⟫_ℝ =
      ‖F.patchConormalRaw normal n hn v‖⁻¹ * ⟪v,u⟫_ℝ := by
  rw [patchConormal,real_inner_smul_left,F.patchConormalRaw_pairing normal n hn hc hR]

/-- The chosen sign is outward: pairing with the source radial increment is positive. -/
theorem patchConormal_outward {v : normalHyperplane n} (hv : v ≠ 0) :
    0 < ⟪F.patchConormal normal n hn v,
      fderiv ℝ (F.stereographicBoundaryParam n hn) v v⟫_ℝ := by
  rw [F.patchConormal_pairing normal n hn hc hR,real_inner_self_eq_norm_sq]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (F.patchConormalRaw_ne_zero normal n hn hc hR hv)))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- The conormal actually lies in the image of the hypersurface tangent map. -/
theorem patchConormal_mem_tangent (v : normalHyperplane n) :
    ∃ u : normalHyperplane n,
      fderiv ℝ (F.stereographicBoundaryParam n hn) v u = F.patchConormal normal n hn v := by
  let e := F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR)
  let u := e.symm (F.patchConormal normal n hn v)
  have he : e u = F.patchConormal normal n hn v := e.apply_symm_apply _
  have ht : u.2 = 0 := by
    have hp := F.inner_normal_fderiv_stereographicNormalMap normal hc n hn (v,0) u
    change ⟪F.stereographicNormal normal n hn v,e u⟫_ℝ = u.2 at hp
    rw [he,real_inner_comm,F.patchConormal_orthogonal normal n hn hc hR] at hp
    exact hp.symm
  refine ⟨u.1,?_⟩
  have hd := F.stereographicNormalDerivativeEquiv_zero_apply normal n hn hc hR v u
  change e u = _ at hd
  rw [ht,zero_smul,add_zero] at hd
  exact hd.symm.trans he

/-- Tangency also holds in the original boundary manifold, before parametrization. -/
theorem patchConormal_mem_boundaryDerivative_range (v : normalHyperplane n) :
    ∃ w : TangentSpace (𝓡 (d-1)) (inverseStereoSphere n hn v),
      F.toImmersedRegion.boundaryDerivative (inverseStereoSphere n hn v) w =
        F.patchConormal normal n hn v := by
  obtain ⟨u,hu⟩ := F.patchConormal_mem_tangent normal n hn hc hR v
  let D := mfderiv 𝓘(ℝ,normalHyperplane n) (𝓡 (d-1)) (inverseStereoSphere n hn) v
  have hG := ((contMDiff_inverseStereoSphere n hn).mdifferentiableAt (x := v) (by simp)).hasMFDerivAt
  have hF := (F.boundaryMap.contMDiff.mdifferentiableAt
    (x := inverseStereoSphere n hn v) (by simp)).hasMFDerivAt
  have hd : HasFDerivAt (F.stereographicBoundaryParam n hn)
      ((F.toImmersedRegion.boundaryDerivative (inverseStereoSphere n hn v)).comp D) v :=
    (hF.comp v hG).hasFDerivAt
  refine ⟨D u,?_⟩
  rw [hd.fderiv] at hu
  exact hu

/-- Smooth inversion of the actual derivative gives a globally smooth covector field. -/
theorem contDiff_patchRadialCovector : ContDiff ℝ ∞ (F.patchRadialCovector normal n hn) := by
  have hD : ContDiff ℝ ∞ (fun v : normalHyperplane n =>
      fderiv ℝ (F.stereographicNormalMap normal n hn) (v,0)) :=
    ((F.contDiff_stereographicNormalMap normal n hn).fderiv_right (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hInv : ContDiff ℝ ∞ (fun v : normalHyperplane n =>
      ContinuousLinearMap.inverse (fderiv ℝ (F.stereographicNormalMap normal n hn) (v,0))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    exact (contDiffAt_map_inverse
      (F.stereographicNormalDerivativeEquiv normal n hn hc (v,0) (by simpa using hR))).comp v hD.contDiffAt
  exact (innerSL ℝ).contDiff.clm_comp (contDiff_const.clm_comp hInv)

theorem contDiff_patchConormalRaw : ContDiff ℝ ∞ (F.patchConormalRaw normal n hn) :=
  (InnerProductSpace.toDual ℝ (Ambient d)).symm.toContinuousLinearEquiv.contDiff.comp
    (F.contDiff_patchRadialCovector normal n hn hc hR)

/-- The actual unit conormal is smooth away from the source origin. -/
theorem contDiffOn_patchConormal :
    ContDiffOn ℝ ∞ (F.patchConormal normal n hn) {v | v ≠ 0} := by
  have hq := (F.contDiff_patchConormalRaw normal n hn hc hR).contDiffOn (s := {v | v ≠ 0})
  have hne : ∀ v ∈ {v : normalHyperplane n | v ≠ 0}, F.patchConormalRaw normal n hn v ≠ 0 :=
    fun _ hv => F.patchConormalRaw_ne_zero normal n hn hc hR hv
  exact ((hq.norm ℝ hne).inv (fun v hv => norm_ne_zero_iff.mpr (hne v hv))).smul hq

theorem contDiffAt_patchConormal {v : normalHyperplane n} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (F.patchConormal normal n hn) v :=
  (F.contDiffOn_patchConormal normal n hn hc hR v hv).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hv)

/-- The full unit disk-boundary conormal package, valid also when that boundary is empty. -/
theorem patchConormal_unit_sphere {v : normalHyperplane n} (hv : ‖v‖ = 1) :
    ‖F.patchConormal normal n hn v‖ = 1 ∧
    ⟪F.patchConormal normal n hn v,F.stereographicNormal normal n hn v⟫_ℝ = 0 ∧
    (∀ u : normalHyperplane n, ⟪v,u⟫_ℝ = 0 →
      ⟪F.patchConormal normal n hn v,fderiv ℝ (F.stereographicBoundaryParam n hn) v u⟫_ℝ = 0) ∧
    0 < ⟪F.patchConormal normal n hn v,fderiv ℝ (F.stereographicBoundaryParam n hn) v v⟫_ℝ := by
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  refine ⟨F.norm_patchConormal normal n hn hc hR hv0,
    F.patchConormal_orthogonal normal n hn hc hR v,?_,
    F.patchConormal_outward normal n hn hc hR hv0⟩
  intro u hu
  rw [F.patchConormal_pairing normal n hn hc hR,hu,mul_zero]

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchRadialCovector,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormalRaw,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.inner_patchConormalRaw,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchRadialCovector_eq,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalDerivativeEquiv_zero_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormalRaw_pairing,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormalRaw_orthogonal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormalRaw_ne_zero,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.norm_patchConormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormal_orthogonal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormal_pairing,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormal_outward,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormal_mem_tangent,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormal_mem_boundaryDerivative_range,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_patchRadialCovector,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiff_patchConormalRaw,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_patchConormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffAt_patchConormal,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchConormal_unit_sphere] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
