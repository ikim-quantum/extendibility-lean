import ExtendibilityPaper.SectionNine.BridgeCapHemisphereChart
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Span

/-! Extend a change of stereographic frame over the filled cap by one
linear isometry. The poles and orientations are independent. -/
noncomputable section
open Set Metric
open scoped Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "V" => Ambient (m+1)
local notation "E" => Ambient m
local notation "S" => RoundBall.Boundary (m+1)
local notation "P" => WithLp 2 (ℝ × E)
local instance : Fact (Module.finrank ℝ V = m+1) := ⟨by simp [Ambient]⟩

private def axis (v : S) : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v.val) where
  __ := LinearEquiv.toSpanNonzeroSingleton ℝ V v.val (ne_zero_of_mem_unit_sphere v)
  norm_map' t := by
    rw [LinearEquiv.toSpanNonzeroSingleton_homothety,mem_sphere_zero_iff_norm.mp v.property,one_mul]

private def tangent (v : S) : (ℝ ∙ v.val)ᗮ ≃ₗᵢ[ℝ] E :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton m (ne_zero_of_mem_unit_sphere v)).repr

private def capFrame (v : S) : P ≃ₗᵢ[ℝ] V :=
  (LinearIsometryEquiv.withLpProdCongr 2 (axis v) (tangent v).symm).trans
    (ℝ ∙ v.val).orthogonalDecomposition.symm

private theorem frame_apply (v : S) (t : ℝ) (x : E) :
    capFrame v (WithLp.toLp 2 (t,x)) = t • v.val + ((tangent v).symm x).val := rfl

private theorem chart_coords (v : S) (x : E) :
    ((stereographic' m v).symm x).val = capFrame v (WithLp.toLp 2
      ((‖x‖^2+4)⁻¹ * (‖x‖^2-4), ((‖x‖^2+4)⁻¹ * 4) • x)) := by
  rw [stereographic'_symm_apply,frame_apply]
  change (‖((tangent v).symm x).val‖^2+4)⁻¹ • (4:ℝ) • ((tangent v).symm x).val +
    (‖((tangent v).symm x).val‖^2+4)⁻¹ • (‖((tangent v).symm x).val‖^2-4) • v.val = _
  have size : ‖((tangent v).symm x).val‖ = ‖x‖ := (tangent v).symm.norm_map x
  simp only [size,map_smul,Submodule.coe_smul_of_tower,smul_smul]
  exact add_comm _ _

/-- The specified coordinate equivalence holds on the whole stereographic
plane. The extending orthogonal map acts on the entire filled ball. -/
theorem match_cap_frames (p q : S) (O : E ≃ₗᵢ[ℝ] E) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ x : E,
      R (((chartAt E p).symm x).val) = ((chartAt E q).symm (O x)).val := by
  let T := LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ ℝ) O
  let R := ((capFrame (-p)).symm.trans T).trans (capFrame (-q))
  refine ⟨R,fun x => ?_⟩
  change R (((stereographic' m (-p)).symm x).val) = ((stereographic' m (-q)).symm (O x)).val
  rw [chart_coords,chart_coords,O.norm_map]
  change capFrame (-q) (T ((capFrame (-p)).symm (capFrame (-p) _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply (capFrame (-q)).injective.eq_iff.mpr
  change WithLp.toLp 2 (_, O (_ • x)) = WithLp.toLp 2 (_, _ • O x)
  rw [map_smul]
  rfl

/-- Axial and transverse coordinates of the reference attaching face.
The factor of two here normalizes the parameter disk to radius one. -/
theorem reference_cap_frame (p : S) :
    ∃ F : P ≃ₗᵢ[ℝ] V, ∀ x : E, ((chartAt E p).symm ((2:ℝ) • x)).val =
      F (WithLp.toLp 2 ((‖x‖^2-1)/(1+‖x‖^2), (2/(1+‖x‖^2)) • x)) := by
  refine ⟨capFrame (-p),fun x => ?_⟩
  change ((stereographic' m (-p)).symm ((2:ℝ) • x)).val = _
  rw [chart_coords,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2),smul_smul]
  apply congrArg (capFrame (-p))
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · change ((2*‖x‖)^2+4)⁻¹*((2*‖x‖)^2-4) = _
    field_simp; ring
  · change (((2*‖x‖)^2+4)⁻¹*4*2) • x = _
    congr 1
    field_simp; ring

end ExtendibilityPaper.SectionNine.BridgeSpine
