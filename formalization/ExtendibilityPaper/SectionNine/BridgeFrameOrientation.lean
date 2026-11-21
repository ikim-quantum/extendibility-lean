import ExtendibilityPaper.SectionNine.BridgeFrameAffinePorts
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant

/-! Link the orientation choices at the two ends of an arbitrary regular
material tube. Reflecting its transverse coordinate once changes the signs
at both ports while preserving every round transverse disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Submodule
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V E X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem positive_ends {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ t∈Icc (0:ℝ) 1, f t≠0) :
    0<f 0 ↔ 0<f 1 := by
  constructor
  · intro hl
    by_contra hn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn ⟨le_of_not_gt hn,hl.le⟩
    exact h _ hs he
  · intro hr
    by_contra hn
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨le_of_not_gt hn,hr.le⟩
    exact h _ hs he

/-- Orientation relative to any fixed complete frame cannot switch between
the near and far germs of the original immersed cylinder. -/
theorem consistent_port_orientation {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (R : E ≃L[ℝ] (ℝ × V)) (P : AffinePorts g) :
    0<LinearMap.det (P.first.trans R).toLinearMap ↔ 0<LinearMap.det (P.last.trans R).toLinearMap := by
  let D (s : ℝ) := R.toContinuousLinearMap.comp (materialFrame g s)
  have hc : Continuous D := continuous_const.clm_comp (smooth_materialFrame hg).continuous
  have hn (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : LinearMap.det (D s).toLinearMap≠0 := by
    obtain ⟨L,hL⟩ := hreg s hs
    change LinearMap.det (R.toLinearMap.comp (materialFrame g s).toLinearMap)≠0
    rw [←hL]
    exact (L.trans R).toLinearEquiv.isUnit_det'.ne_zero
  have h := positive_ends (ContinuousLinearMap.continuous_det.comp hc) hn
  change (0<LinearMap.det (D 0).toLinearMap ↔ 0<LinearMap.det (D 1).toLinearMap) at h
  simpa [D,P.first_frame 0 ⟨le_rfl,P.width_pos.le⟩,P.last_frame 1 ⟨by linarith [P.width_pos],le_rfl⟩] using h

/-- A transverse reflection reverses orientation, fixes the axial coordinate,
and preserves the physical width of every transverse disk. -/
theorem transverse_reflection [Nontrivial V] :
    ∃ R : V ≃ₗᵢ[ℝ] V, LinearMap.det R.toLinearMap = -1 := by
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  refine ⟨(ℝ ∙ v)ᗮ.reflection,?_⟩
  rw [Submodule.det_reflection]
  rw [Submodule.orthogonal_orthogonal,finrank_span_singleton hv,pow_one]

private theorem det_trans {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A B : Y ≃L[ℝ] Y) : LinearMap.det (A.trans B).toLinearMap=
    LinearMap.det B.toLinearMap * LinearMap.det A.toLinearMap :=
  LinearMap.det_comp _ _

/-- One shared transverse reparametrization puts both port frames into
the positive component of a reference frame, irrespective of the raw disk
parametrizations. It can be selected before matching either attaching germ. -/
theorem orient_both_ports [Nontrivial V] {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g)
    (hreg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (B : E ≃L[ℝ] (ℝ × V)) (P : AffinePorts g) :
    ∃ R : V ≃ₗᵢ[ℝ] V, let T := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr R.toContinuousLinearEquiv
      0<LinearMap.det (T.trans (P.first.trans B)).toLinearMap ∧
      0<LinearMap.det (T.trans (P.last.trans B)).toLinearMap := by
  let A := P.first.trans B
  let C := P.last.trans B
  have hs := consistent_port_orientation hg hreg B P
  by_cases ha : 0<LinearMap.det A.toLinearMap
  · refine ⟨LinearIsometryEquiv.refl ℝ V,ha,hs.mp ha⟩
  · obtain ⟨R,hR⟩ := transverse_reflection (V:=V)
    refine ⟨R,?_⟩
    let T := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr R.toContinuousLinearEquiv
    have ht : LinearMap.det T.toLinearMap=(-1:ℝ) := by
      change LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) R.toLinearMap)=_
      rw [LinearMap.det_prodMap,hR]; simp
    have hA := lt_of_le_of_ne (le_of_not_gt ha) A.toLinearEquiv.isUnit_det'.ne_zero
    have hC := lt_of_le_of_ne (le_of_not_gt (fun h => ha (hs.mpr h))) C.toLinearEquiv.isUnit_det'.ne_zero
    change 0<LinearMap.det (T.trans A).toLinearMap ∧ 0<LinearMap.det (T.trans C).toLinearMap
    rw [det_trans,det_trans,ht]
    constructor <;> linarith

end ExtendibilityPaper.SectionNine.BridgeFrame
