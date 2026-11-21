import ExtendibilityPaper.SectionNine.BridgeFrameOuterReadout
import ExtendibilityPaper.Geometry.NormalOffsetCurvature
import ExtendibilityPaper.Geometry.WorkingCollarLocalDerivative

/-! The canonical normal readout is a full-rank annulus, with its signed
depth direction retained in the differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

set_option maxHeartbeats 600000 in
theorem normal_tube_regular (n : f.UnitNormal) {R : ℝ} (curv : f.CurvatureBound n R)
    (z : N × ℝ) (hz : |z.2|<R) :
    Injective (mfderiv ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) (WorkingCollar.normalTube f n) z) := by
  let I := (𝓡 (d-1)).prod 𝓘(ℝ,ℝ)
  have b := (f.boundaryMap.contMDiff.mdifferentiableAt (x:=z.1) (by simp)).hasMFDerivAt.comp z
    (hasMFDerivAt_fst (I:=𝓡 (d-1)) (I':=𝓘(ℝ,ℝ)) z)
  have v := (n.map.contMDiff.mdifferentiableAt (x:=z.1) (by simp)).hasMFDerivAt.comp z
    (hasMFDerivAt_fst (I:=𝓡 (d-1)) (I':=𝓘(ℝ,ℝ)) z)
  have s := hasMFDerivAt_snd (I:=𝓡 (d-1)) (I':=𝓘(ℝ,ℝ)) z
  have eq : mfderiv I (𝓡 d) (WorkingCollar.normalTube f n) z =
      jointNormalDerivative (f.boundaryDerivative z.1) (n.derivative z.1) (n.map z.1) z.2 := by
    have hb : mvfderiv I (f.boundaryMap ∘ Prod.fst) z =
        (f.boundaryDerivative z.1).comp (ContinuousLinearMap.fst ℝ _ _) := b.mfderiv
    have hv : mvfderiv I (n.map ∘ Prod.fst) z =
        (n.derivative z.1).comp (ContinuousLinearMap.fst ℝ _ _) := v.mfderiv
    have ht : mvfderiv I (Prod.snd : N × ℝ→ℝ) z = ContinuousLinearMap.snd ℝ _ _ := s.mfderiv
    change mvfderiv I ((f.boundaryMap ∘ Prod.fst) + (Prod.snd : N × ℝ→ℝ) • (n.map ∘ Prod.fst)) z=_
    rw [mvfderiv_add b.mdifferentiableAt (s.mdifferentiableAt.smul v.mdifferentiableAt),
      mvfderiv_smul s.mdifferentiableAt v.mdifferentiableAt,hb,hv,ht]
    apply ContinuousLinearMap.ext; intro w
    change f.boundaryDerivative z.1 w.1 + (z.2 • n.derivative z.1 w.1 + w.2 • n.map z.1) =
      f.boundaryDerivative z.1 w.1 + z.2 • n.derivative z.1 w.1 + w.2 • n.map z.1

    exact (add_assoc ..).symm
  have hi := joint_normalOffset_injective (V:=Ambient (d-1)) (E:=Ambient d)
    (f.boundaryDerivative z.1) (n.derivative z.1) (n.map z.1)
    (f.boundaryDerivative_injective z.1) (n.norm_one z.1)
    (fun v => (real_inner_comm ..).trans (n.orthogonal z.1 v)) (n.derivative_orthogonal z.1) hz (curv z.1)
  exact eq ▸ hi

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.normal_tube_regular
