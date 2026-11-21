import ExtendibilityPaper.SectionNine.BridgeFrameReadoutRegular
import ExtendibilityPaper.Geometry.RoundAnnulusTame

/-! The retained signed-depth normal strip gives an actual immersed copy
of the labeled readout annulus with its original manifold-with-boundary
coordinates, including at both endpoint faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

def readoutDepth (r : ℝ) (t : unitInterval) : ℝ := r*(t.val-1)

private theorem smoothDepth (r : ℝ) : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (readoutDepth r) :=
  contMDiff_const.mul (contMDiff_subtypeVal_Icc.sub contMDiff_const)

private theorem regularDepth {r : ℝ} (hr : 0<r) (t : unitInterval) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (readoutDepth r) t) := by
  have h := (contMDiff_subtypeVal_Icc (n:=∞) (x:=0) (y:=1)).mdifferentiableAt (x:=t) (by simp)
  change Injective (mvfderiv (𝓡∂ 1) ((fun _ : unitInterval => r) * ((fun x => x.val) - fun _ => 1)) t)
  rw [mvfderiv_mul mdifferentiableAt_const (h.sub mdifferentiableAt_const),mvfderiv_sub h mdifferentiableAt_const,
    mvfderiv_const,mvfderiv_const,smul_zero,add_zero,sub_zero]
  intro a b he
  apply (isImmersionOfComplement_subtypeVal_Icc (x:=0) (y:=1) (n:=∞)).mfderiv_injective (by simp) t
  exact smul_right_injective (M:=ℝ) hr.ne' he

theorem smooth_readout_parameters (j : RoundBall.Boundary d → N)
    (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j) (r : ℝ) :
    ContMDiff (𝓡∂ d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ (Prod.map j (readoutDepth r) : RoundAnnulus.Source d → N × ℝ) :=
  (sj.prodMap (smoothDepth r)).comp (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d))

theorem regular_readout_parameters (j : RoundBall.Boundary d → N)
    (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j) (rj : ∀ n, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j n)) {r : ℝ} (hr : 0<r)
    (z : RoundAnnulus.Source d) :
    Injective (mfderiv (𝓡∂ d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (Prod.map j (readoutDepth r)) z) := by
  let I := (𝓡 (d-1)).prod (𝓡∂ 1)
  let J := (𝓡 (d-1)).prod 𝓘(ℝ,ℝ)
  let G := Prod.map j (readoutDepth r)
  have sp : ContMDiff I J ∞ G := sj.prodMap (smoothDepth r)
  have ch := mfderiv_comp z (sp.mdifferentiableAt (by simp))
    ((ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d)).mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ d) J G z=_ at ch
  rw [ch]
  apply Function.Injective.comp _ (ProductHalfSpaceModel.mfderiv_fromHalfSpace_injective d (RoundAnnulus.Source d) z)
  change Injective (mfderiv I J (Prod.map j (readoutDepth r)) z)
  rw [mfderiv_prodMap (sj.mdifferentiableAt (by simp)) ((smoothDepth r).mdifferentiableAt (by simp))]
  intro x y h
  exact Prod.ext (rj z.1 (congrArg Prod.fst h)) (regularDepth hr z.2 (congrArg Prod.snd h))

def normalAnnulus (n : f.UnitNormal) (j : RoundBall.Boundary d → N)
    (sj : ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j) (rj : ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x))
    {r R : ℝ} (hr : 0<r) (smaller : r<R) (curv : f.CurvatureBound n R) :
    ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) := by
  let G := WorkingCollar.normalTube f n
  let P := Prod.map j (readoutDepth r)
  have sG : ContMDiff ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ G :=
    (f.boundaryMap.contMDiff.comp contMDiff_fst).add (contMDiff_snd.smul (n.map.contMDiff.comp contMDiff_fst))
  have sp := smooth_readout_parameters j sj r
  refine ⟨RoundAnnulus.boundary d,⟨G ∘ P,sG.comp sp⟩,fun z => ?_⟩
  change Injective (mfderiv (𝓡∂ d) (𝓡 d) (G ∘ P) z)
  rw [mfderiv_comp z (sG.mdifferentiableAt (by simp)) (sp.mdifferentiableAt (by simp))]
  apply (normal_tube_regular n curv (P z) ?_).comp (regular_readout_parameters j sj rj hr z)
  change |r*(z.2.val-1)|<R
  rw [abs_mul,abs_of_pos hr,abs_of_nonpos (sub_nonpos.mpr z.2.property.2)]
  nlinarith [mul_nonneg hr.le z.2.property.1]

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.normalAnnulus
