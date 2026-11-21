import ExtendibilityPaper.SectionNine.BridgeThreeDiskReference
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The placements of the two reference end disks are ordinary local
diffeomorphisms on their full open interiors. Thus physical holes may be
chosen inside either end with no smoothness assumptions on a placement. -/
noncomputable section
open Set Metric Function Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {p : V}

private theorem smooth_inverse_placement {pack unfold : V → V} {x : V}
    (c : ContinuousAt pack x) (right : ∀ᶠ y in 𝓝 x, unfold (pack y)=y)
    (sm : ContDiffAt ℝ ∞ unfold (pack x)) (reg : RegularAt unfold (pack x)) :
    ContDiffAt ℝ ∞ pack x ∧ RegularAt pack x := by
  let L := ((fderiv ℝ unfold (pack x)).toLinearMap.linearEquivOfInjective
    reg.injective_fderiv rfl).toContinuousLinearEquiv
  have deriv : HasFDerivAt unfold L.toContinuousLinearMap (pack x) := reg.differentiableAt.hasFDerivAt
  let e := sm.toOpenPartialHomeomorph unfold deriv (by simp)
  have hx : pack x ∈ e.source := sm.mem_toOpenPartialHomeomorph_source deriv (by simp)
  have back := right.self_of_nhds
  have eq : pack =ᶠ[𝓝 x] e.symm := by
    filter_upwards [right,c.eventually (e.open_source.mem_nhds hx)] with y hy hsrc
    calc pack y = e.symm (e (pack y)) := (e.left_inv hsrc).symm
         _ = e.symm y := congrArg e.symm hy
  have sy : ContDiffAt ℝ ∞ e.symm x := by
    rw [←back]
    exact sm.to_localInverse deriv (by simp)
  have sp := sy.congr_of_eventuallyEq eq
  exact ⟨sp,regularAt_of_leftInverse (sp.differentiableAt (by simp)) reg.differentiableAt right⟩

omit [FiniteDimensional ℝ V] in
private theorem rim_of_end0_unfold {x : V} (hp : ‖p‖=1) (hx : x∈end0 p) (hr : x∈rim p) :
    ‖unfoldEnd0 p x‖=1 :=
  ((fold_mem_rim_iff hp ((mirror_bijOn hp).mapsTo hx)).mpr ((mirror_mem_rim_iff hp).mpr hr)).1

omit [FiniteDimensional ℝ V] in
private theorem rim_of_end1_unfold {x : V} (hp : ‖p‖=1) (hx : x∈end1 p) (hr : x∈rim1 p) :
    ‖unfoldEnd1 p x‖=1 :=
  rim_of_end0_unfold hp ((sigma_fold_bijOn_end1 hp).mapsTo hx) hr.2

/-- The near placement has full rank at every point of the open end disk. -/
theorem packEnd0_smooth_regular (hp : ‖p‖=1) {w : V} (hw : w∈ball (0:V) 1) :
    ContDiffAt ℝ ∞ (packEnd0 p) w ∧ RegularAt (packEnd0 p) w := by
  have nh := closedBall_mem_nhds_of_mem hw
  have inD := (packEnd0_bijOn hp).mapsTo (ball_subset_closedBall hw)
  have right := (packEnd0_invOn hp).2
  refine smooth_inverse_placement ((continuousOn_packEnd0 hp).continuousAt nh)
    (Filter.Eventually.mono nh right) (contDiffAt_unfoldEnd0 hp inD) (unfoldEnd0_regularAt hp inD ?_)
  intro hr
  have eq := rim_of_end0_unfold hp inD hr
  rw [right (ball_subset_closedBall hw)] at eq
  exact (mem_ball_zero_iff.mp hw).ne eq

/-- The far placement has full rank at every point of the open end disk. -/
theorem packEnd1_smooth_regular (hp : ‖p‖=1) {w : V} (hw : w∈ball (0:V) 1) :
    ContDiffAt ℝ ∞ (packEnd1 p) w ∧ RegularAt (packEnd1 p) w := by
  have nh := closedBall_mem_nhds_of_mem hw
  have inD := (packEnd1_bijOn hp).mapsTo (ball_subset_closedBall hw)
  have right := (packEnd1_invOn hp).2
  refine smooth_inverse_placement ((continuousOn_packEnd1 hp).continuousAt nh)
    (Filter.Eventually.mono nh right) (contDiffAt_unfoldEnd1 hp inD) (unfoldEnd1_regularAt hp inD ?_)
  intro hr
  have eq := rim_of_end1_unfold hp inD hr
  rw [right (ball_subset_closedBall hw)] at eq
  exact (mem_ball_zero_iff.mp hw).ne eq

end ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packEnd0_smooth_regular,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference.packEnd1_smooth_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
