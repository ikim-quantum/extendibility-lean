import ExtendibilityPaper.Geometry.HalfSpaceBoundaryCoverage
import ExtendibilityPaper.Geometry.RawFamilyNormalLiftDerivative

/-! Actual boundary-neighborhood coverage of the constructed normal lift.
This transfers the proved half-space inverse through the reference collar's
charts. No open-image or target-collar assumption is used. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- The image of the actual positive strip contains a full source-manifold
neighborhood of every boundary point, including points on its boundary. -/
theorem normalLift_image_mem_nhds_boundary
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary)
    {ε : ℝ} (hε : 0 < ε) (L : N × ℝ → M)
    (hL : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 ε))
    (hLt : MapsTo L (univ ×ˢ Ico 0 ε) u.chart.target)
    (hzero : ∀ n, L (n,0) = g.boundary.inclusion n)
    (hphys : ∀ n, ∀ t ∈ Ico 0 ε, g.map (L (n,t)) =
      g.boundaryMap n - t • (u.inducedNormal hR g hb).map n)
    (n : N) : L '' (univ ×ˢ Ico 0 ε) ∈ 𝓝 (g.boundary.inclusion n) := by
  let I := (𝓡 (d-1)).prod (𝓡∂ 1)
  let p : N × EuclideanHalfSpace 1 := (n,0)
  let e := extChartAt I p
  let T := u.normalLiftTransition L
  let q := normalCoordinateBoundary (d := d) n n
  have hTp : T p = p := u.normalLiftTransition_boundary hR g hb L hzero n
  have hTc : ContinuousAt T p :=
    (u.normalLiftTransition_mdifferentiableAt hε L hL hLt n).continuousAt
  let D := mfderiv I I T p
  let A : (Ambient (d-1) × Ambient 1) ≃L[ℝ] (Ambient (d-1) × Ambient 1) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap
      (u.normalLiftTransition_mfderiv_injective hR g hb hε L hL hLt hzero
        (u.inducedNormal hR g hb) hphys n)).toContinuousLinearEquiv
  have hA : HasFDerivWithinAt (u.normalLiftCoordinateTransition L n)
      (A : _ →L[ℝ] _) (HalfSpaceLocalInverse.halfSpace (depthCovector d) q) q :=
    u.normalLiftCoordinateTransition_hasFDerivWithinAt hR g hb hε L hL hLt hzero n
  have hrange : range I = HalfSpaceLocalInverse.halfSpace (depthCovector d) q :=
    normalCoordinate_range n
  have het : e.target ∈ 𝓝[HalfSpaceLocalInverse.halfSpace (depthCovector d) q] q := by
    rw [← hrange]
    exact extChartAt_target_mem_nhdsWithin p
  have hfixed : ∀ᶠ y in 𝓝 q, depthCovector d (y-q)=0 →
      u.normalLiftCoordinateTransition L n y=y := by
    filter_upwards [eventually_nhdsWithin_iff.mp het] with y hy hflat
    exact u.normalLiftCoordinateTransition_fixed_boundary hR g hb L hzero n
      (hy (show 0 ≤ depthCovector d (y-q) by rw [hflat])) hflat
  let V : Set (Ambient (d-1) × Ambient 1) :=
    e.symm ⁻¹' (normalLiftSource ε ∩ T ⁻¹' e.source)
  have hV : V ∈ 𝓝[HalfSpaceLocalInverse.halfSpace (depthCovector d) q] q := by
    apply mem_nhdsWithin_of_mem_nhds
    apply (continuousAt_extChartAt_symm p).preimage_mem_nhds
    rw [e.left_inv (mem_extChartAt_source p)]
    apply inter_mem ((normalLiftSource_isOpen ε).mem_nhds hε)
    apply hTc.preimage_mem_nhds
    rw [hTp]
    exact extChartAt_source_mem_nhds p
  have hv : 0 < depthCovector d (A (inwardVector d)) :=
    u.normalLiftTransition_inward_depth_pos hR g hb hε L hL hLt hzero hphys n
  have hvin : 0 < depthCovector d (A.symm (A (inwardVector d))) := by
    rw [A.symm_apply_apply]
    simp [inwardVector, depthCovector]
  have himage := HalfSpaceLocalInverse.image_mem_nhdsWithin_of_fixed_boundary
    (depthCovector d) q
    ((u.normalLiftCoordinateTransition_contDiffWithinAt hR g hb hε L hL hLt hzero n).of_le (by simp))
    A hA hfixed (A (inwardVector d)) hv hvin V hV
  rw [← hrange] at himage
  have hback : e.symm '' ((u.normalLiftCoordinateTransition L n) ''
      (V ∩ range I)) ∈ 𝓝 p := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) p]
    exact Filter.image_mem_map himage
  have htransition : T '' normalLiftSource ε ∈ 𝓝 p :=
    Filter.mem_of_superset hback (by
      rintro _ ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨e.symm z, hz.1.1, ?_⟩
      exact (e.left_inv hz.1.2).symm)
  have hout := u.chart.image_mem_nhds (u.boundary_mem_source hR n) htransition
  have hsource : u.chart p = g.boundary.inclusion n := by
    change u.chart (n,0) = g.boundary.inclusion n
    rw [u.boundary_eq n, hb]
  rw [hsource] at hout
  apply Filter.mem_of_superset hout
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨(z.1,collarParameter z), ⟨mem_univ _,collarParameter_nonneg z,hz⟩, ?_⟩
  exact (u.chart.right_inv (hLt (x := (z.1,collarParameter z)) ⟨mem_univ _,collarParameter_nonneg z,hz⟩)).symm

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLift_image_mem_nhds_boundary] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
