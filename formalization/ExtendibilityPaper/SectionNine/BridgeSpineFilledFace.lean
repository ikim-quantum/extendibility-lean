import ExtendibilityPaper.SectionNine.BridgeSpineSphereChart
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistance

/-! Recover the orientation test directly from a shared tame filling:
the two physical traces agree and their source neighborhoods enter the filling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]

private theorem regular_filled_level (D : SmoothDiskEmbedding d) {R : ℝ} (tame : D.IsTameBoundary R)
    {p : Ambient d} (hp : p∈frontier D.image) :
    ∃ (H : Ambient d → ℝ) (m : Ambient d →L[ℝ] ℝ), HasFDerivAt H m p ∧ m≠0 ∧
      (∀ x∈frontier D.image, H x=0) ∧ ∀ᶠ x in 𝓝 p, x∈D.image → H x≤0 := by
  obtain ⟨pos,ν,curv,tube⟩ := tame
  let H := D.outwardSignedDistance ν pos tube
  let U := thickening R (range D.boundaryMap)
  have near {z} (hz : z∈frontier D.image) : z∈U :=
    self_subset_thickening pos _ (D.boundaryMap_range_eq_frontier.symm ▸ hz)
  have diff := ((D.contDiffOn_outwardSignedDistance ν pos tube curv) p (near hp)).contDiffAt
    (isOpen_thickening.mem_nhds (near hp))
  refine ⟨H,fderiv ℝ H p,(diff.differentiableAt (by simp)).hasFDerivAt,?_,?_,?_⟩
  · have norm : ‖fderiv ℝ H p‖=1 := D.norm_fderiv_signedNormalHeight _ _
      (D.outwardNormal_curvatureBound ν pos tube curv) (near hp)
    exact norm_ne_zero_iff.mp (norm ▸ one_ne_zero)
  · intro x hx
    exact abs_eq_zero.mp ((D.abs_outwardSignedDistance ν pos tube (near hx)).trans (infDist_zero_of_mem hx))
  · filter_upwards [isOpen_thickening.mem_nhds (near hp)] with x hx using
      (D.mem_image_iff_outwardSignedDistance_nonpos ν pos tube hx).mp

theorem radial_mark_unit (φ : SphereMark d) (n : RoundBall.Boundary d) : radialMark φ n.val=(φ n).val := by
  simpa using radialMark_on_sphere φ n zero_lt_one

private theorem ray_to_unit_exterior (n : RoundBall.Boundary d) :
    Tendsto (fun t : ℝ => (1+t) • n.val) (𝓝[>] 0) (𝓝[unitExterior d] n.val) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : Continuous (fun t : ℝ => (1+t) • n.val) :=
      (continuous_const.add continuous_id).smul continuous_const
    simpa using (h.tendsto 0).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 1≤‖(1+t) • n.val‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [show 0<t from ht]),
      mem_sphere_zero_iff_norm.mp n.property,mul_one]; linarith [show 0<t from ht]

variable {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
  [TopologicalSpace N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N]
  [ChartedSpace (Ambient (d-1)) N'] [Nonempty M] [Nonempty M']

theorem match_of_filled_outer_face (j f : ImmersedRegion d M N) (k g : ImmersedRegion d M' N')
    (ij : Injective j.map) (ik : Injective k.map) (u v : Ambient d) (hu : ‖u‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r) (φ : SphereMark d) (n : RoundBall.Boundary d)
    (D : SmoothDiskEmbedding d) {R : ℝ} (tame : D.IsTameBoundary R)
    (agree : ∀ m : RoundBall.Boundary d, f.map (sphereLift j u r m)=g.map (sphereLift k u r (φ m)))
    (face : ∀ m : RoundBall.Boundary d, f.map (sphereLift j u r m)∈frontier D.image)
    (inside : ∀ᶠ x in 𝓝 (sphereLift j u r n), f.map x∈D.image)
    (inside' : ∀ᶠ y in 𝓝 (sphereLift k u r (φ n)), g.map y∈D.image) :
    CoorientedFaceMatch (physicalFrame f j (sphereLift j u r n)) (physicalFrame g k (sphereLift k u r (φ n)))
      (fderiv ℝ (radialMark φ) n.val) := by
  let A := physicalFrame f j (sphereLift j u r n)
  let B := physicalFrame g k (sphereLift k u r (φ n))
  let F (z : Ambient d) := f.map (sphereLift j u r z)
  let G (z : Ambient d) := g.map (sphereLift k u r (radialMark φ z))
  have ag (m : RoundBall.Boundary d) : F m=G m := by simpa [F,G,radial_mark_unit] using agree m
  obtain ⟨H,h,dh,reg,zero,sub⟩ := regular_filled_level D tame (face n)
  have nz := ne_zero_of_mem_unit_sphere n
  let L := fderiv ℝ (radialMark φ) n.val
  have dφ := (smooth_radialMark φ nz).differentiableAt (by simp) |>.hasFDerivAt
  have maps : MapsTo (radialMark φ) (unitExterior d) (unitExterior d) := fun z hz =>
    show 1≤‖radialMark φ z‖ by rwa [norm_radialMark]
  have dr := sphere_readout_derivative g k ik u v hu sep hr hl model' (φ n)
  have dr' : HasFDerivWithinAt (fun z => g.map (sphereLift k u r z)) (r • B.toContinuousLinearMap)
      (unitExterior d) (radialMark φ n.val) := radial_mark_unit φ n ▸ dr
  have dG := dr'.comp n.val dφ.hasFDerivWithinAt maps
  have eq : (r • B.toContinuousLinearMap).comp L=r • B.toContinuousLinearMap.comp L := by ext1 z; rfl
  change HasFDerivWithinAt G ((r • B.toContinuousLinearMap).comp L) (unitExterior d) n.val at dG
  rw [eq] at dG
  apply face_match_of_sphere_and_side n hr A B L ((LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp
    (regular_radialMark φ nz)) (sphere_readout_derivative f j ij u v hu sep hr hl model n)
    dG ag H h dh reg (fun m => zero _ (face m))
  · have path := (sphere_lift_continuous j ij u v hu sep hr hl model n).tendsto.comp (ray_to_unit_exterior n)
    filter_upwards [path.eventually inside,(f.map.contMDiff.continuous.continuousAt.tendsto.comp path).eventually sub]
      with t hit sh using sh hit
  · have endφ : Tendsto (radialMark φ) (𝓝[unitExterior d] n.val) (𝓝[unitExterior d] (φ n).val) := by
      rw [←radial_mark_unit φ n]
      exact (smooth_radialMark φ nz).continuousAt.continuousWithinAt.tendsto_nhdsWithin maps
    have path := (sphere_lift_continuous k ik u v hu sep hr hl model' (φ n)).tendsto.comp
      (endφ.comp (ray_to_unit_exterior n))
    have sub' : ∀ᶠ z in 𝓝 (g.map (sphereLift k u r (φ n))), z∈D.image → H z≤0 := agree n ▸ sub
    filter_upwards [path.eventually inside',(g.map.contMDiff.continuous.continuousAt.tendsto.comp path).eventually sub']
      with t hit sh using sh hit
end ExtendibilityPaper.SectionNine.BridgeSpine
