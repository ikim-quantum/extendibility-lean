import ExtendibilityPaper.SectionNine.HairpinSeedGeometryTemplate
import ExtendibilityPaper.Geometry.TameGrowthLocalGraph

/-! The physical straight cylinder on the active material sheet forces the
actual template normal to be transverse, independently of its orientation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Topology Filter ContinuousLinearMap
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Hairpin TameParameterSpace
variable {d : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
variable [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
variable (f : ImmersedRegion (d+2) M N) (ν : f.UnitNormal)

private def perp (d : ℕ) := horizontalProjection (axis d)
private theorem perp_eq (z : Hairpin.Ambient d) : perp d z=transverse d z := by
  simp [perp,horizontalProjection_apply,transverse,plane,axis,EuclideanSpace.inner_single_left]

private theorem all_tangents (n : N) (z : Hairpin.Ambient d) (hz : inner ℝ (ν.map n) z=0) :
    ∃ v, f.boundaryDerivative n v=z := by
  have hmem : z∈normalHyperplane (ν.map n) := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz
  obtain ⟨v,hv⟩ := (f.projectedBoundaryDerivative_bijective ν n n (by simp)).2 ⟨z,hmem⟩
  change f.projectedBoundaryDerivative ν n n v=_ at hv
  rw [show f.projectedBoundaryDerivative ν n n=_ from f.projectedBoundary_mfderiv ν n n] at hv
  have h := congrArg Subtype.val hv
  change (projectionToHyperplane (ν.map n) (ν.norm_one n) (f.boundaryDerivative n v) : Hairpin.Ambient d)=z at h
  rw [coe_projectionToHyperplane,horizontalProjection_apply,
    show inner ℝ (ν.map n) (f.boundaryDerivative n v)=0 by rw [real_inner_comm]; exact ν.orthogonal n v] at h
  exact ⟨v,by simpa using h⟩

theorem normal_of_cylindrical_wall (n : N)
    (he : (fun q => ‖transverse d (f.boundaryMap q)‖^2) =ᶠ[𝓝 n] (fun _ => (1/2:ℝ))) :
    ν.map n 0=0 := by
  let u := transverse d (f.boundaryMap n)
  have hu : ‖u‖^2=1/2 := he.eq_of_nhds
  have hu₀ : u 0=0 := by simp [u,transverse]
  have hperp : inner ℝ u (axis d)=0 := by simpa [axis,EuclideanSpace.inner_single_right] using hu₀
  have hrad (v : TangentSpace (𝓡 ((d+2)-1)) n) : inner ℝ u (f.boundaryDerivative n v)=0 := by
    let D := f.boundaryDerivative n
    have h₁ := (perp d).hasMFDerivAt.comp n ((f.boundaryMap.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h₂ := (hasStrictFDerivAt_norm_sq (perp d (f.boundaryMap n))).hasFDerivAt.hasMFDerivAt.comp n h₁
    have hsame : (fun q => ‖perp d (f.boundaryMap q)‖^2) =ᶠ[𝓝 n] (fun _ => (1/2:ℝ)) := by simpa [perp_eq] using he
    have hd := h₂.mfderiv
    change mfderiv (𝓡 ((d+2)-1)) 𝓘(ℝ,ℝ) (fun q => ‖perp d (f.boundaryMap q)‖^2) n =
      (2 • innerSL ℝ (perp d (f.boundaryMap n))).comp ((perp d).comp D) at hd
    have zero : (0 : TangentSpace (𝓡 ((d+2)-1)) n →L[ℝ] ℝ) =
      (2 • innerSL ℝ (perp d (f.boundaryMap n))).comp ((perp d).comp D) := by
      rw [←hd,hsame.mfderiv_eq,mfderiv_const]; rfl
    have hv := congrArg (fun b : TangentSpace (𝓡 ((d+2)-1)) n →L[ℝ] ℝ => b v) zero
    simp only [zero_apply,ContinuousLinearMap.comp_apply,two_smul,add_apply,innerSL_apply_apply] at hv
    rw [perp_eq (f.boundaryMap n)] at hv
    change 0=inner ℝ u (horizontalProjection (axis d) (D v))+inner ℝ u (horizontalProjection (axis d) (D v)) at hv
    simp only [horizontalProjection_apply,inner_sub_right,real_inner_smul_right,hperp,mul_zero,sub_zero] at hv
    change inner ℝ u (D v)=0
    linarith
  let w := (ν.map n 0) • u - (inner ℝ (ν.map n) u) • axis d
  have ha : inner ℝ (ν.map n) (axis d)=ν.map n 0 := by simp [axis,EuclideanSpace.inner_single_right]
  have hw : inner ℝ (ν.map n) w=0 := by simp [w,inner_sub_right,real_inner_smul_right,ha]; ring
  obtain ⟨v,hv⟩ := all_tangents f ν n w hw
  have hv' := hrad v
  rw [hv] at hv'
  simp [w,inner_sub_right,real_inner_smul_right,hperp,real_inner_self_eq_norm_sq,hu] at hv'
  linarith

theorem template_face (n : RoundAnnulus.Boundary (d+2)) :
    dist ((initialShell d).boundaryMap n) (shellCenter d)=4 ∨ dist ((initialShell d).boundaryMap n) (shellCenter d)=9 := by
  have h := congrFun (RoundAnnulus.immersion_boundaryMap (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num)) n
  change (initialShell d).boundaryMap n=_ at h
  rw [h]
  cases n with
  | inl n => right; simp [RoundAnnulus.radialBoundaryMap,dist_eq_norm,norm_smul,RoundBall.Boundary]
  | inr n => left; norm_num [RoundAnnulus.radialBoundaryMap,dist_eq_norm,norm_smul,RoundBall.Boundary]

theorem template_normal (ν : (template d).UnitNormal) (n : RoundAnnulus.Boundary (d+2))
    (hu : (initialShell d).boundaryMap n 0<5) (hb : |(template d).boundaryMap n 0|<1) :
    ν.map n 0=0 := by
  apply normal_of_cylindrical_wall (template d) ν n
  have h₁ : Continuous (fun q => (initialShell d).boundaryMap q 0) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).continuous.comp (initialShell d).boundaryMap.contMDiff.continuous
  have h₂ : Continuous (fun q => |(template d).boundaryMap q 0|) :=
    ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (d+2))).continuous.comp (template d).boundaryMap.contMDiff.continuous).abs
  filter_upwards [h₁.continuousAt.eventually_lt_const hu,h₂.continuousAt.eventually_lt_const hb] with q hq hr
  exact template_boundary_cylindrical ((initialShell d).boundaryMap q) hq (template_face q) hr

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.normal_of_cylindrical_wall,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.template_normal] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
