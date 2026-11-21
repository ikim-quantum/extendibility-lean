import ExtendibilityPaper.SectionNine.HairpinSeedGeometry
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! Inserting arbitrary axial length in a straight cylindrical boundary
band preserves the original curvature and the very same material collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Topology Filter
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {L R : ℝ}

private theorem shift_mono (hL : 0≤L) : Monotone (shift L) := by
  intro p q h
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (verticalStretchSign_monotone (by norm_num : 0<(1/2:ℝ)) h) (by linarith : 0≤L/2)) _

theorem shift_deriv {t : ℝ} (ht : |t|≥1/2) : deriv (shift L) t=0 := by
  rcases le_or_gt t 0 with h|h
  · rw [abs_of_nonpos h] at ht
    have eq : shift L =ᶠ[𝓝 t] (fun _ => 0) := (eventually_lt_nhds (by linarith : t< -1/4)).mono
      (fun _ hy => shift_neg hy.le L)
    rw [eq.deriv_eq]; simp
  · rw [abs_of_pos h] at ht
    have eq : shift L =ᶠ[𝓝 t] (fun _ => L) := (eventually_gt_nhds (by linarith : (1/4:ℝ)<t)).mono
      (fun _ hy => shift_pos hy.le L)
    rw [eq.deriv_eq]; simp

theorem stretch_derivative (hL : 0≤L) (x v : Hairpin.Ambient d) :
    fderiv ℝ (stretch d hL) x v =
      v + (deriv (shift L) (x 0) * v 0) • axis d := by
  let e := EuclideanSpace.proj (𝕜:=ℝ) (0 : Fin (d+2))
  have hs : ContDiff ℝ ∞ (shift L) := smooth_shift.comp (contDiff_const.prodMk contDiff_id)
  have hf := ((hs.differentiable (by simp) (x 0)).hasDerivAt).comp_hasFDerivAt x e.hasFDerivAt
  let c := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis d)
  have hg := (hasFDerivAt_id x).add (c.hasFDerivAt.comp x hf)
  have eq : (stretch d hL : Hairpin.Ambient d → Hairpin.Ambient d) =
      (fun z => id z + (c ∘ (shift L ∘ e)) z) := funext (stretch_apply hL)
  rw [eq]
  change fderiv ℝ (id + c ∘ shift L ∘ e) x v=_
  rw [hg.fderiv]
  rfl

theorem stretch_nondecreasing_norm (hL : 0≤L) (x v : Hairpin.Ambient d) :
    ‖v‖ ≤ ‖fderiv ℝ (stretch d hL) x v‖ := by
  rw [stretch_derivative]
  have hn := norm_add_sq_real v ((deriv (shift L) (x 0)*v 0) • axis d)
  rw [real_inner_smul_right] at hn
  have hi : inner ℝ v (axis d)=v 0 := by simp [axis,EuclideanSpace.inner_single_right]
  rw [hi] at hn
  have hc := (shift_mono hL).deriv_nonneg (x:=x 0)
  nlinarith [mul_nonneg hc (sq_nonneg (v 0)),sq_nonneg ‖(deriv (shift L) (x 0)*v 0) • axis d‖,
    norm_nonneg (v + (deriv (shift L) (x 0)*v 0) • axis d)]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
variable [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
variable (f : ImmersedRegion (d+2) M N) (ν : f.UnitNormal)

/-- A material straight neck requires only that the boundary normal be
transverse in the indicated open band of the original, finite template. -/
def StraightNeck := ∀ n, |f.boundaryMap n 0|<1/2 → ν.map n 0=0

theorem stretched_tangent (hL : 0≤L) (n : N) (v : TangentSpace (𝓡 ((d+2)-1)) n) :
    (f.postcompose (stretch d hL)).boundaryDerivative n v =
      fderiv ℝ (stretch d hL) (f.boundaryMap n) (f.boundaryDerivative n v) := by
  change mfderiv _ _ ((stretch d hL) ∘ f.boundaryMap) n v=_
  rw [mfderiv_comp n ((stretch d hL).mdifferentiable (by simp) _)
    (f.boundaryMap.contMDiff.mdifferentiable (by simp) _),mfderiv_eq_fderiv]
  rfl

def neckNormal (hn : StraightNeck f ν) (hL : 0≤L) : (f.postcompose (stretch d hL)).UnitNormal where
  map := ν.map
  norm_one := ν.norm_one
  orthogonal n v := by
    rw [stretched_tangent,stretch_derivative,inner_add_left,ν.orthogonal,zero_add,real_inner_smul_left]
    by_cases h : |f.boundaryMap n 0|<1/2
    · simp [axis,EuclideanSpace.inner_single_left,hn n h]
    · rw [shift_deriv (le_of_not_gt h)]; simp

theorem neck_curvature (hn : StraightNeck f ν) (hL : 0≤L) (hR : f.CurvatureBound ν R) :
    (f.postcompose (stretch d hL)).CurvatureBound (neckNormal f ν hn hL) R := by
  intro n v
  rw [stretched_tangent]
  exact (hR n v).trans (stretch_nondecreasing_norm hL _ _)

private theorem neck_segment (hn : StraightNeck f ν) (n : N) (s : ℝ) (hs : 0≤s) (hs' : s≤1/4) :
    shift L ((f.boundaryMap n - s • ν.map n) 0)=shift L (f.boundaryMap n 0) := by
  have hnorm : |ν.map n 0|≤1 := by simpa [Real.norm_eq_abs,ν.norm_one] using PiLp.norm_apply_le (ν.map n) 0
  have he : (f.boundaryMap n - s • ν.map n) 0=f.boundaryMap n 0-s*(ν.map n 0) := by simp
  rw [he]
  by_cases h : |f.boundaryMap n 0|<1/2
  · simp [hn n h]
  · rcases le_or_gt (f.boundaryMap n 0) 0 with h₁|h₁
    · rw [abs_of_nonpos h₁] at h
      rw [shift_neg (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hnorm).1 hs]),shift_neg (by linarith)]
    · rw [abs_of_pos h₁] at h
      rw [shift_pos (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hnorm).2 hs]),shift_pos (by linarith)]

/-- The same source chart is a normal collar at every inserted length. -/
def neckCollar (hn : StraightNeck f ν) (hL : 0≤L) (hR : R≤1/4) (u : f.InnerNormalCollar ν R) :
    (f.postcompose (stretch d hL)).InnerNormalCollar (neckNormal f ν hn hL) R where
  chart := u.chart
  source_eq := u.source_eq
  smooth := u.smooth
  smooth_symm := u.smooth_symm
  boundary_eq := u.boundary_eq
  normal_formula p hp := by
    have hs := ImmersedRegion.collarParameter_nonneg p
    have hs' := hp
    rw [u.source_eq] at hs'
    change ImmersedRegion.collarParameter p<R at hs'
    rw [ImmersedRegion.postcompose_map,u.normal_formula p hp,ImmersedRegion.postcompose_boundaryMap,
      stretch_apply,stretch_apply,neck_segment f ν hn p.1 _ hs (hs'.le.trans hR)]
    change _ = _ - _ • ν.map p.1
    abel

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.neck_curvature,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.neckCollar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
