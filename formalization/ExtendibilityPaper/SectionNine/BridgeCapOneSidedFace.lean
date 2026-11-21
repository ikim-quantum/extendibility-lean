import ExtendibilityPaper.SectionNine.BridgeCapClosedFacePlacement
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Derive the normal orientation of an attaching face from its actual
one-sided material incidence, including along the rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

private theorem defining_slope {D : P → ℝ} (x : E) (hx : x∈closedBall 0 1)
    (zero : ∀ z∈closedBall (0:E) 1, D (0,z)=0)
    (smooth : DifferentiableAt ℝ D (0,x)) (reg : fderiv ℝ D (0,x)≠0)
    (side : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤D (t,x)) : 0<fderiv ℝ D (0,x) (1,0) := by
  let L := fderiv ℝ D (0,x)
  have uniq : UniqueDiffOn ℝ (closedBall (0:E) 1) := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0,mem_ball_self zero_lt_one⟩)
  have tangent (v : E) : L (0,v)=0 := by
    have der := smooth.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) x)
    have hconst : HasFDerivWithinAt (D ∘ fun z : E => (0,z)) 0 (closedBall 0 1) x :=
      (hasFDerivWithinAt_const (𝕜:=ℝ) (0:ℝ) x (closedBall (0:E) 1)).congr zero (zero x hx)
    exact congrArg (fun M : E →L[ℝ] ℝ => M v)
      ((der.hasFDerivWithinAt.fderivWithin (uniq x hx)).symm.trans (hconst.fderivWithin (uniq x hx)))
  have ray : HasDerivAt (fun t : ℝ => (t,x)) ((1,0):P) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
  have der := smooth.hasFDerivAt.comp_hasDerivAt (0:ℝ) ray
  have nonneg : 0≤L (1,0) := by
    apply ge_of_tendsto der.tendsto_slope_zero_right
    filter_upwards [side,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t h ht
    simp only [comp_apply,zero_add,zero x hx,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) h
  apply lt_of_le_of_ne nonneg
  intro h
  apply reg; apply ContinuousLinearMap.ext; intro q
  have split : q=q.1 • ((1,0):P)+(0,q.2) := by ext <;> simp
  change L q=0
  calc
    L q = L (q.1 • ((1,0):P)+(0,q.2)) := congrArg L split
    _ = 0 := by rw [map_add,map_smul,←h,tangent,smul_zero,add_zero]

/-- The collar is only required to enter the closed cap on the material
side of each ray. Full rank and the embedded face force strict, uniformly
oriented crossing even at its boundary. -/
theorem closed_face_orientation (c : OpenPartialHomeomorph P V)
    (cover : {0} ×ˢ closedBall (0:E) 1 ⊆ c.source)
    (sc : ContDiffOn ℝ ∞ c c.source) (sic : ContDiffOn ℝ ∞ c.symm c.target)
    (face : ∀ x∈closedBall (0:E) 1, ‖c (0,x)‖=1)
    (side : ∀ x∈closedBall (0:E) 1, ∀ᶠ t in 𝓝[>] (0:ℝ), ‖c (t,x)‖≤1) :
    ∀ x∈closedBall (0:E) 1, 0<fderiv ℝ (fun p => 1-‖c p‖^2) (0,x) (1,0) := by
  intro x hx
  let p : P := (0,x)
  have hp : p∈c.source := cover ⟨rfl,hx⟩
  have dc := (sc.contDiffAt (c.open_source.mem_nhds hp)).differentiableAt (by simp)
  have di := (sic.contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have normSmooth : ContDiff ℝ ∞ (fun y : V => ‖y‖^2) := contDiff_norm_sq ℝ
  have sd := normSmooth.differentiable (by simp) (c p)
  apply defining_slope (D:=fun p => 1-‖c p‖^2) x hx (fun z hz => by simp [face z hz]) ((sd.comp p dc).const_sub 1)
  · intro bad
    let v := fderiv ℝ c.symm (c p) (c p)
    have near : c ∘ c.symm =ᶠ[𝓝 (c p)] id :=
      mem_of_superset (c.open_target.mem_nhds (c.map_source hp)) (fun _ hy => c.right_inv hy)
    rw [←c.left_inv hp] at dc
    have comp := dc.hasFDerivAt.comp (c p) di.hasFDerivAt
    have undo := comp.unique ((hasFDerivAt_id (c p)).congr_of_eventuallyEq near)
    have sur : fderiv ℝ c p v=c p := by
      rw [c.left_inv hp] at undo
      exact congrArg (fun D : V →L[ℝ] V => D (c p)) undo
    change fderiv ℝ (fun p => 1-‖c p‖^2) p=0 at bad
    rw [fderiv_const_sub,show (fun y : P => ‖c y‖^2)=(fun y : V => ‖y‖^2) ∘ c from rfl,
      fderiv_comp _ sd (sc.contDiffAt (c.open_source.mem_nhds hp) |>.differentiableAt (by simp)),
      fderiv_norm_sq_apply] at bad
    have val := congrArg (fun D : P →L[ℝ] ℝ => D v) bad
    simp only [neg_apply,ContinuousLinearMap.comp_apply,smul_apply,
      sur,innerSL_apply_apply,real_inner_self_eq_norm_sq,
      zero_apply] at val
    have unit : ‖c p‖=1 := face x hx
    norm_num [unit] at val
  · filter_upwards [side x hx] with t ht
    nlinarith [sq_nonneg (1-‖c (t,x)‖),mul_nonneg (sub_nonneg.mpr ht) (add_nonneg zero_le_one (norm_nonneg (c (t,x))))]
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
