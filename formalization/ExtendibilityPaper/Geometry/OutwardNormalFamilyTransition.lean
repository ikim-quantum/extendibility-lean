import ExtendibilityPaper.Geometry.InnerCollarDerivative

/-! # Comparing inward collars for different immersions of the same source
The charts share the intrinsic boundary parametrization. Their transition
fixes the boundary and has nonnegative inward depth derivative, independently
of the immersions' physical positions or chosen normals.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f g : ImmersedRegion d M N} {normal : f.UnitNormal} {normal₂ : g.UnitNormal}
variable {R S : ℝ}
variable (u : f.InnerNormalCollar normal R) (hR : 0 < R) (hboundary : f.boundary = g.boundary)
include hR

def crossTransition (u : f.InnerNormalCollar normal R) (w : g.InnerNormalCollar normal₂ S) :=
  w.chart.symm ∘ u.chart

include hboundary

omit hR in
theorem crossTransition_boundary (w : g.InnerNormalCollar normal₂ S) (hS : 0 < S) (x : N) :
    u.crossTransition w (x, 0) = (x, 0) := by
  rw [crossTransition, Function.comp_apply, u.boundary_eq, hboundary, w.symm_boundary hS]

theorem mdifferentiableAt_crossTransition_boundary (w : g.InnerNormalCollar normal₂ S)
    (hS : 0 < S) (x : N) :
    MDifferentiableAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) ((𝓡 (d - 1)).prod (𝓡∂ 1))
      (u.crossTransition w) (x, 0) := by
  have hw := w.mdifferentiableAt_symm_boundary hS x
  rw [← hboundary, ← u.boundary_eq] at hw
  exact hw.comp _ (u.mdifferentiableAt_boundary hR x)

theorem crossTransition_physical_differential (w : g.InnerNormalCollar normal₂ S)
    (hS : 0 < S) (x : N)
    (v : TangentSpace ((𝓡 (d - 1)).prod (𝓡∂ 1)) (x, (0 : EuclideanHalfSpace 1))) :
    let dv := mfderiv ((𝓡 (d - 1)).prod (𝓡∂ 1)) ((𝓡 (d - 1)).prod (𝓡∂ 1))
      (u.crossTransition w) (x, 0) v
    mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (u.chart p)) (x,0) v =
      g.boundaryDerivative x dv.1 - dv.2 0 • normal₂.map x := by
  dsimp only
  have ht := u.mdifferentiableAt_crossTransition_boundary hR hboundary w hS x
  have hp : MDifferentiableAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (w.chart p)) (u.crossTransition w (x,0)) := by
    rw [u.crossTransition_boundary hboundary w hS x]
    exact (g.map.contMDiff.mdifferentiableAt (by simp)).comp _
      (w.mdifferentiableAt_boundary hS x)
  have he : (fun p => g.map (w.chart (u.crossTransition w p))) =ᶠ[𝓝 (x,0)]
      (fun p => g.map (u.chart p)) := by
    have htarget : u.chart (x,0) ∈ w.chart.target := by
      rw [u.boundary_eq, hboundary, ← w.boundary_eq]
      exact w.chart.map_source (w.boundary_mem_source hS x)
    have hh := (u.mdifferentiableAt_boundary hR x).continuousAt.preimage_mem_nhds
      (w.chart.open_target.mem_nhds htarget)
    filter_upwards [hh] with p hp
    rw [crossTransition, Function.comp_apply, w.chart.right_inv hp]
  have hc := mfderiv_comp (x,0) hp ht
  have hmv : (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (w.chart (u.crossTransition w p))) (x,0)) v =
      (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (u.chart p)) (x,0)) v :=
    congrArg (fun D : (Ambient (d-1) × Ambient 1) →L[ℝ] Ambient d => D v)
      (he.mfderiv_eq (I := (𝓡 (d-1)).prod (𝓡∂ 1)) (I' := 𝓡 d))
  rw [← hmv]
  change ((mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
    ((fun p => g.map (w.chart p)) ∘ u.crossTransition w) (x,0)) v) = _
  rw [hc]
  change (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
    (fun p => g.map (w.chart p)) (u.crossTransition w (x,0))) _ = _
  rw [u.crossTransition_boundary hboundary w hS x]
  exact w.physical_mfderiv_boundary hS x _

/-- The genuine crossTransition to another inward collar has nonnegative
first-order inward depth; totalized values outside the chart do not matter. -/
theorem crossTransition_depth_derivative_nonneg (w : g.InnerNormalCollar normal₂ S)
    (hS : 0 < S) (x : N) (v : Ambient 1) (hv : 0 ≤ v 0) :
    0 ≤ (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (u.crossTransition w) (x,0) (0,v)).2 0 := by
  let g : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun t => (u.crossTransition w (x,t)).2
  have ht := u.mdifferentiableAt_crossTransition_boundary hR hboundary w hS x
  have hpair : MDifferentiableAt (𝓡∂ 1) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (fun t : EuclideanHalfSpace 1 => (x,t)) 0 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g 0 :=
    mdifferentiableAt_snd.comp _ (ht.comp _ hpair)
  let proj : Ambient 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hdepth := proj.hasFDerivAt.hasMFDerivAt.comp (g 0) (𝓡∂ 1).hasMFDerivAt
  have htotal := hdepth.comp (0 : EuclideanHalfSpace 1) hg.hasMFDerivAt
  have hnonneg := halfSpace_derivative_nonneg htotal.mdifferentiableAt
    (by simp [g, u.crossTransition_boundary hboundary w hS x, proj]; rfl)
    (fun t => (g t).property) v hv
  have hgder : mfderiv (𝓡∂ 1) (𝓡∂ 1) g 0 v =
      (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
        (u.crossTransition w) (x,0) (0,v)).2 := by
    change (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (Prod.snd ∘ (u.crossTransition w ∘ fun t : EuclideanHalfSpace 1 => (x,t))) 0) v = _
    rw [mfderiv_comp _ mdifferentiableAt_snd (ht.comp _ hpair), mfderiv_comp _ ht hpair]
    rw [mfderiv_snd, mfderiv_prod_right]
    rfl
  rw [htotal.mfderiv] at hnonneg
  change 0 ≤ (show Ambient 1 from mfderiv (𝓡∂ 1) (𝓡∂ 1) g 0 v) 0 at hnonneg
  rw [hgder] at hnonneg
  exact hnonneg

/-- Fixed reference collar coordinates identify every other immersion's
boundary tangent directions using the common intrinsic parametrization. -/
theorem reference_physical_tangent (x : N) (v : TangentSpace (𝓡 (d-1)) x) :
    mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (u.chart p)) (x,0) (v,0) = g.boundaryDerivative x v := by
  have hd : MDifferentiableAt ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (u.chart p)) (x,0) :=
    (g.map.contMDiff.mdifferentiableAt (by simp)).comp _ (u.mdifferentiableAt_boundary hR x)
  rw [mfderiv_prod_eq_add_apply hd]
  have hb : (fun z : N => g.map (u.chart (z,0))) = g.boundaryMap := by
    funext z
    rw [u.boundary_eq, hboundary]
    rfl
  rw [hb, map_zero, add_zero]
  rfl

/-- The sign certificate is derived from genuine inward collars, even when
the reference collar belongs to a different physical immersion. -/
theorem reference_inward_sign (w : g.InnerNormalCollar normal₂ S) (hS : 0 < S)
    (x : N) (v : Ambient 1) (hv : 0 ≤ v 0) :
    inner ℝ (show Ambient d from mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => g.map (u.chart p)) (x,0) (0,v)) (normal₂.map x) ≤ 0 := by
  have he := u.crossTransition_physical_differential hR hboundary w hS x (0,v)
  have ht := u.crossTransition_depth_derivative_nonneg hR hboundary w hS x v hv
  rw [he]
  rw [inner_sub_left, normal₂.orthogonal, real_inner_smul_left,
    real_inner_self_eq_norm_sq, normal₂.norm_one]
  norm_num
  exact ht

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.crossTransition_depth_derivative_nonneg,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.reference_physical_tangent,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.reference_inward_sign] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
