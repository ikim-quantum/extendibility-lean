import ExtendibilityPaper.Geometry.NormalOffset
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Differentiating genuine inward collars at their boundary
The physical differential and the nonnegative one-sided transition depth are
derived from the actual collar charts and their smooth inverses. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.Geometry.ImmersedRegion
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

namespace InnerNormalCollar

private def rayLinear (n : Ambient d) : Ambient 1 →L[ℝ] Ambient d :=
  (ContinuousLinearMap.toSpanSingleton ℝ n).comp (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0)

private theorem ray_hasMFDerivAt (x : N) :
    HasMFDerivAt (𝓡∂ 1) (𝓡 d)
      (fun t : EuclideanHalfSpace 1 => f.boundaryMap x - t.val 0 • normal.map x)
      0 (-rayLinear (normal.map x)) := by
  have hh := (rayLinear (normal.map x)).hasFDerivAt.hasMFDerivAt.comp
    (0 : EuclideanHalfSpace 1) (𝓡∂ 1).hasMFDerivAt
  have hs := (hasMFDerivAt_const (I := 𝓡∂ 1) (I' := 𝓡 d) (f.boundaryMap x) 0).sub hh
  have he : ((0 : Ambient 1 →L[ℝ] Ambient d) - (rayLinear (normal.map x)).comp (ContinuousLinearMap.id ℝ (Ambient 1))) =
      -rayLinear (normal.map x) := by ext v; simp
  change HasMFDerivAt (𝓡∂ 1) (𝓡 d)
    (fun t : EuclideanHalfSpace 1 => f.boundaryMap x - t.val 0 • normal.map x) 0
    ((0 : Ambient 1 →L[ℝ] Ambient d) - (rayLinear (normal.map x)).comp (ContinuousLinearMap.id ℝ (Ambient 1))) at hs
  rw [he] at hs
  exact hs

/-- The derivative of a nonnegative boundary depth is nonnegative in every
inward half-space direction. This uses the actual one-sided tangent cone. -/
theorem halfSpace_derivative_nonneg {g : EuclideanHalfSpace 1 → ℝ}
    (hg : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) g 0) (hzero : g 0 = 0)
    (hnonneg : ∀ t, 0 ≤ g t) (v : Ambient 1) (hv : 0 ≤ v 0) :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) g 0 v) := by
  have hz : (0 : Ambient 1) ∈ range (𝓡∂ 1) := ⟨0, rfl⟩
  have hs := (𝓡∂ 1).hasMFDerivWithinAt_symm hz
  have he : (𝓡∂ 1).symm (0 : Ambient 1) = 0 := by
    exact (𝓡∂ 1).left_inv (0 : EuclideanHalfSpace 1)
  have hg' : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) g ((𝓡∂ 1).symm (0 : Ambient 1)) :=
    he.symm ▸ hg
  have hd := hg'.hasMFDerivAt.comp_hasMFDerivWithinAt (0 : Ambient 1) hs
  rw [he] at hd
  have hf := hd.hasFDerivWithinAt
  have hm : IsLocalMinOn (g ∘ (𝓡∂ 1).symm) (range (𝓡∂ 1)) 0 := by
    apply IsMinOn.isLocalMinOn
    intro y hy
    simpa [Function.comp_def, he, hzero] using hnonneg ((𝓡∂ 1).symm y)
  have hv' : v ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hv
  have hc : v ∈ posTangentConeAt (range (𝓡∂ 1)) (0 : Ambient 1) := by
    simpa only [sub_zero] using sub_mem_posTangentConeAt_of_openSegment_subset
      ((𝓡∂ 1).convex_range.openSegment_subset hz hv')
  exact hm.hasFDerivWithinAt_nonneg hf hc

variable (u : f.InnerNormalCollar normal R) (hR : 0 < R)
include hR

theorem boundary_mem_source (x : N) : (x, (0 : EuclideanHalfSpace 1)) ∈ u.chart.source := by
  rw [u.source_eq]
  exact hR

theorem mdifferentiableAt_boundary (x : N) :
    MDifferentiableAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡∂ d) u.chart (x, 0) :=
  (u.smooth _ (u.boundary_mem_source hR x)).mdifferentiableWithinAt (by simp)
    |>.mdifferentiableAt (u.chart.open_source.mem_nhds (u.boundary_mem_source hR x))

theorem physical_mfderiv_boundary (x : N)
    (v : TangentSpace ((𝓡 (d - 1)).prod (𝓡∂ 1)) (x, (0 : EuclideanHalfSpace 1))) :
    mfderiv ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => f.map (u.chart p)) (x, 0) v =
        f.boundaryDerivative x v.1 - v.2 0 • normal.map x := by
  have hd := (f.map.contMDiff.mdifferentiableAt (x := u.chart (x, 0)) (by simp)).comp
    (x, 0) (u.mdifferentiableAt_boundary hR x)
  change MDifferentiableAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡 d)
    (fun p => f.map (u.chart p)) (x, 0) at hd
  rw [mfderiv_prod_eq_add_apply hd]
  have hb : (fun z : N => f.map (u.chart (z, 0))) = f.boundaryMap := by
    funext z
    rw [u.boundary_eq]
    rfl
  rw [hb]
  have he : (fun t : EuclideanHalfSpace 1 => f.map (u.chart (x, t))) =ᶠ[𝓝 0]
      (fun t => f.boundaryMap x - t.val 0 • normal.map x) := by
    have hs := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (u.chart.open_source.mem_nhds (u.boundary_mem_source hR x))
    filter_upwards [hs] with t ht
    exact u.normal_formula (x,t) ht
  rw [he.mfderiv_eq, (ray_hasMFDerivAt (f := f) (normal := normal) x).mfderiv]
  simp only [neg_apply, rayLinear, ContinuousLinearMap.comp_apply]
  exact sub_eq_add_neg _ _ |>.symm

theorem mdifferentiableAt_symm_boundary (x : N) :
    MDifferentiableAt (𝓡∂ d) ((𝓡 (d - 1)).prod (𝓡∂ 1)) u.chart.symm
      (f.boundary.inclusion x) := by
  have ht : f.boundary.inclusion x ∈ u.chart.target := by
    rw [← u.boundary_eq]
    exact u.chart.map_source (u.boundary_mem_source hR x)
  exact (u.smooth_symm _ ht).mdifferentiableWithinAt (by simp)
    |>.mdifferentiableAt (u.chart.open_target.mem_nhds ht)

theorem symm_boundary (x : N) : u.chart.symm (f.boundary.inclusion x) = (x, 0) := by
  rw [← u.boundary_eq]
  exact u.chart.left_inv (u.boundary_mem_source hR x)

variable {normal₂ : f.UnitNormal} {S : ℝ}

def transition (u : f.InnerNormalCollar normal R) (w : f.InnerNormalCollar normal₂ S) :=
  w.chart.symm ∘ u.chart

omit hR in
theorem transition_boundary (w : f.InnerNormalCollar normal₂ S) (hS : 0 < S) (x : N) :
    u.transition w (x, 0) = (x, 0) := by
  rw [transition, Function.comp_apply, u.boundary_eq, w.symm_boundary hS]

theorem mdifferentiableAt_transition_boundary (w : f.InnerNormalCollar normal₂ S)
    (hS : 0 < S) (x : N) :
    MDifferentiableAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) ((𝓡 (d - 1)).prod (𝓡∂ 1))
      (u.transition w) (x, 0) := by
  have hw := w.mdifferentiableAt_symm_boundary hS x
  rw [← u.boundary_eq] at hw
  exact hw.comp _ (u.mdifferentiableAt_boundary hR x)

theorem transition_physical_differential (w : f.InnerNormalCollar normal₂ S)
    (hS : 0 < S) (x : N)
    (v : TangentSpace ((𝓡 (d - 1)).prod (𝓡∂ 1)) (x, (0 : EuclideanHalfSpace 1))) :
    let dv := mfderiv ((𝓡 (d - 1)).prod (𝓡∂ 1)) ((𝓡 (d - 1)).prod (𝓡∂ 1))
      (u.transition w) (x, 0) v
    f.boundaryDerivative x v.1 - v.2 0 • normal.map x =
      f.boundaryDerivative x dv.1 - dv.2 0 • normal₂.map x := by
  dsimp only
  have ht := u.mdifferentiableAt_transition_boundary hR w hS x
  have hp : MDifferentiableAt ((𝓡 (d - 1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => f.map (w.chart p)) (u.transition w (x,0)) := by
    rw [u.transition_boundary w hS x]
    exact (f.map.contMDiff.mdifferentiableAt (by simp)).comp _
      (w.mdifferentiableAt_boundary hS x)
  have he : (fun p => f.map (w.chart (u.transition w p))) =ᶠ[𝓝 (x,0)]
      (fun p => f.map (u.chart p)) := by
    have htarget : u.chart (x,0) ∈ w.chart.target := by
      rw [u.boundary_eq, ← w.boundary_eq]
      exact w.chart.map_source (w.boundary_mem_source hS x)
    have hh := (u.mdifferentiableAt_boundary hR x).continuousAt.preimage_mem_nhds
      (w.chart.open_target.mem_nhds htarget)
    filter_upwards [hh] with p hp
    rw [transition, Function.comp_apply, w.chart.right_inv hp]
  have hc := mfderiv_comp (x,0) hp ht
  have hmv : (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => f.map (w.chart (u.transition w p))) (x,0)) v =
      (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
      (fun p => f.map (u.chart p)) (x,0)) v :=
    congrArg (fun D : (Ambient (d-1) × Ambient 1) →L[ℝ] Ambient d => D v)
      (he.mfderiv_eq (I := (𝓡 (d-1)).prod (𝓡∂ 1)) (I' := 𝓡 d))
  rw [← u.physical_mfderiv_boundary hR x v]
  rw [← hmv]
  change ((mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
    ((fun p => f.map (w.chart p)) ∘ u.transition w) (x,0)) v) = _
  rw [hc]
  change (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d)
    (fun p => f.map (w.chart p)) (u.transition w (x,0))) _ = _
  rw [u.transition_boundary w hS x]
  exact w.physical_mfderiv_boundary hS x _

/-- The genuine transition to another inward collar has nonnegative
first-order inward depth; totalized values outside the chart do not matter. -/
theorem transition_depth_derivative_nonneg (w : f.InnerNormalCollar normal₂ S)
    (hS : 0 < S) (x : N) (v : Ambient 1) (hv : 0 ≤ v 0) :
    0 ≤ (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (u.transition w) (x,0) (0,v)).2 0 := by
  let g : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun t => (u.transition w (x,t)).2
  have ht := u.mdifferentiableAt_transition_boundary hR w hS x
  have hpair : MDifferentiableAt (𝓡∂ 1) ((𝓡 (d-1)).prod (𝓡∂ 1))
      (fun t : EuclideanHalfSpace 1 => (x,t)) 0 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hg : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g 0 :=
    mdifferentiableAt_snd.comp _ (ht.comp _ hpair)
  let proj : Ambient 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hdepth := proj.hasFDerivAt.hasMFDerivAt.comp (g 0) (𝓡∂ 1).hasMFDerivAt
  have htotal := hdepth.comp (0 : EuclideanHalfSpace 1) hg.hasMFDerivAt
  have hnonneg := halfSpace_derivative_nonneg htotal.mdifferentiableAt
    (by simp [g, u.transition_boundary w hS x, proj]; rfl)
    (fun t => (g t).property) v hv
  have hgder : mfderiv (𝓡∂ 1) (𝓡∂ 1) g 0 v =
      (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
        (u.transition w) (x,0) (0,v)).2 := by
    change (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (Prod.snd ∘ (u.transition w ∘ fun t : EuclideanHalfSpace 1 => (x,t))) 0) v = _
    rw [mfderiv_comp _ mdifferentiableAt_snd (ht.comp _ hpair), mfderiv_comp _ ht hpair]
    rw [mfderiv_snd, mfderiv_prod_right]
    rfl
  rw [htotal.mfderiv] at hnonneg
  change 0 ≤ (show Ambient 1 from mfderiv (𝓡∂ 1) (𝓡∂ 1) g 0 v) 0 at hnonneg
  rw [hgder] at hnonneg
  exact hnonneg

end InnerNormalCollar
end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.physical_mfderiv_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.transition_physical_differential,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.transition_depth_derivative_nonneg] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
