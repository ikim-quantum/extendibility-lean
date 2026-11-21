import ExtendibilityPaper.Geometry.OutwardNormalFamilyCovector
import ExtendibilityPaper.Geometry.OutwardNormalFamilyTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The actual outward normal in fixed reference collar coordinates -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar
open OutwardNormalFamily
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f g : ImmersedRegion d M N} {normal : f.UnitNormal} {normal₂ : g.UnitNormal}
variable {R S : ℝ}

/-- The actual differential in fixed reference collar coordinates is invertible. -/
def referenceDifferentialEquiv (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (x : N) : (Ambient (d-1) × Ambient 1) ≃L[ℝ] Ambient d := by
  let hu : u.chart.MDifferentiable ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) :=
    ⟨u.smooth.mdifferentiableOn (by simp), u.smooth_symm.mdifferentiableOn (by simp)⟩
  let du := hu.mfderiv (u.boundary_mem_source hR x)
  let A : Ambient d →L[ℝ] Ambient d := mfderiv (𝓡∂ d) (𝓡 d) g.map (u.chart (x,0))
  let dg : Ambient d ≃L[ℝ] Ambient d :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap (g.differential_injective _)).toContinuousLinearEquiv
  exact du.trans dg

theorem referenceDifferentialEquiv_apply (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (x : N) (v : Ambient (d-1) × Ambient 1) :
    u.referenceDifferentialEquiv hR g x v =
      mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) (fun p => g.map (u.chart p)) (x,0) v := by
  have hh := mfderiv_comp (x,0) (g.map.contMDiff.mdifferentiableAt (by simp))
    (u.mdifferentiableAt_boundary hR x)
  change _ = (mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) (g.map ∘ u.chart) (x,0)) v
  rw [hh]
  rfl

def depthCovector (d : ℕ) : (Ambient (d-1) × Ambient 1) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).comp (ContinuousLinearMap.snd ℝ _ _)

def inwardVector (d : ℕ) : Ambient (d-1) × Ambient 1 :=
  (0, WithLp.toLp 2 (fun _ => (1 : ℝ)))

/-- A genuine collar, even for a different immersion, identifies its normal
with the fixed reference-coordinate inverse-dual formula. -/
theorem normal_eq_referenceFormula (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (hboundary : f.boundary = g.boundary) (w : g.InnerNormalCollar normal₂ S)
    (hS : 0 < S) (x : N) :
    normal₂.map x = -(‖dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)‖⁻¹ •
      dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)) := by
  apply normal_eq_dualFormula _ _ (v₀ := inwardVector d) (by rfl) (normal₂.norm_one x)
  · intro v hv
    have hv₂ : v.2 = 0 := by
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact hv
    rw [referenceDifferentialEquiv_apply]
    obtain ⟨v₁,v₂⟩ := v
    dsimp at hv₂
    subst v₂
    rw [u.reference_physical_tangent hR hboundary]
    exact normal₂.orthogonal x v₁
  · rw [referenceDifferentialEquiv_apply]
    exact u.reference_inward_sign hR hboundary w hS x _ (by norm_num [inwardVector])

end ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.referenceDifferentialEquiv_apply,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normal_eq_referenceFormula] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
