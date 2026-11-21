import ExtendibilityPaper.Geometry.RoundBallTameSupport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Algebra.Structures

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundBall

variable (d : ℕ) [NeZero d]

instance sphereDimension : Fact (Module.finrank ℝ (Ambient d) = (d-1)+1) :=
  ⟨by simp only [Ambient, finrank_euclideanSpace_fin]; have := NeZero.pos d; omega⟩

abbrev Boundary (d : ℕ) := Metric.sphere (0 : Ambient d) 1

def boundaryBasepoint : Boundary d :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem contMDiff_boundary_coe :
    ContMDiff (𝓡 (d-1)) (𝓡 d) ∞ (fun n : Boundary d => (n : Ambient d)) :=
  contMDiff_coe_sphere

theorem boundary_coe_derivative_injective (n : Boundary d) :
    Function.Injective (mfderiv (𝓡 (d-1)) (𝓡 d)
      (fun n : Boundary d => (n : Ambient d)) n) := by
  convert! injective_mvfderiv_subtypeVal_sphere n

theorem boundary_coe_derivative_orthogonal (n : Boundary d)
    (v : TangentSpace (𝓡 (d-1)) n) :
    @inner ℝ (Ambient d) _ (((mfderiv (𝓡 (d-1)) (𝓡 d)
      (fun n : Boundary d => (n : Ambient d)) n) :
        TangentSpace (𝓡 (d-1)) n →L[ℝ] Ambient d) v) (n : Ambient d) = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mp
  rw [← range_mvfderiv_subtypeVal (n := d-1) n]
  exact ⟨v, rfl⟩

section SmoothHelpers

variable {F H X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
variable [TopologicalSpace X] [ChartedSpace H X]

omit [NeZero d] in
theorem mfderiv_affine {g : X → Ambient d} {x : X}
    (hg : MDifferentiableAt I (𝓡 d) g x) (c : Ambient d) (r : ℝ) :
    mfderiv I (𝓡 d) (fun x => c + r • g x) x = r • mfderiv I (𝓡 d) g x := by
  change mvfderiv I ((fun _ : X => c) + (fun _ : X => r) • g) x = r • mvfderiv I g x
  rw [mvfderiv_add mdifferentiableAt_const (mdifferentiableAt_const.smul hg),
    mvfderiv_const, mvfderiv_smul mdifferentiableAt_const hg, mvfderiv_const]
  simp only [ContinuousLinearMap.zero_smulRight, add_zero, zero_add]

variable {F' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
variable [TopologicalSpace H'] (J : ModelWithCorners ℝ F' H')

/-- Smoothness into a model with corners follows from its ambient coordinates. -/
theorem contMDiffOn_into_model {g : X → H'} {s : Set X}
    (hg : ContMDiffOn I 𝓘(ℝ, F') ∞ (J ∘ g) s) : ContMDiffOn I J ∞ g s := by
  have hh := J.contMDiffOn_symm.comp hg (fun x _ => ⟨g x, rfl⟩)
  simpa only [Function.comp_def, ModelWithCorners.left_inv] using hh

variable [IsManifold I ∞ X]

/-- On an open set, smooth ambient coordinates lift to the standard sphere. -/
theorem contMDiffOn_into_sphere {g : X → Boundary d} {s : Set X} (hs : IsOpen s)
    (hg : ContMDiffOn I (𝓡 d) ∞ (fun x => (g x : Ambient d)) s) :
    ContMDiffOn I (𝓡 (d-1)) ∞ g s := by
  let U : TopologicalSpace.Opens X := ⟨s, hs⟩
  have hU : ContMDiff I (𝓡 d) ∞ (fun x : U => (g x : Ambient d)) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr ((hg x x.property).contMDiffAt (hs.mem_nhds x.property))
  have hsphere : ContMDiff I (𝓡 (d-1)) ∞ (fun x : U => g x) :=
    hU.codRestrict_sphere (fun x => (g x).property)
  intro x hx
  exact (contMDiffAt_subtype_iff.mp (hsphere (⟨x, hx⟩ : U))).contMDiffWithinAt

end SmoothHelpers

namespace RadialCollar

theorem contMDiff_depth : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
    (depth : Boundary d × EuclideanHalfSpace 1 → ℝ) := by
  have hs : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ 1) ∞
      (fun p : Boundary d × EuclideanHalfSpace 1 => p.2) := contMDiff_snd
  exact ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp
    (𝓡∂ 1).contMDiff).comp hs

theorem contMDiffOn_chart_val (n₀ : Boundary d) (r : ℝ) (hr : 0 < r) :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p => ((chart n₀ r hr p : Ball (Ambient d)) : Ambient d)) (chart n₀ r hr).source := by
  have hf : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 d) ∞
      (fun p : Boundary d × EuclideanHalfSpace 1 => (1 - depth p / r) • (p.1 : Ambient d)) :=
    (contMDiff_const.sub ((contMDiff_depth d).div_const r)).smul
      ((contMDiff_boundary_coe d).comp contMDiff_fst)
  exact hf.contMDiffOn.congr (fun p hp => chart_formula n₀ r hr hp)

end RadialCollar
end ExtendibilityPaper.Geometry.RoundBall

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.RoundBall.boundary_coe_derivative_orthogonal,
      ``ExtendibilityPaper.Geometry.RoundBall.mfderiv_affine,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiffOn_into_model,
      ``ExtendibilityPaper.Geometry.RoundBall.contMDiffOn_into_sphere,
      ``ExtendibilityPaper.Geometry.RoundBall.RadialCollar.contMDiffOn_chart_val] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
