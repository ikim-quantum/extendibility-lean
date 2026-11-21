import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Actual ambient postcomposition of an immersed region

The source manifold, boundary inclusion, and source occurrences stay unchanged.
The ambient diffeomorphism proves injectivity of the new differential. Joint
smoothness of a family is derived from its actual ambient evaluation map.
No preservation of a tameness radius or of normal collars is asserted.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable (f : ImmersedRegion d M N)

/-- The raw postcomposition retains the exact original boundary structure. -/
def postcompose (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞) :
    ImmersedRegion d M N where
  boundary := f.boundary
  map := ⟨e ∘ f.map, e.contMDiff.comp f.map.contMDiff⟩
  differential_injective x := by
    change Function.Injective (mfderiv (𝓡∂ d) (𝓡 d) (e ∘ f.map) x)
    rw [mfderiv_comp x (e.mdifferentiable (by simp) (f.map x))
      (f.map.contMDiff.mdifferentiable (by simp) x)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) (f.map x)).injective.comp
      (f.differential_injective x)

variable (e : Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)

@[simp] theorem postcompose_boundary : (f.postcompose e).boundary = f.boundary := rfl

@[simp] theorem postcompose_map (x : M) : (f.postcompose e).map x = e (f.map x) := rfl

@[simp] theorem postcompose_boundaryMap (n : N) :
    (f.postcompose e).boundaryMap n = e (f.boundaryMap n) := rfl

theorem postcompose_mfderiv (x : M) :
    mfderiv (𝓡∂ d) (𝓡 d) (f.postcompose e).map x =
      (mfderiv (𝓡 d) (𝓡 d) e (f.map x)).comp
        (mfderiv (𝓡∂ d) (𝓡 d) f.map x) :=
  mfderiv_comp x (e.mdifferentiable (by simp) (f.map x))
    (f.map.contMDiff.mdifferentiable (by simp) x)

theorem postcompose_range : range (f.postcompose e).map = e '' range f.map :=
  Set.range_comp e f.map

theorem postcompose_boundaryMap_range :
    range (f.postcompose e).boundaryMap = e '' range f.boundaryMap :=
  Set.range_comp e f.boundaryMap

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint smoothness of the ambient family gives a jointly smooth family on
the same fixed manifold with boundary. -/
theorem contMDiff_postcompose_family
    (H : P → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hH : ContDiff ℝ ∞ (fun p : P × Ambient d => H p.1 p.2)) :
    ContMDiff ((𝓘(ℝ, P)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun p : P × M => (f.postcompose (H p.1)).map p.2) :=
  hH.contMDiff.comp (contMDiff_fst.prodMk_space (f.map.contMDiff.comp contMDiff_snd))

theorem contMDiff_postcompose_boundary_family
    (H : P → Diffeomorph (𝓡 d) (𝓡 d) (Ambient d) (Ambient d) ∞)
    (hH : ContDiff ℝ ∞ (fun p : P × Ambient d => H p.1 p.2)) :
    ContMDiff ((𝓘(ℝ, P)).prod (𝓡 (d - 1))) (𝓡 d) ∞
      (fun p : P × N => (f.postcompose (H p.1)).boundaryMap p.2) :=
  hH.contMDiff.comp (contMDiff_fst.prodMk_space (f.boundaryMap.contMDiff.comp contMDiff_snd))

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_map,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundaryMap,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_mfderiv,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_range,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.postcompose_boundaryMap_range,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.contMDiff_postcompose_family,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.contMDiff_postcompose_boundary_family] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
