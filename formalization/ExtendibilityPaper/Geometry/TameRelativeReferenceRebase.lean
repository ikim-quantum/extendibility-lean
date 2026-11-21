import ExtendibilityPaper.Geometry.TameRelativeParameters
import ExtendibilityPaper.Geometry.TamePointMapExt
import Mathlib.Topology.Path

/-! # Exact rebasing of relative paths

On the same Hausdorff source, a reference is determined by its physical
immersion. Tame-point extensionality determines the normal, and uniqueness
of the full closed collar determines its endpoint as well. Thus rebasing
changes neither path immersions nor any original collar occurrence.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameRelative.Reference
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}

/-- Equality of the base point determines the entire reference, including
the full closed-radius collar. -/
theorem eq_of_base_eq (F G : Reference b R fixed) (h : F.base = G.base) : F = G := by
  cases F with
  | mk p hF c hc =>
    cases G with
    | mk q hG c' hc' =>
      dsimp only at h
      subst q
      have he : c = c' := Subsingleton.elim _ _
      cases he
      rfl

/-- Literal equality of the physical base maps suffices; neither a normal
nor a closed-collar equality is an extra hypothesis. -/
theorem eq_of_base_map_eq (F G : Reference b R fixed)
    (h : ∀ x, F.base.f.map x = G.base.f.map x) : F = G :=
  eq_of_base_eq F G (Point.eq_of_map_eq _ _ h)

/-- The actual closed source region is unchanged by physical rebasing. -/
theorem collar_region_eq_of_base_map_eq (F G : Reference b R fixed)
    (h : ∀ x, F.base.f.map x = G.base.f.map x) : F.collar.region = G.collar.region := by
  cases eq_of_base_map_eq F G h
  rfl

/-- Retain every physical map of the given path while replacing its
reference by the equal literal reference. -/
theorem exists_path_of_base_map_eq
    [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
    (F G : Reference b R fixed)
    (h : ∀ x, F.base.f.map x = G.base.f.map x) {q : Region F}
    (γ : Path (Region.basePoint F) q) :
    ∃ q' : Region G, q'.val = q.val ∧
      ∃ δ : Path (Region.basePoint G) q', ∀ u, (δ u).val = (γ u).val := by
  cases eq_of_base_map_eq F G h
  exact ⟨q,rfl,γ,fun _ => rfl⟩

end ExtendibilityPaper.Geometry.TameRelative.Reference

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.eq_of_base_eq,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.eq_of_base_map_eq,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.collar_region_eq_of_base_map_eq,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_path_of_base_map_eq] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
