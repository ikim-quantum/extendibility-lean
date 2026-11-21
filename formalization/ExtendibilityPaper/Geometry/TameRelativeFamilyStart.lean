import ExtendibilityPaper.Geometry.TameRelativeParameters
import Mathlib.Topology.Path

/-! Relative families may start at any already admitted relative region.
Boundary stationarity and continuity propagate its normal agreement. This
allows actual endpoint corrections and a separately constructed middle path
to use one original reference without changing any physical maps.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameRelative.Reference
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable (F : Reference b R fixed)
variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

theorem normal_eq_of_boundary_fixed_from_region (p₀ : Region F)
    (f : X→Point b R) (hf : Continuous f) (x₀ : X) (hbase : f x₀=p₀.val)
    (hfixed : ∀x n, n∈fixed → (f x).f.map (b.inclusion n)=F.base.f.map (b.inclusion n)) :
    ∀x, EqOn (f x).normal.map F.base.normal.map fixed := by
  intro x n hn
  have he := Point.normal_eq_of_fixed_boundary f isPreconnected_univ hf.continuousOn
    (mem_univ x₀) (mem_univ x) F.fixed_clopen.isOpen
    (fun q _ n hn => (hfixed q n hn).trans (hfixed x₀ n hn).symm) hn
  rw [hbase] at he
  exact he.trans (p₀.property.2 hn)

theorem covers_fixed_boundary_family_from_region (p₀ : Region F)
    (f : X→Point b R) (hf : Continuous f) (x₀ : X) (hbase : f x₀=p₀.val)
    (hfixed : ∀x n, n∈fixed → (f x).f.map (b.inclusion n)=F.base.f.map (b.inclusion n)) :
    ∃q : X→Region F, Continuous q ∧ (∀x, (q x).val=f x) ∧ q x₀=p₀ := by
  let hn := F.normal_eq_of_boundary_fixed_from_region p₀ f hf x₀ hbase hfixed
  refine ⟨F.liftFamily f hfixed hn,F.continuous_liftFamily f hf hfixed hn,
    fun _ => rfl,?_⟩
  exact Subtype.ext hbase

theorem lift_path_from_region (p₀ : Region F) {p₁ : Point b R} (γ : Path p₀.val p₁)
    (hfixed : ∀u n, n∈fixed → (γ u).f.map (b.inclusion n)=F.base.f.map (b.inclusion n)) :
    ∃q₁ : Region F, q₁.val=p₁ ∧ ∃δ : Path p₀ q₁, ∀u, (δ u).val=γ u := by
  obtain ⟨q,hq,heq,hq0⟩ := F.covers_fixed_boundary_family_from_region p₀ γ γ.continuous
    0 γ.source hfixed
  let δ : Path p₀ (q 1) := {
    toFun := q
    continuous_toFun := hq
    source' := hq0
    target' := rfl }
  exact ⟨q 1,(heq 1).trans γ.target,δ,heq⟩

end ExtendibilityPaper.Geometry.TameRelative.Reference

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.TameRelative.Reference.normal_eq_of_boundary_fixed_from_region,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.covers_fixed_boundary_family_from_region,
      ``ExtendibilityPaper.Geometry.TameRelative.Reference.lift_path_from_region] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
