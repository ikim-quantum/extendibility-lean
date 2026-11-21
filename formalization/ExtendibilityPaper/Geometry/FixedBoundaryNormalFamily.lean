import ExtendibilityPaper.Geometry.TameGrowthLocalGraph
import ExtendibilityPaper.Geometry.OutwardNormalFamilyLift
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Boundary stationarity fixes the outward normal along connected families

The normal is not added as a stationarity hypothesis. Equality of the boundary
maps on an open set fixes their tangent hyperplanes. Unit normals therefore
have only two possible values; continuity on a preconnected parameter set
fixes their sign. Raw jointly smooth tame families use the genuine C¹ lift.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- A unit vector orthogonal to the actual boundary tangent space equals one
of its two unit normals. The tangent space is proved to fill the hyperplane. -/
theorem UnitNormal.eq_or_eq_neg_of_orthogonal {f : ImmersedRegion d M N}
    (normal : f.UnitNormal) (x : N) (n : Ambient d) (hn : ‖n‖ = 1)
    (horth : ∀ v, inner ℝ (f.boundaryDerivative x v) n = 0) :
    n = normal.map x ∨ n = -normal.map x := by
  let n₀ := normal.map x
  let c := inner ℝ n₀ n
  let z := projectionToHyperplane n₀ (normal.norm_one x) n
  obtain ⟨v, hv⟩ :=
    (f.projectedBoundaryDerivative_bijective normal x x (by simp)).surjective z
  have hv' : f.boundaryDerivative x v = (z : Ambient d) := by
    have he := congrArg Subtype.val hv
    change (f.projectedBoundaryDerivative normal x x) v = z at hv
    dsimp only [projectedBoundaryDerivative] at he
    rw [f.projectedBoundary_mfderiv normal x x] at he
    have hzero : inner ℝ (normal.map x) (f.boundaryDerivative x v) = 0 := by
      rw [real_inner_comm]
      exact normal.orthogonal x v
    simpa only [ContinuousLinearMap.comp_apply, coe_projectionToHyperplane,
      horizontalProjection_apply, hzero, zero_smul, sub_zero] using he
  have hzorth : inner ℝ (z : Ambient d) n = 0 := by rw [← hv']; exact horth v
  have hzn₀ : inner ℝ (z : Ambient d) n₀ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have hzself : inner ℝ (z : Ambient d) (z : Ambient d) = 0 := by
    change inner ℝ (z : Ambient d) (n - c • n₀) = 0
    rw [inner_sub_right, inner_smul_right, hzorth, hzn₀]
    ring
  have hz : (z : Ambient d) = 0 := (inner_self_eq_zero.mp hzself)
  have hnform : n = c • n₀ := by
    exact sub_eq_zero.mp hz
  have hc : |c| = 1 := by
    have hh := congrArg norm hnform
    simpa only [hn, norm_smul, Real.norm_eq_abs, normal.norm_one x, mul_one, n₀]
      using hh.symm
  rcases abs_cases c with h | h
  · left
    have he : c = 1 := h.1.symm.trans hc
    simpa only [he, one_smul, n₀] using hnform
  · right
    have he : c = -1 := by linarith [h.1]
    simpa only [he, neg_one_smul, n₀] using hnform

/-- Locally equal boundary maps have the same literal ambient derivative. -/
theorem boundaryDerivative_eq_of_eqOn {f g : ImmersedRegion d M N}
    {K : Set N} (hK : IsOpen K) (hfg : EqOn f.boundaryMap g.boundaryMap K)
    {x : N} (hx : x ∈ K) : f.boundaryDerivative x = g.boundaryDerivative x := by
  have he : (f.boundaryMap : N → Ambient d) =ᶠ[𝓝 x] g.boundaryMap :=
    Filter.eventually_of_mem (hK.mem_nhds hx) hfg
  have hh := he.mfderiv_eq (I := 𝓡 (d - 1)) (I' := 𝓡 d)
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L => L v) hh

end ImmersedRegion

namespace TameParameterSpace.Point

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {P : Type*} [TopologicalSpace P]

/-- Boundary stationarity on an open boundary set implies normal stationarity
throughout a preconnected continuous family of genuine tame immersions. -/
theorem normal_eq_of_boundary_stationary (F : P → Point b R)
    {S : Set P} (hS : IsPreconnected S) (hF : ContinuousOn F S)
    {p₀ p : P} (hp₀ : p₀ ∈ S) (hp : p ∈ S)
    {K : Set N} (hK : IsOpen K)
    (hfixed : ∀ q ∈ S, EqOn (F q).f.boundaryMap (F p₀).f.boundaryMap K)
    {x : N} (hx : x ∈ K) : (F p).normal.map x = (F p₀).normal.map x := by
  let n₀ := (F p₀).normal.map x
  have hcont : ContinuousOn (fun q => (F q).normal.map x) S :=
    ((continuous_eval_const x).comp continuous_normalContinuous).comp_continuousOn hF
  have hmaps : MapsTo (fun q => (F q).normal.map x) S {n₀, -n₀} := by
    intro q hq
    have he := ImmersedRegion.boundaryDerivative_eq_of_eqOn hK (hfixed q hq) hx
    have hh := (F p₀).normal.eq_or_eq_neg_of_orthogonal x ((F q).normal.map x)
      ((F q).normal.norm_one x) (fun v => by rw [← he]; exact (F q).normal.orthogonal x v)
    simpa only [mem_insert_iff, mem_singleton_iff, n₀] using hh
  exact hS.constant_of_mapsTo (Set.toFinite {n₀, -n₀}).isDiscrete hcont hmaps hp hp₀

/-- The same implication stated with the fixed abstract boundary inclusion. -/
theorem normal_eq_of_fixed_boundary (F : P → Point b R)
    {S : Set P} (hS : IsPreconnected S) (hF : ContinuousOn F S)
    {p₀ p : P} (hp₀ : p₀ ∈ S) (hp : p ∈ S)
    {K : Set N} (hK : IsOpen K)
    (hfixed : ∀ q ∈ S, ∀ x ∈ K,
      (F q).f.map (b.inclusion x) = (F p₀).f.map (b.inclusion x))
    {x : N} (hx : x ∈ K) : (F p).normal.map x = (F p₀).normal.map x := by
  apply normal_eq_of_boundary_stationary F hS hF hp₀ hp hK _ hx
  intro q hq x hx
  change (F q).f.map ((F q).f.boundary.inclusion x) =
    (F p₀).f.map ((F p₀).f.boundary.inclusion x)
  rw [(F q).boundary_eq, (F p₀).boundary_eq]
  exact hfixed q hq x hx

/-- Every physical normal offset on the fixed boundary is stationary too.
This includes the physical formula defining its inward collar. -/
theorem normalOffset_eq_of_boundary_stationary (F : P → Point b R)
    {S : Set P} (hS : IsPreconnected S) (hF : ContinuousOn F S)
    {p₀ p : P} (hp₀ : p₀ ∈ S) (hp : p ∈ S)
    {K : Set N} (hK : IsOpen K)
    (hfixed : ∀ q ∈ S, EqOn (F q).f.boundaryMap (F p₀).f.boundaryMap K)
    {x : N} (hx : x ∈ K) (t : ℝ) :
    (F p).f.normalOffset (F p).normal t x =
      (F p₀).f.normalOffset (F p₀).normal t x := by
  rw [ImmersedRegion.normalOffset, ImmersedRegion.normalOffset, hfixed p hp hx,
    normal_eq_of_boundary_stationary F hS hF hp₀ hp hK hfixed hx]

section SmoothFamily
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- For raw jointly smooth tame immersions, continuity of the outward normals
is derived, so boundary stationarity is the only stationarity assumption. -/
theorem normal_eq_of_jointly_smooth_fixed_boundary
    (f : P → ImmersedRegion d M N) (hb : ∀ q, (f q).boundary = b)
    (ht : ∀ q, (f q).IsTame R)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (f q.1).map q.2))
    {S : Set P} (hS : IsPreconnected S) {p₀ p : P}
    (hp₀ : p₀ ∈ S) (hp : p ∈ S) {K : Set N} (hK : IsOpen K)
    (hfixed : ∀ q ∈ S, ∀ x ∈ K,
      (f q).map (b.inclusion x) = (f p₀).map (b.inclusion x))
    {x : N} (hx : x ∈ K) :
    (ofTame (f p) (hb p) (ht p)).normal.map x =
      (ofTame (f p₀) (hb p₀) (ht p₀)).normal.map x :=
  normal_eq_of_fixed_boundary (fun q => ofTame (f q) (hb q) (ht q)) hS
    (continuous_ofTame_family f hb ht hF).continuousOn hp₀ hp hK hfixed hx

end SmoothFamily

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ImmersedRegion.UnitNormal.eq_or_eq_neg_of_orthogonal,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.boundaryDerivative_eq_of_eqOn,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.normal_eq_of_boundary_stationary,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.normal_eq_of_fixed_boundary,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.normalOffset_eq_of_boundary_stationary,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.normal_eq_of_jointly_smooth_fixed_boundary] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
