import ExtendibilityPaper.Geometry.InnerCollarDerivative

/-! # The genuine inward collar fixes the outward unit normal
No orientation is chosen. The derivative of the transition between two
inward collars has nonnegative depth, excluding the reversed normal.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.ImmersedRegion
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal₁ normal₂ : f.UnitNormal} {R S : ℝ}

/-- Any two normals admitting genuine inward collars of positive radius agree. -/
theorem InnerNormalCollar.normal_map_eq (u : f.InnerNormalCollar normal₁ R) (hR : 0 < R)
    (w : f.InnerNormalCollar normal₂ S) (hS : 0 < S) (x : N) :
    normal₁.map x = normal₂.map x := by
  let e : Ambient 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let dv := mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1))
    (u.transition w) (x,0) (0,e)
  let t : ℝ := dv.2 0
  have ht : 0 ≤ t := u.transition_depth_derivative_nonneg hR w hS x e (by norm_num [e])
  have he := u.transition_physical_differential hR w hS x (0,e)
  change f.boundaryDerivative x 0 - (1 : ℝ) • normal₁.map x =
    f.boundaryDerivative x dv.1 - t • normal₂.map x at he
  simp only [map_zero, one_smul, zero_sub] at he
  have hn₁ : inner ℝ (normal₁.map x) (normal₁.map x) = 1 := by
    rw [real_inner_self_eq_norm_sq, normal₁.norm_one]; norm_num
  have hn₂ : inner ℝ (normal₂.map x) (normal₂.map x) = 1 := by
    rw [real_inner_self_eq_norm_sq, normal₂.norm_one]; norm_num
  have ha₁ := normal₁.orthogonal x dv.1
  have ha₂ := normal₂.orthogonal x dv.1
  have h₁ := congrArg (fun z => inner ℝ z (normal₁.map x)) he
  have h₂ := congrArg (fun z => inner ℝ z (normal₂.map x)) he
  simp only [inner_neg_left, inner_sub_left, real_inner_smul_left, hn₁, ha₁, zero_sub] at h₁
  simp only [inner_neg_left, inner_sub_left, real_inner_smul_left, hn₂, ha₂, zero_sub, mul_one] at h₂
  have hsym := real_inner_comm (normal₂.map x) (normal₁.map x)
  have ht1 : t = 1 := by nlinarith
  have hi : inner ℝ (normal₁.map x) (normal₂.map x) = 1 := by linarith
  have hnorm : ‖normal₁.map x - normal₂.map x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, normal₁.norm_one, normal₂.norm_one, hi]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Equality includes the bundled smooth maps; the remaining normal fields are proofs. -/
theorem InnerNormalCollar.normal_eq (u : f.InnerNormalCollar normal₁ R) (hR : 0 < R)
    (w : f.InnerNormalCollar normal₂ S) (hS : 0 < S) : normal₁ = normal₂ := by
  have hm : normal₁.map = normal₂.map := ContMDiffMap.ext (u.normal_map_eq hR w hS)
  cases normal₁
  cases normal₂
  cases hm
  rfl

theorem UnitNormal.eq_of_innerCollars (hR : 0 < R) (hS : 0 < S)
    (h₁ : Nonempty (f.InnerNormalCollar normal₁ R))
    (h₂ : Nonempty (f.InnerNormalCollar normal₂ S)) : normal₁ = normal₂ :=
  h₁.some.normal_eq hR h₂.some hS

end ExtendibilityPaper.Geometry.ImmersedRegion

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normal_map_eq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normal_eq,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.UnitNormal.eq_of_innerCollars] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
