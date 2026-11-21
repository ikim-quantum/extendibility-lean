import ExtendibilityPaper.Geometry.OutwardNormalFamilyJoint
import ExtendibilityPaper.Geometry.TameParameterCanonical

/-! # Raw jointly smooth tame families are continuous in the genuine C¹ topology
Both the normal family and its tangent-map dependence are derived. No normal
continuity, chosen collar continuity, or assumed local quantum comparison is used.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry

section PartialTangent
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
variable {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tangent maps of the slices of a smooth family vary jointly continuously. -/
theorem continuous_partial_tangentMap (F : P × X → E)
    (hF : ContMDiff (IP.prod IX) 𝓘(ℝ,E) ∞ F) :
    Continuous (fun q : P × TangentBundle IX X => tangentMap IX 𝓘(ℝ,E) (fun x => F (q.1,x)) q.2) := by
  let insert : P × TangentBundle IX X → TangentBundle (IP.prod IX) (P × X) :=
    fun q => ⟨(q.1,q.2.1), (0,q.2.2)⟩
  have hi : Continuous insert := by
    exact (contMDiff_equivTangentBundleProd_symm (n := (∞ : WithTop ℕ∞))).continuous.comp
      ((Bundle.Trivialization.continuous_zeroSection ℝ).prodMap continuous_id)
  have hh := (hF.continuous_tangentMap (by simp)).comp hi
  convert hh using 1
  funext q
  have hc := tangentMap_comp_at (I := IX) (I' := IP.prod IX) (I'' := 𝓘(ℝ,E)) (f := fun x : X => (q.1,x)) (g := F) q.2
    (hF.mdifferentiableAt (by simp)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  simpa only [tangentMap_prod_right, Function.comp_def, insert] using hc

end PartialTangent

namespace TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
variable {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
variable {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- A raw smooth immersion family with pointwise genuine tame geometry defines
a continuous map into the actual compact-open C¹ parameter space. -/
theorem continuous_of_jointly_smooth_immersion (p : P → Point b R)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (p q.1).f.map q.2)) : Continuous p := by
  have hn := contMDiff_normal_joint p hF
  apply continuous_of_uncurry p
  · exact hF.continuous
  · exact continuous_partial_tangentMap _ hF
  · exact hn.continuous
  · exact continuous_partial_tangentMap _ hn

/-- Direct lifting of a raw jointly smooth tame immersion family. -/
theorem continuous_ofTame_family (f : P → ImmersedRegion d M N)
    (hb : ∀ q, (f q).boundary = b) (ht : ∀ q, (f q).IsTame R)
    (hF : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞
      (fun q : P × M => (f q.1).map q.2)) :
    Continuous (fun q => ofTame (f q) (hb q) (ht q)) :=
  continuous_of_jointly_smooth_immersion _ hF

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.continuous_partial_tangentMap,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_of_jointly_smooth_immersion,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_ofTame_family] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
