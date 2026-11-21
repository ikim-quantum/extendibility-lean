import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.SmoothLevelHypersurface
import ExtendibilityPaper.Geometry.NormalTubeMetric

/-! # Embedded boundary tameness from an actual regular scalar level

The normal is the normalized gradient pulled back along the literal disk
boundary. Tangency and curvature are differentiated identities, while tube
injectivity follows from the genuine boundary embedding. No disk tameness
certificate or inward collar is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable {Φ : Ambient d → ℝ} {a : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
variable (hlevel : ∀ x : RoundBall.Boundary d, Φ (F.boundaryMap x)=a)
variable (hreg : ∀ x, Φ x=a → 0<‖fderiv ℝ Φ x‖)

include hΦ hlevel in
/-- Differentiating the actual constant boundary level puts every tangent
in the kernel of the actual scalar derivative. -/
theorem boundary_derivative_level_kernel (x : RoundBall.Boundary d)
    (v : TangentSpace (𝓡 (d-1)) x) :
    fderiv ℝ Φ (F.boundaryMap x) (F.toImmersedRegion.boundaryDerivative x v)=0 := by
  have hi := (F.boundaryMap.contMDiff.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt
  have hφ := (hΦ.differentiable (by simp) (F.boundaryMap x)).hasFDerivAt.hasMFDerivAt
  have hc := (hφ.comp x hi).mfderiv
  have he : Φ ∘ F.boundaryMap=fun _ => a := funext hlevel
  rw [he,mfderiv_const] at hc
  exact (congrArg (fun L : TangentSpace (𝓡 (d-1)) x →L[ℝ] ℝ => L v) hc).symm

/-- The actual pulled-back normalized gradient. -/
def regularLevelNormal : F.toImmersedRegion.UnitNormal where
  map := ⟨fun x => SmoothLevel.normal Φ (F.boundaryMap x),by
    intro x
    exact (SmoothLevel.contDiffAt_normal hΦ (hreg _ (hlevel x))).contMDiffAt.comp x
      (F.boundaryMap.contMDiff x)⟩
  norm_one x := SmoothLevel.norm_normal Φ (hreg _ (hlevel x))
  orthogonal x v := by
    rw [real_inner_comm]
    exact SmoothLevel.normal_orthogonal Φ (F.boundaryMap x)
      (F.boundary_derivative_level_kernel hΦ hlevel x v)

@[simp] theorem regularLevelNormal_apply (x : RoundBall.Boundary d) :
    (F.regularLevelNormal hΦ hlevel hreg).map x=SmoothLevel.normal Φ (F.boundaryMap x) := rfl

/-- The manifold derivative of the pulled-back normal is its ambient
Fréchet derivative composed with the actual boundary tangent map. -/
theorem regularLevelNormal_derivative (x : RoundBall.Boundary d) :
    (F.regularLevelNormal hΦ hlevel hreg).derivative x =
      (fderiv ℝ (SmoothLevel.normal Φ) (F.boundaryMap x)).comp
        (F.toImmersedRegion.boundaryDerivative x) := by
  have hi := (F.boundaryMap.contMDiff.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt
  have hn := ((SmoothLevel.contDiffAt_normal hΦ (hreg _ (hlevel x))).differentiableAt (by simp)).hasFDerivAt
  exact (hn.hasMFDerivAt.comp x hi).mfderiv

theorem regularLevelNormal_curvature {κ : ℝ}
    (hshape : ∀ x, Φ x=a → ∀ v : Ambient d,
      κ*‖fderiv ℝ (SmoothLevel.normal Φ) x v‖≤‖v‖) :
    F.toImmersedRegion.CurvatureBound (F.regularLevelNormal hΦ hlevel hreg) κ := by
  intro x v
  rw [regularLevelNormal_derivative]
  exact hshape (F.boundaryMap x) (hlevel x) (F.toImmersedRegion.boundaryDerivative x v)

/-- Injectivity of the actual level normal strip transfers without changing
its depth or assuming global injectivity of any different parametrization. -/
theorem regularLevelNormal_tube_injOn {κ : ℝ}
    (htube : InjOn (NormalTube.normalMap (Subtype.val : {x : Ambient d // Φ x=a} → Ambient d)
      (fun x => SmoothLevel.normal Φ x.val)) (univ ×ˢ Ioo (-κ) κ)) :
    InjOn (WorkingCollar.normalTube F.toImmersedRegion (F.regularLevelNormal hΦ hlevel hreg))
      (univ ×ˢ Ioo (-κ) κ) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  have hx : (⟨F.boundaryMap x,hlevel x⟩ : {z : Ambient d // Φ z=a})=⟨F.boundaryMap y,hlevel y⟩ ∧ t=s := by
    have hi := htube (show (⟨F.boundaryMap x,hlevel x⟩,t)∈_ from ⟨mem_univ _,ht⟩)
      (show (⟨F.boundaryMap y,hlevel y⟩,s)∈_ from ⟨mem_univ _,hs⟩) he
    exact Prod.mk.inj hi
  apply Prod.ext
  · exact F.boundaryMap_injective (congrArg Subtype.val hx.1)
  · exact hx.2

include hΦ hlevel hreg in
/-- Actual scalar regularity, shape control and normal-strip injectivity
suffice for the manuscript's embedded-boundary tameness. -/
theorem isTameBoundary_of_regularLevel {κ : ℝ} (hκ : 0<κ)
    (hshape : ∀ x, Φ x=a → ∀ v : Ambient d,
      κ*‖fderiv ℝ (SmoothLevel.normal Φ) x v‖≤‖v‖)
    (htube : InjOn (NormalTube.normalMap (Subtype.val : {x : Ambient d // Φ x=a} → Ambient d)
      (fun x => SmoothLevel.normal Φ x.val)) (univ ×ˢ Ioo (-κ) κ)) :
    F.IsTameBoundary κ :=
  ⟨hκ,F.regularLevelNormal hΦ hlevel hreg,
    F.regularLevelNormal_curvature hΦ hlevel hreg hshape,
    F.regularLevelNormal_tube_injOn hΦ hlevel hreg htube⟩

include hΦ hreg in
/-- Exact range form for a disk whose boundary is the constructed level. -/
theorem isTameBoundary_of_boundary_eq_level
    (heq : range F.boundaryMap={x | Φ x=a}) {κ : ℝ} (hκ : 0<κ)
    (hshape : ∀ x, Φ x=a → ∀ v : Ambient d,
      κ*‖fderiv ℝ (SmoothLevel.normal Φ) x v‖≤‖v‖)
    (htube : InjOn (NormalTube.normalMap (Subtype.val : {x : Ambient d // Φ x=a} → Ambient d)
      (fun x => SmoothLevel.normal Φ x.val)) (univ ×ˢ Ioo (-κ) κ)) :
    F.IsTameBoundary κ := by
  apply F.isTameBoundary_of_regularLevel hΦ (fun x => ?_) hreg hκ hshape htube
  have hx : F.boundaryMap x∈range F.boundaryMap := ⟨x,rfl⟩
  rwa [heq] at hx
end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularLevelNormal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularLevelNormal_derivative,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularLevelNormal_curvature,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularLevelNormal_tube_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isTameBoundary_of_boundary_eq_level] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
