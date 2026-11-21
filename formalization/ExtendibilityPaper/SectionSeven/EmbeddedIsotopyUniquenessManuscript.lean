import ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness
import ExtendibilityPaper.MainManuscriptFrontend

/-!
# Proposition `prop:ball-unique-0` with the manuscript's microscopic family

The microscopic hypothesis is extendibility over the manuscript family
`Λ(micro, g)` of Definition `def:Lambda-micro`, for an arbitrary sphere
degree. The scale `g` is the working gate scale, a dimension-only fraction of
the reference radius `r`; the geometric hypotheses and the information convex
set are at `r`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness

open _root_.ExtendibilityPaper.Geometry _root_.ExtendibilityPaper.Geometry.TameParameterSpace
open _root_.ExtendibilityPaper.Geometry.MicroRecipe

universe u v w

variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n+1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n+1-1)) N]
variable [IsManifold (𝓡∂ (n+1)) ∞ M] [IsManifold (𝓡 (n+1-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary (n+1) M N}
variable {H : AmbientSpinSystem.{0,u} (Ambient (n+1))} {U : Set (Ambient (n+1))}
variable {dataR r g micro : ℝ}

/-- **Proposition `prop:ball-unique-0`**, with extendibility over the
manuscript family at the working scale. The slices have curvature
`-(2r)⁻¹ g ≤ K ≤ r⁻¹ g` and inward `r`-collars, `F 0` is an embedding onto a
geometric `r`-ball, the terminal outer `2r`-collar is embedded, and
`(f_t)_{+2r}(M^{+2r}) ⊆ (f_1)_{+2r}(M^{+2r})`. Then `IC(F 1 (M))` of
Definition `def:ICS`, at the reference radius `r`, has at most one state. -/
theorem informationConvex_subsingleton_manuscript (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hg : 0 < g) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants (n+1)).microscopic * g)
    (hscale : g ≤ (MainScales.constants (n+1)).macroscopic * r)
    (deg : SphereDegree (Ambient (n+1)))
    (hD : Admission.IsReferenceExtendible data (manuscriptConfigurations n deg micro g))
    (F : unitInterval → ImmersedRegion (n+1) M N) (hb : ∀ t, (F t).boundary = b)
    (hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n+1))) (𝓡 (n+1)) ∞
      (fun x : unitInterval × M => (F x.1).map x.2))
    (normal : ∀ t, (F t).UnitNormal)
    (hcurv : ∀ t, AsymmetricCurvatureBound (F t) (normal t) r)
    (hcollar : ∀ t, Nonempty ((F t).InnerNormalCollar (normal t) r))
    (center : Ambient (n+1)) (hround : range (F 0).map = closedBall center r)
    (hinj : Function.Injective (F 0).map)
    (hcontain : ∀ t, WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) ⊆
      WorkingCollar.extendedMap (F 1) (normal 1) (2*r) ''
        WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r))
    (hemb : InjOn (WorkingCollar.extendedMap (F 1) (normal 1) (2*r))
      (WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r)))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U) :
    (informationConvex data hr hrR (range (F 1).map)
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded).Subsingleton :=
  informationConvex_subsingleton_of_asymmetric data hr hrR hg hmicro hsmall hscale
    (ManuscriptFrontend.isReferenceExtendible_standard_of_manuscript hD)
    F hb hsmooth normal hcurv hcollar center hround hinj hcontain hemb hadm

end ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedIsotopyUniqueness.informationConvex_subsingleton_manuscript] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
