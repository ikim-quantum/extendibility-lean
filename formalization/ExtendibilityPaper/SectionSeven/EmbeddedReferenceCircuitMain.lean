import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitLine
import ExtendibilityPaper.SectionSeven.EmbeddedReferenceGraphCollar

/-!
# Uniqueness on balls with gates at the reference radius

Manuscript reference: Proposition `prop:ball-unique-0`.

A connected embedded region tame at radius `r` whose outer collar of width
more than `r` is embedded has reference growth at radius `r` in the fixed
standard family. Hence, for an isotopy of embedded regions from a geometric `r`-ball,
each slice with curvature `-(2r)⁻¹ g ≤ K ≤ r⁻¹ g`, an inward `r`-collar and
an embedded outer `2r`-collar, and with every extended slice image inside the
terminal one, the information convex set of the terminal slice has at most
one state. All gates have the reference radius `r`; no working scale below
`r` and no tame radius above `r` is used. In dimension at least two the
circuit is the tent circuit of `EmbeddedReferenceCircuit`; in dimension one
every slice is an interval and the round-ball circuit applies.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuit

open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe Geometry.TameGrowth
open EmbeddedReferenceGate EmbeddedReferenceGraph EmbeddedReferenceTent
open EmbeddedIsotopyUniqueness (range_isBounded completed_image_eq_thickening
  AsymmetricCurvatureBound)

universe u v w

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]

/-- **Reference growth of an embedded tame slice at its tame radius.** A
connected embedded region tame at radius `R`, with embedded outer collar of
width more than `R`, has reference growth at radius `R` in the fixed standard
family. -/
theorem hasReferenceGrowth_of_embedded {b : SmoothBoundary d M N} {R : ℝ}
    (p : Point b R) (hinj : Function.Injective p.f.map)
    (hconn : IsConnected (range p.f.map)) {a w : ℝ} (hRw : R < w) (hwa : w ≤ a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a w))
    {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ R/(294912*(packingBound d 32 : ℝ)^2)) :
    HasReferenceGrowth (standardScheduledConfigurations d micro R) R
      (scheduleGrowth (packingBound d 32) (macroNetScale R)) (range p.f.map) :=
  hasReferenceGrowth_of_twoSidedBalls_connected (twoSidedBalls p hinj hRw hwa hemb)
    (isCompact_range p.f.map.contMDiff.continuous) hconn hmicro hmicroMax

section Main

variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {dataR r micro : ℝ}

/-- **Uniqueness on balls** (manuscript Proposition `prop:ball-unique-0`),
with gates at the reference radius. `F` is a continuous family of embedded
regions. Each slice has an outward unit normal with curvature
`-(2r)⁻¹ g ≤ K ≤ r⁻¹ g`, an inward `r`-collar and an embedded outer
`2r`-collar. `F 0` is onto a geometric `r`-ball, and
`(f_t)_{+2r}(M^{+2r}) ⊆ (f_1)_{+2r}(M^{+2r})` for every slice. Reference
balls inside `Y⁺ = B_{2r}(Y)`, `Y = F 1 (M)`, are available, and the data are
extendible for a family containing the fixed standard family at `(micro, r)`.
Then the set of restrictions to `Y` of `r`-consistent states on `Y⁺` has at
most one element. -/
theorem informationConvexOn_subsingleton_of_embedded_isotopy
    (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    (F : unitInterval → ImmersedRegion d M N)
    (hcont : Continuous (fun x : unitInterval × M => (F x.1).map x.2))
    (normal : ∀ t, (F t).UnitNormal)
    (hcurv : ∀ t, AsymmetricCurvatureBound (F t) (normal t) r)
    (hcollar : ∀ t, Nonempty ((F t).InnerNormalCollar (normal t) r))
    (center : Ambient d) (hround : range (F 0).map = closedBall center r)
    (hinj : ∀ t, Function.Injective (F t).map)
    (hemb : ∀ t, InjOn (WorkingCollar.extendedMap (F t) (normal t) (2*r))
      (WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r)))
    (hcontain : ∀ t, WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) ⊆
      WorkingCollar.extendedMap (F 1) (normal 1) (2*r) ''
        WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U) :
    (data.informationConvexOn (range (F 1).map) (thickening (2*r) (range (F 1).map))
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded.thickening
      (self_subset_thickening (by positivity) _) r hrR).Subsingleton := by
  let pt (t : unitInterval) : Point (F t).boundary r :=
    { f := F t
      boundary_eq := rfl
      normal := normal t
      positive := hr
      curvature := (hcurv t).curvatureBound hr
      collar_exists := hcollar t }
  have himage (t : unitInterval) :
      WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) =
      thickening (2*r) (range (F t).map) :=
    completed_image_eq_thickening (pt t) le_rfl
  have hcontain' : ∀ t, thickening (2*r) (range (F t).map) ⊆
      thickening (2*r) (range (F 1).map) := fun t => by
    rw [← himage t, ← himage 1]
    exact hcontain t
  have hpre : IsPreconnected (univ : Set M) := by
    have hemb0 := (F 0).map.contMDiff.continuous.isClosedEmbedding (hinj 0)
    rw [← hemb0.isInducing.isPreconnected_image, image_univ, hround]
    exact (convex_closedBall center r).isPreconnected
  have hne : (univ : Set M).Nonempty := by
    have hc : center ∈ range (F 0).map := hround ▸ mem_closedBall_self hr.le
    obtain ⟨x, _⟩ := hc
    exact ⟨x, mem_univ x⟩
  have hconn : ∀ t : unitInterval, IsConnected (range (F t).map) := fun t => by
    rw [← image_univ]
    exact ⟨hne.image _, hpre.image _ (F t).map.contMDiff.continuous.continuousOn⟩
  have hgrow : ∀ t : unitInterval, HasReferenceGrowth Γ r
      (scheduleGrowth (packingBound d 32) (macroNetScale r)) (range (F t).map) := fun t =>
    (hasReferenceGrowth_of_embedded (pt t) (hinj t) (hconn t) (by linarith : r < 2*r) le_rfl
      (hemb t) hmicro hmicroMax).mono_family hΓ
  exact informationConvexOn_subsingleton_of_family_growth data hr hrR hmicro hmicroMax hΓ hD
    (fun x : unitInterval × M => (F x.1).map x.2) hcont center hround
    (scheduleGrowth_pos (one_le_packingBound_thirtyTwo d) (macroNetScale_pos hr))
    hgrow hcontain' hadm

end Main

section Manuscript

variable {n : ℕ}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n+1)) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (n + 1 - 1)) N]
variable [IsManifold (𝓡∂ (n+1)) ∞ M] [IsManifold (𝓡 (n + 1 - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {H : AmbientSpinSystem.{0,u} (Ambient (n+1))} {U : Set (Ambient (n+1))}
variable {dataR r micro : ℝ}

/-- **Proposition `prop:ball-unique-0` for the manuscript family.** The data
are extendible for the half-Lipschitz configurations `Λ(micro, r)` at the
reference radius itself. -/
theorem informationConvexOn_subsingleton_of_embedded_isotopy_halfLipschitz
    (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound (n+1) 32 : ℝ)^2))
    (hD : Admission.IsReferenceExtendible data (halfLipschitzConfigurations n micro r))
    (F : unitInterval → ImmersedRegion (n+1) M N)
    (hcont : Continuous (fun x : unitInterval × M => (F x.1).map x.2))
    (normal : ∀ t, (F t).UnitNormal)
    (hcurv : ∀ t, AsymmetricCurvatureBound (F t) (normal t) r)
    (hcollar : ∀ t, Nonempty ((F t).InnerNormalCollar (normal t) r))
    (center : Ambient (n+1)) (hround : range (F 0).map = closedBall center r)
    (hinj : ∀ t, Function.Injective (F t).map)
    (hemb : ∀ t, InjOn (WorkingCollar.extendedMap (F t) (normal t) (2*r))
      (WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r)))
    (hcontain : ∀ t, WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) ⊆
      WorkingCollar.extendedMap (F 1) (normal 1) (2*r) ''
        WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U) :
    (data.informationConvexOn (range (F 1).map) (thickening (2*r) (range (F 1).map))
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded
      (isCompact_range (F 1).map.contMDiff.continuous).isBounded.thickening
      (self_subset_thickening (by positivity) _) r hrR).Subsingleton :=
  informationConvexOn_subsingleton_of_embedded_isotopy data hr hrR hmicro hmicroMax
    (standardScheduledConfigurations_subset_halfLipschitzConfigurations n micro r) hD
    F hcont normal hcurv hcollar center hround hinj hemb hcontain hadm

end Manuscript

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuit.hasReferenceGrowth_of_embedded,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuit.informationConvexOn_subsingleton_of_embedded_isotopy,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuit.informationConvexOn_subsingleton_of_embedded_isotopy_halfLipschitz] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
