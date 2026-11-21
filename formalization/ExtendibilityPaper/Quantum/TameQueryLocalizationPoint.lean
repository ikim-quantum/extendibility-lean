import ExtendibilityPaper.Quantum.TameQueryLocalization
import ExtendibilityPaper.Quantum.TameRoundBranch
import ExtendibilityPaper.Quantum.TameMacroRecovery
import ExtendibilityPaper.Geometry.TameGrowthQueryCut

/-!
# Actual source localization of reference queries at a tame point

A query meeting the macro support determines an actual anchor on the
original boundary. Curvature constructs its local graph, and uniqueness
of sections identifies the complete query with the controlled inverse
branch. No graph or localization witness is assumed.
-/

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff ENNReal

namespace ExtendibilityPaper.TameQueryLocalizationPoint

open Geometry Geometry.ImmersedRegion Geometry.TameParameterSpace Geometry.WorkingCollar
open TameStateFamily TameRoundBranch ImmersedConstraints

universe u v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}

/-- An active full reference query has controlled literal source
coordinates, derived solely from the actual tame point. -/
theorem exists_source_localization_of_active (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) {center : Ambient d}
    (q : BallSection (workingSource H p (8*r) (by positivity) (by linarith)) center r)
    (hactive : (q.patch ∩ placedSourceSet p (8*r) (8*r)
      (Set.univ ×ˢ Icc (-5*r/2) (7*r/2))).Nonempty) :
    letI : CompactSpace N := b.compactSpace
    letI : T2Space N := b.embedding.t2Space
    ∃ y : N, ∃ A : Set (N × ℝ),
      q.patch = placedSourceSet p (8*r) (8*r) A ∧
      A ⊆ Set.univ ×ˢ Ioo (-(8*r)) (8*r) ∧
      (∀ z ∈ A, p.f.boundaryEDist y z.1 < ENNReal.ofReal (8*r)) ∧
      (∀ z ∈ A, ∀ z' ∈ A, |z.2-z'.2| < 4*r) ∧
      p.f.sourceOffsetMap p.normal '' A = ball center r := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  change (q.patch ∩ outwardPlacement hu.some (8*r) (8*r) ''
    (bandProjection (8*r) (8*r) ⁻¹' (Set.univ ×ˢ Icc (-5*r/2) (7*r/2)))).Nonempty at hactive
  obtain ⟨z,hzq,w,hw,hwz⟩ := hactive
  obtain ⟨g⟩ := hc.exists_uniform_boundaryGraph hR w.1
  have hanchor : outwardPlacement hu.some (8*r) (8*r) w ∈ q.patch := hwz ▸ hzq
  obtain ⟨A,hA⟩ := TameQueryLocalization.exists_source_localization_of_anchor
    g hc hR hu.some hr hscale _ rfl q hw.2 w.2.property hanchor
  exact ⟨w.1,A,hA⟩

/-- Actual cut membership recovers the original signed height, without
confusing inward points with the untouched source core. -/
theorem source_subset_sublevel_of_placed_subset_cut (p : Point b R)
    {a t : ℝ} (ha : 0 ≤ a) (haR : a < R) {A : Set (N × ℝ)}
    (hA : A ⊆ Set.univ ×ˢ Icc (-a) a)
    (hcut : placedSourceSet p a a A ⊆ TameMacroRecovery.cut p a t) :
    A ⊆ {z | z.2 ≤ t} := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact source_subset_sublevel_of_placed_subset_cutRegion hu.some a a ha haR t
    (fun z hz => (hA hz).2) hcut

/-- A query inside the macro output cut inherits the required upper source
height in addition to full localization and its unchanged physical image. -/
theorem exists_source_localization_of_active_cut (p : Point b R) {r : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) {center : Ambient d}
    (q : BallSection (workingSource H p (8*r) (by positivity) (by linarith)) center r)
    (hactive : (q.patch ∩ placedSourceSet p (8*r) (8*r)
      (Set.univ ×ˢ Icc (-5*r/2) (7*r/2))).Nonempty)
    (hcut : q.patch ⊆ TameMacroRecovery.cut p (8*r) (3*r)) :
    letI : CompactSpace N := b.compactSpace
    letI : T2Space N := b.embedding.t2Space
    ∃ y : N, ∃ A : Set (N × ℝ),
      q.patch = placedSourceSet p (8*r) (8*r) A ∧
      A ⊆ Set.univ ×ˢ Ioo (-(8*r)) (8*r) ∧
      (∀ z ∈ A, p.f.boundaryEDist y z.1 < ENNReal.ofReal (8*r)) ∧
      (∀ z ∈ A, ∀ z' ∈ A, |z.2-z'.2| < 4*r) ∧
      p.f.sourceOffsetMap p.normal '' A = ball center r ∧
      ∀ z ∈ A, z.2 ≤ 3*r := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨y,A,hpatch,hstrip,hboundary,hdiam,himage⟩ :=
    exists_source_localization_of_active p hr hscale q hactive
  refine ⟨y,A,hpatch,hstrip,hboundary,hdiam,himage,?_⟩
  apply source_subset_sublevel_of_placed_subset_cut p (a := 8*r) (by positivity) (by linarith)
  · intro z hz
    exact ⟨mem_univ _,(hstrip hz).2.1.le,(hstrip hz).2.2.le⟩
  · rwa [← hpatch]

end ExtendibilityPaper.TameQueryLocalizationPoint

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameQueryLocalizationPoint.exists_source_localization_of_active,
      ``ExtendibilityPaper.TameQueryLocalizationPoint.source_subset_sublevel_of_placed_subset_cut,
      ``ExtendibilityPaper.TameQueryLocalizationPoint.exists_source_localization_of_active_cut] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
