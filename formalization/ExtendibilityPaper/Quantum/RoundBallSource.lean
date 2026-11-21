import ExtendibilityPaper.Geometry.RoundBallCompletion
import ExtendibilityPaper.Quantum.ImmersedConstraintsSection
import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding

/-!
# Actual finite quantum sources for completed round balls

The physical map of the completed round ball is globally injective. Thus an
arbitrary nonnegative outer width gives a compact immersed quantum source,
even when the width is larger than the original ball's radius. Reference
ball patches and visible/witness regions retain their literal open/closed
boundary conventions.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.RoundBallSource

open Geometry Geometry.RoundBall WorkingCollar ImmersedConstraints

universe u
variable {d : ℕ} [NeZero d]

/-- The original closed round ball, with its actual physical site occurrences. -/
def originalSource (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) :
    ImmersedConstraints.Source H (Geometry.RoundBall.Source d) where
  map := physicalMap d center S
  continuous_map := (physicalMap d center S).contMDiff.continuous
  locally_injective := fun x => ⟨univ, isOpen_univ, mem_univ x,
    fun _ _ _ _ h => physicalMap_injective d center S hS h⟩

/-- Global radial injectivity supplies the genuine completed source for every
outer width. Positive working widths may exceed the original radius. -/
def completedSource (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) :
    ImmersedConstraints.Source H (Completion (boundary d) a) where
  map := completedPhysicalMap d center S hS a
  continuous_map := (point d center S hS).continuous_completedMap a
  locally_injective := fun z => ⟨univ, isOpen_univ, mem_univ z,
    fun _ _ _ _ h => completedPhysicalMap_injective d center S hS a h⟩

@[simp] theorem completedSource_map (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) :
    (completedSource H center S hS a).map = (point d center S hS).completedMap a := rfl

theorem completedSource_injective (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) :
    Function.Injective (completedSource H center S hS a).map :=
  completedPhysicalMap_injective d center S hS a

theorem completedSource_range (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a) :
    range (completedSource H center S hS a).map = Metric.closedBall center (S+a) :=
  completedPhysicalMap_range d center S hS a ha

/-- The original occurrence labels are embedded in the same completed source. -/
def originalEmbedding (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) :
    SourceEmbedding (originalSource H center S hS) (completedSource H center S hS a) where
  map := original (boundary d) a
  injective := original_injective (boundary d) a
  physical := completedPhysicalMap_original d center S hS a

def originalBasisEquiv (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) :
    H.ImmersedBasis (physicalMap d center S : Geometry.RoundBall.Source d → Ambient d) ≃
      (completedSource H center S hS a).RegionBasis (visibleRegion (boundary d) a) :=
  (originalEmbedding H center S hS a).originalBasisEquiv

/-- A literal physical open-ball section of this particular completed source. -/
def ballSection (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    (q : Ambient d) (t : ℝ) (hball : Metric.ball q t ⊆ Metric.closedBall center (S+a)) :
    BallSection (completedSource H center S hS a) q t :=
  BallSection.ofContinuousSection _ q t
    (completedSection d center S hS a ha (Metric.ball q t) hball)
    (continuous_completedSection d center S hS a ha _ hball)
    (completedSection_rightInverse d center S hS a ha _ hball)

theorem ballSection_patch (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    (q : Ambient d) (t : ℝ) (hball : Metric.ball q t ⊆ Metric.closedBall center (S+a)) :
    (ballSection H center S hS a ha q t hball).patch =
      (completedSource H center S hS a).map ⁻¹' Metric.ball q t :=
  completedSection_range d center S hS a ha _ hball

/-- Every possible reference-ball branch agrees on its patch, since this
completed source is globally injective. -/
theorem any_ballSection_patch (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ)
    {q : Ambient d} {t : ℝ} (b : BallSection (completedSource H center S hS a) q t) :
    b.patch = (completedSource H center S hS a).map ⁻¹' Metric.ball q t := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change (completedSource H center S hS a).map (b.section x) ∈ Metric.ball q t
    rw [b.right_inverse]
    exact x.property
  · intro hz
    refine ⟨⟨(completedSource H center S hS a).map z, hz⟩, ?_⟩
    apply completedSource_injective H center S hS a
    exact b.right_inverse _

theorem ballSection_exists_iff (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) (ha : 0 ≤ a)
    (q : Ambient d) (t : ℝ) :
    Nonempty (BallSection (completedSource H center S hS a) q t) ↔
      Metric.ball q t ⊆ Metric.closedBall center (S+a) := by
  constructor
  · rintro ⟨b⟩ y hy
    rw [← completedSource_range H center S hS a ha]
    exact ⟨b.section ⟨y, hy⟩, b.right_inverse _⟩
  · intro h
    exact ⟨ballSection H center S hS a ha q t h⟩

theorem visibleRegion_eq_physical (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) :
    visibleRegion (boundary d) a =
      (completedSource H center S hS a).map ⁻¹' Metric.closedBall center S :=
  visibleRegion_eq_preimage_closedBall d center S hS a

theorem visibleRegion_image (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) :
    (completedSource H center S hS a).map '' visibleRegion (boundary d) a =
      Metric.closedBall center S :=
  visibleRegion_physical_image d center S hS a

/-- Positive strict outer depth is exactly a physical open-ball cutoff. -/
theorem witnessRegion_eq_physical (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) {w : ℝ} (hw : 0 < w) :
    witnessRegion (boundary d) a w =
      (completedSource H center S hS a).map ⁻¹' Metric.ball center (S+w) := by
  ext z
  rw [mem_witnessRegion, completion_height_eq_min d center S hS a z]
  change -w < min (S - ‖completedPhysicalMap d center S hS a z - center‖) 0 ↔
    completedPhysicalMap d center S hS a z ∈ Metric.ball center (S+w)
  rw [lt_min_iff, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

theorem witnessRegion_image (H : AmbientSpinSystem.{0,u} (Ambient d))
    (center : Ambient d) (S : ℝ) (hS : 0 < S) (a : ℝ) {w : ℝ}
    (hw : 0 < w) (hwa : w ≤ a) :
    (completedSource H center S hS a).map '' witnessRegion (boundary d) a w =
      Metric.ball center (S+w) := by
  rw [witnessRegion_eq_physical H center S hS a hw]
  apply Set.image_preimage_eq_of_subset
  rw [completedSource_range H center S hS a (hw.le.trans hwa)]
  intro y hy
  exact (Metric.ball_subset_closedBall hy).trans (show S+w ≤ S+a by linarith)

end ExtendibilityPaper.RoundBallSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.RoundBallSource.completedSource,
      ``ExtendibilityPaper.RoundBallSource.completedSource_range,
      ``ExtendibilityPaper.RoundBallSource.originalEmbedding,
      ``ExtendibilityPaper.RoundBallSource.originalBasisEquiv,
      ``ExtendibilityPaper.RoundBallSource.ballSection,
      ``ExtendibilityPaper.RoundBallSource.ballSection_patch,
      ``ExtendibilityPaper.RoundBallSource.any_ballSection_patch,
      ``ExtendibilityPaper.RoundBallSource.ballSection_exists_iff,
      ``ExtendibilityPaper.RoundBallSource.visibleRegion_eq_physical,
      ``ExtendibilityPaper.RoundBallSource.witnessRegion_eq_physical,
      ``ExtendibilityPaper.RoundBallSource.witnessRegion_image] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
