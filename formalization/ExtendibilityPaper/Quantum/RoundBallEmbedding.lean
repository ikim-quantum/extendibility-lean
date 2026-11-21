import ExtendibilityPaper.Quantum.RoundBallStateFamily
import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding

/-!
# A completed round ball inside one immersed source branch

The inclusion uses the chosen physical ball section throughout. Its source
is the actual compact completion used by the round-ball state family. The
target source need not be Hausdorff or globally injective: only the selected
section is used, and every image identity retains its patch explicitly.
-/

noncomputable section
open Set Topology

namespace ExtendibilityPaper.ImmersedConstraints.BallSection

open Geometry WorkingCollar

universe u v
variable {d : ℕ} [NeZero d]
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type v} [TopologicalSpace P]
variable {s : Source H P} {center : Ambient d} {q : ℝ}

/-- The completed round ball's physical map, corestricted to the chosen
physical ball containing its entire completion. -/
def roundBallPhysicalToBall (_b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    Completion (Geometry.RoundBall.boundary d) (3*r) → Metric.ball center q :=
  fun x => ⟨(RoundBallStateFamily.source H c S r hr hrS).map x, hball (by
    rw [← RoundBallSource.completedSource_range H c S (hr.trans_le hrS) (3*r) (by linarith)]
    exact mem_range_self x)⟩

theorem continuous_roundBallPhysicalToBall (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    Continuous (b.roundBallPhysicalToBall c S r hr hrS hball) :=
  (RoundBallStateFamily.source H c S r hr hrS).continuous_map.subtype_mk _

theorem roundBallPhysicalToBall_injective (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    Function.Injective (b.roundBallPhysicalToBall c S r hr hrS hball) := by
  intro x y hxy
  exact RoundBallSource.completedSource_injective H c S (hr.trans_le hrS) (3*r)
    (congrArg Subtype.val hxy)

/-- A genuine injective physical source inclusion into one chosen branch. -/
def roundBallEmbedding (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    SourceEmbedding (RoundBallStateFamily.source H c S r hr hrS) s where
  map := b.section ∘ b.roundBallPhysicalToBall c S r hr hrS hball
  injective := b.section_injective.comp (b.roundBallPhysicalToBall_injective c S r hr hrS hball)
  physical _x := b.right_inverse _

theorem continuous_roundBallEmbedding (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    Continuous (b.roundBallEmbedding c S r hr hrS hball).map :=
  b.continuous_section.comp (b.continuous_roundBallPhysicalToBall c S r hr hrS hball)

/-- The compact round-ball map embeds into the metric physical ball, and
the selected section then embeds it into the possibly non-Hausdorff source. -/
theorem isEmbedding_roundBallEmbedding (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    Topology.IsEmbedding (b.roundBallEmbedding c S r hr hrS hball).map :=
  b.isOpenEmbedding_section.isEmbedding.comp
    ((b.continuous_roundBallPhysicalToBall c S r hr hrS hball).isClosedEmbedding
      (b.roundBallPhysicalToBall_injective c S r hr hrS hball)).isEmbedding

theorem roundBallEmbedding_mem_patch (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q)
    (x : Completion (Geometry.RoundBall.boundary d) (3*r)) :
    (b.roundBallEmbedding c S r hr hrS hball).map x ∈ b.patch :=
  ⟨b.roundBallPhysicalToBall c S r hr hrS hball x,rfl⟩

/-- Any physical image of a region is retained on exactly the chosen branch. -/
theorem roundBallEmbedding_image_of_physical_image (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q)
    {A : Set (Completion (Geometry.RoundBall.boundary d) (3*r))} {V : Set (Ambient d)}
    (himage : (RoundBallStateFamily.source H c S r hr hrS).map '' A = V) :
    (b.roundBallEmbedding c S r hr hrS hball).map '' A = b.patch ∩ s.map ⁻¹' V := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨b.roundBallEmbedding_mem_patch c S r hr hrS hball x,?_⟩
    change s.map ((b.roundBallEmbedding c S r hr hrS hball).map x) ∈ V
    rw [(b.roundBallEmbedding c S r hr hrS hball).physical,himage.symm]
    exact ⟨x,hx,rfl⟩
  · rintro ⟨hzpatch,hz⟩
    have hzimage : s.map z ∈ (RoundBallStateFamily.source H c S r hr hrS).map '' A := by
      rw [himage]
      exact hz
    obtain ⟨x,hx,hxz⟩ := hzimage
    refine ⟨x,hx,b.map_injective_on_patch
      (b.roundBallEmbedding_mem_patch c S r hr hrS hball x) hzpatch ?_⟩
    exact ((b.roundBallEmbedding c S r hr hrS hball).physical x).trans hxz

theorem range_roundBallEmbedding (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    range (b.roundBallEmbedding c S r hr hrS hball).map =
      b.patch ∩ s.map ⁻¹' Metric.closedBall c (S+3*r) := by
  simpa only [image_univ] using
    b.roundBallEmbedding_image_of_physical_image c S r hr hrS hball
      (A:=univ) (V:=Metric.closedBall c (S+3*r)) (by
        simpa only [image_univ] using
          RoundBallSource.completedSource_range H c S (hr.trans_le hrS) (3*r) (by linarith))

theorem roundBallEmbedding_visible_image (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    (b.roundBallEmbedding c S r hr hrS hball).map '' RoundBallStateFamily.visible r =
      b.patch ∩ s.map ⁻¹' Metric.closedBall c S :=
  b.roundBallEmbedding_image_of_physical_image c S r hr hrS hball
    (RoundBallSource.visibleRegion_image H c S (hr.trans_le hrS) (3*r))

theorem roundBallEmbedding_witness_image (b : BallSection s center q)
    (c : Ambient d) (S r : ℝ) (hr : 0 < r) (hrS : r ≤ S)
    (hball : Metric.closedBall c (S+3*r) ⊆ Metric.ball center q) :
    (b.roundBallEmbedding c S r hr hrS hball).map '' RoundBallStateFamily.witness r =
      b.patch ∩ s.map ⁻¹' Metric.ball c (S+2*r) :=
  b.roundBallEmbedding_image_of_physical_image c S r hr hrS hball
    (RoundBallStateFamily.witness_physical_image H c S r hr hrS)

end ExtendibilityPaper.ImmersedConstraints.BallSection

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.roundBallEmbedding,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.continuous_roundBallEmbedding,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.isEmbedding_roundBallEmbedding,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.roundBallEmbedding_image_of_physical_image,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.range_roundBallEmbedding,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.roundBallEmbedding_visible_image,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.roundBallEmbedding_witness_image] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
