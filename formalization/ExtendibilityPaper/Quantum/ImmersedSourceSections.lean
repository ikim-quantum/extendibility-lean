import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding
import ExtendibilityPaper.Quantum.ImmersedConstraintsSection

/-! Every physical ball section transports along an embedded source inclusion,
and every target section lying in its image lifts back continuously. -/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

universe u v w w'
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P]
variable {Q : Type w'} [TopologicalSpace Q]
variable {s : Source H P} {t : Source H Q} (e : SourceEmbedding s t)
variable {center : E} {r : ℝ}

/-- A continuous source inclusion transports any ball section. Local
injectivity of the target immersion proves the image section is open. -/
def mapSection (he : Continuous e.map) (b : BallSection s center r) :
    BallSection t center r :=
  BallSection.ofContinuousSection t center r (e.map ∘ b.section)
    (he.comp b.continuous_section) (fun x => (e.physical _).trans (b.right_inverse x))

@[simp] theorem mapSection_section (he : Continuous e.map) (b : BallSection s center r)
    (x : ↥(Metric.ball center r)) :
    (e.mapSection he b).section x = e.map (b.section x) := rfl

@[simp] theorem mapSection_patch (he : Continuous e.map) (b : BallSection s center r) :
    (e.mapSection he b).patch = e.map '' b.patch := Set.range_comp e.map b.section

/-- The unique inverse of the source inclusion on a target ball section. -/
def liftSectionPoint (b : BallSection t center r)
    (hb : b.patch ⊆ Set.range e.map) (x : ↥(Metric.ball center r)) : P :=
  (hb ⟨x, rfl⟩).choose

@[simp] theorem map_liftSectionPoint (b : BallSection t center r)
    (hb : b.patch ⊆ Set.range e.map) (x : ↥(Metric.ball center r)) :
    e.map (e.liftSectionPoint b hb x) = b.section x := (hb ⟨x, rfl⟩).choose_spec

theorem continuous_liftSectionPoint (he : Topology.IsEmbedding e.map)
    (b : BallSection t center r) (hb : b.patch ⊆ Set.range e.map) :
    Continuous (e.liftSectionPoint b hb) := by
  apply he.continuous_iff.mpr
  have hh : e.map ∘ e.liftSectionPoint b hb = b.section := by
    funext x
    exact e.map_liftSectionPoint b hb x
  rw [hh]
  exact b.continuous_section

/-- Every target branch entirely in the source image lifts to a genuine open
source branch. Global openness of the source inclusion is unnecessary. -/
def liftSection (he : Topology.IsEmbedding e.map) (b : BallSection t center r)
    (hb : b.patch ⊆ Set.range e.map) : BallSection s center r :=
  BallSection.ofContinuousSection s center r (e.liftSectionPoint b hb)
    (e.continuous_liftSectionPoint he b hb) (fun x => by
      rw [← e.physical, e.map_liftSectionPoint, b.right_inverse])

@[simp] theorem map_liftSection (he : Topology.IsEmbedding e.map)
    (b : BallSection t center r) (hb : b.patch ⊆ Set.range e.map)
    (x : ↥(Metric.ball center r)) :
    e.map ((e.liftSection he b hb).section x) = b.section x :=
  e.map_liftSectionPoint b hb x

theorem liftSection_patch_image (he : Topology.IsEmbedding e.map)
    (b : BallSection t center r) (hb : b.patch ⊆ Set.range e.map) :
    e.map '' (e.liftSection he b hb).patch = b.patch := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (e.map_liftSection he b hb x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(e.liftSection he b hb).section x, ⟨x, rfl⟩, e.map_liftSection he b hb x⟩

theorem liftSection_patch_subset (he : Topology.IsEmbedding e.map)
    (b : BallSection t center r) {W : Set P} (hbW : b.patch ⊆ e.map '' W) :
    (e.liftSection he b (hbW.trans (Set.image_subset_range _ _))).patch ⊆ W := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨p, hp, hpx⟩ := hbW ⟨x, rfl⟩
  have hh : p = (e.liftSection he b (hbW.trans (Set.image_subset_range _ _))).section x :=
    e.injective (hpx.trans (e.map_liftSection he b _ x).symm)
  exact hh ▸ hp

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapSection,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.liftSection,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.liftSection_patch_image,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.liftSection_patch_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
