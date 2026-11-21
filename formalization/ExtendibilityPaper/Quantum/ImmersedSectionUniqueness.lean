import ExtendibilityPaper.Quantum.ImmersedConstraintsReference
import Mathlib.Topology.SeparatedMap
import Mathlib.Analysis.Convex.Topology

/-! Uniqueness of actual source branches from one common source point.
Local injectivity keeps source sheets distinct, while preconnectedness extends
agreement throughout a physical domain. No global injectivity is used. -/
noncomputable section
open Set Topology
namespace ExtendibilityPaper.ImmersedConstraints

/-- The equalizer of two lifts is both open (local injectivity) and closed
(Hausdorff source); one common value fixes the lift on a preconnected domain. -/
theorem lifts_eq_of_preconnected
    {A X Y : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (F : X → Y) (hF : IsLocallyInjective F) (g h : A → X)
    (hg : Continuous g) (hh : Continuous h)
    (hphysical : ∀ x, F (g x) = F (h x)) (x : A) (hx : g x = h x) : g = h := by
  have hopen : IsOpen {a | g a = h a} :=
    hF.isOpen_eqLocus hg hh (funext hphysical)
  have hclosed : IsClosed {a | g a = h a} := isClosed_eq hg hh
  have heq := (show IsClopen {a | g a = h a} from ⟨hclosed,hopen⟩).eq_univ ⟨x,hx⟩
  funext a
  have ha : a ∈ {a | g a = h a} := by rw [heq]; trivial
  exact ha

namespace BallSection
universe u v w
variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P] [T2Space P]
variable {s : Source H P} {center center' : E} {r r' : ℝ}

/-- Two branches on nested physical balls agree on the entire smaller ball
when their patches share one source point. -/
theorem section_eq_of_subset_of_inter
    (b : BallSection s center r) (c : BallSection s center' r')
    (hconn : IsPreconnected (Metric.ball center r))
    (hsub : Metric.ball center r ⊆ Metric.ball center' r')
    (hinter : (b.patch ∩ c.patch).Nonempty) :
    ∀ x, b.section x = c.section ⟨x.val,hsub x.property⟩ := by
  let : PreconnectedSpace (Metric.ball center r) :=
    isPreconnected_iff_preconnectedSpace.mp hconn
  let j : Metric.ball center r → Metric.ball center' r' := fun x => ⟨x.val,hsub x.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨z,⟨x,hx⟩,⟨y,hy⟩⟩ := hinter
  have hxy : j x = y := Subtype.ext (by
    calc
      x.val = s.map (b.section x) := (b.right_inverse x).symm
      _ = s.map (c.section y) := congrArg s.map (hx.trans hy.symm)
      _ = y.val := c.right_inverse y)
  have he := lifts_eq_of_preconnected s.map s.locally_injective b.section (c.section ∘ j)
    b.continuous_section (c.continuous_section.comp hj)
    (fun x => (b.right_inverse x).trans (c.right_inverse (j x)).symm) x
    (by simpa only [Function.comp_apply,hxy] using hx.trans hy.symm)
  exact congrFun he

theorem patch_subset_of_subset_of_inter
    (b : BallSection s center r) (c : BallSection s center' r')
    (hconn : IsPreconnected (Metric.ball center r))
    (hsub : Metric.ball center r ⊆ Metric.ball center' r')
    (hinter : (b.patch ∩ c.patch).Nonempty) : b.patch ⊆ c.patch := by
  rintro z ⟨x,rfl⟩
  exact ⟨⟨x.val,hsub x.property⟩,(b.section_eq_of_subset_of_inter c hconn hsub hinter x).symm⟩

theorem section_eq_of_inter (b c : BallSection s center r)
    (hconn : IsPreconnected (Metric.ball center r))
    (hinter : (b.patch ∩ c.patch).Nonempty) : b.section = c.section := by
  funext x
  exact b.section_eq_of_subset_of_inter c hconn (Subset.refl _) hinter x

theorem patch_eq_of_inter (b c : BallSection s center r)
    (hconn : IsPreconnected (Metric.ball center r))
    (hinter : (b.patch ∩ c.patch).Nonempty) : b.patch = c.patch := by
  exact congrArg Set.range (b.section_eq_of_inter c hconn hinter)

end BallSection

namespace BallSection
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P] [T2Space P]
variable {s : Source H P} {center center' : E} {r r' : ℝ}

/-- Real normed physical balls are preconnected, so no extra connectedness
assumption is needed for the actual ambient branches. -/
theorem section_eq_of_ball_subset_of_inter
    (b : BallSection s center r) (c : BallSection s center' r')
    (hsub : Metric.ball center r ⊆ Metric.ball center' r')
    (hinter : (b.patch ∩ c.patch).Nonempty) :
    ∀ x, b.section x = c.section ⟨x.val,hsub x.property⟩ :=
  b.section_eq_of_subset_of_inter c (convex_ball _ _).isPreconnected hsub hinter

theorem patch_subset_of_ball_subset_of_inter
    (b : BallSection s center r) (c : BallSection s center' r')
    (hsub : Metric.ball center r ⊆ Metric.ball center' r')
    (hinter : (b.patch ∩ c.patch).Nonempty) : b.patch ⊆ c.patch :=
  b.patch_subset_of_subset_of_inter c (convex_ball _ _).isPreconnected hsub hinter

theorem patch_eq_of_ball_inter (b c : BallSection s center r)
    (hinter : (b.patch ∩ c.patch).Nonempty) : b.patch = c.patch :=
  b.patch_eq_of_inter c (convex_ball _ _).isPreconnected hinter

end BallSection
end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.lifts_eq_of_preconnected,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.section_eq_of_subset_of_inter,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.patch_subset_of_ball_subset_of_inter,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.patch_eq_of_ball_inter] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
