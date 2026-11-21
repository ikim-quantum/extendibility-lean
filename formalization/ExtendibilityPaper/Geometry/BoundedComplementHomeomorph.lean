import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-! # Bounded complementary components under homeomorphisms

The locus excludes the original set explicitly, since a point outside the
ambient subset has an empty connected component in that subset. In proper
metric spaces arbitrary homeomorphisms preserve boundedness by transporting
compact closures. No degree interpretation is used.
-/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- All complementary points whose actual complementary component is bounded. -/
def boundedComplementLocus (S : Set E) : Set E :=
  {x | x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

@[simp] theorem mem_boundedComplementLocus (S : Set E) (x : E) :
    x ∈ boundedComplementLocus S ↔
      x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x) := Iff.rfl

variable [ProperSpace E] [ProperSpace F]

/-- A homeomorphism of proper metric spaces preserves boundedness; no
Lipschitz or linearity condition is needed. -/
theorem homeomorph_isBounded_image_iff (e : E ≃ₜ F) (A : Set E) :
    Bornology.IsBounded (e '' A) ↔ Bornology.IsBounded A := by
  constructor
  · intro hb
    apply (hb.isCompact_closure.image e.symm.continuous).isBounded.subset
    intro x hx
    exact ⟨e x, subset_closure ⟨x,hx,rfl⟩, e.symm_apply_apply x⟩
  · intro hb
    exact (hb.isCompact_closure.image e.continuous).isBounded.subset
      (image_mono subset_closure)

/-- Both complementary membership and boundedness of the actual component
are invariant under the supplied homeomorphism. -/
theorem mem_boundedComplementLocus_image_iff (e : E ≃ₜ F) (S : Set E) (x : E) :
    e x ∈ boundedComplementLocus (e '' S) ↔ x ∈ boundedComplementLocus S := by
  constructor
  · rintro ⟨hnot,hbound⟩
    have hx : x ∉ S := fun h => hnot ⟨x,h,rfl⟩
    refine ⟨hx,?_⟩
    have he := e.image_connectedComponentIn (s:=Sᶜ) hx
    rw [e.image_compl] at he
    apply (homeomorph_isBounded_image_iff e _).mp
    rwa [he]
  · rintro ⟨hx,hbound⟩
    refine ⟨?_,?_⟩
    · rintro ⟨y,hy,he⟩
      exact hx (e.injective he ▸ hy)
    · have he := e.image_connectedComponentIn (s:=Sᶜ) hx
      rw [e.image_compl] at he
      rw [←he]
      exact (homeomorph_isBounded_image_iff e _).mpr hbound

/-- Exact transport of the bounded-complement locus, for arbitrary sets. -/
theorem image_boundedComplementLocus (e : E ≃ₜ F) (S : Set E) :
    e '' boundedComplementLocus S = boundedComplementLocus (e '' S) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_boundedComplementLocus_image_iff e S x).mpr hx
  · intro hy
    refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
    apply (mem_boundedComplementLocus_image_iff e S (e.symm y)).mp
    simpa only [e.apply_symm_apply] using hy

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.boundedComplementLocus,
      ``ExtendibilityPaper.Geometry.mem_boundedComplementLocus,
      ``ExtendibilityPaper.Geometry.homeomorph_isBounded_image_iff,
      ``ExtendibilityPaper.Geometry.mem_boundedComplementLocus_image_iff,
      ``ExtendibilityPaper.Geometry.image_boundedComplementLocus] do
    unless (←getEnv).contains decl do throwError "Missing audited declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
