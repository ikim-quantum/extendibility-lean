import ExtendibilityPaper.Geometry.MicroRecipe
import Mathlib.Topology.MetricSpace.Thickening

/-! Exact four-region bookkeeping for comparison of the constructed bodies.
The interior and support inclusions below are hypotheses of a general set
lemma; the concrete rounded-body proofs discharge them separately. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.Configuration
variable {X : Type*}

def fromRegions (I L U : Set X) : Configuration X := by
  refine ⟨L\U,I\(L∪U),U\L,L∩U,?_,?_,?_,?_,?_,?_⟩ <;>
    apply disjoint_left.mpr <;> intro x hx hy <;> simp_all

@[simp] theorem fromRegions_input (I L U : Set X) : (fromRegions I L U).input=L := by
  ext x
  simp only [fromRegions,input,mem_union,mem_sdiff,mem_inter_iff]
  tauto

@[simp] theorem fromRegions_discardedSide (I L U : Set X) :
    (fromRegions I L U).discardedSide=U := by
  ext x
  simp only [fromRegions,discardedSide,mem_union,mem_sdiff,mem_inter_iff]
  tauto

@[simp] theorem fromRegions_C (I L U : Set X) : (fromRegions I L U).C=I\(L∪U) := rfl

@[simp] theorem fromRegions_support (I L U : Set X) :
    (fromRegions I L U).support=I∪L∪U := by
  ext x
  simp only [fromRegions,support,mem_union,mem_sdiff,mem_inter_iff]
  tauto

/-- The two neighborhood inclusions and actual interior stability away from
the old neighborhoods give exactly the manuscript's four-set order. -/
theorem fromRegions_stronger {I L U I' L' U' : Set X}
    (hL : L'⊆L) (hU : U'⊆U) (hcore : I\(L∪U)⊆I') (hsupport : I'⊆I∪L∪U) :
    Stronger (fromRegions I' L' U') (fromRegions I L U) := by
  refine ⟨by simpa using hL,by simpa using hU,?_,?_⟩
  · intro x hx
    refine ⟨hcore hx,?_⟩
    intro hbad
    exact hx.2 ((union_subset_union hL hU) hbad)
  · rw [fromRegions_support,fromRegions_support]
    intro x hx
    rcases hx with (hx|hx)|hx
    · exact hsupport hx
    · exact Or.inl (Or.inr (hL hx))
    · exact Or.inr (hU hx)
end ExtendibilityPaper.Geometry.MicroRecipe.Configuration

namespace ExtendibilityPaper.Geometry
variable {P X : Type*} [PseudoMetricSpace X]

/-- A pointwise comparison respecting a marked patch gives the exact open
neighborhood inclusion, with a strict distance bound and no closure change. -/
theorem thickening_image_subset_of_marked_close (f g : P → X) (u : P → P)
    {S : Set P} {a δ : ℝ} (hu : MapsTo u S S)
    (hclose : ∀ p∈S, dist (f p) (g (u p))≤δ) :
    thickening a (f '' S) ⊆ thickening (a+δ) (g '' S) := by
  intro x hx
  obtain ⟨_,⟨p,hp,rfl⟩,hd⟩ := mem_thickening_iff.mp hx
  exact mem_thickening_iff.mpr ⟨g (u p),⟨u p,hu hp,rfl⟩,
    (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le hd (hclose p hp))⟩

theorem thickening_image_subset_of_marked_close_of_le (f g : P → X) (u : P → P)
    {S : Set P} {a δ t : ℝ} (hu : MapsTo u S S)
    (hclose : ∀ p∈S, dist (f p) (g (u p))≤δ) (ht : a+δ≤t) :
    thickening a (f '' S) ⊆ thickening t (g '' S) :=
  (thickening_image_subset_of_marked_close f g u hu hclose).trans (thickening_mono ht _)
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.Configuration.fromRegions_stronger,
      ``ExtendibilityPaper.Geometry.thickening_image_subset_of_marked_close,
      ``ExtendibilityPaper.Geometry.thickening_image_subset_of_marked_close_of_le] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
