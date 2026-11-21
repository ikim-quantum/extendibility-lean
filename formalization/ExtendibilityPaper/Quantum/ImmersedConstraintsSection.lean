import ExtendibilityPaper.Quantum.ImmersedConstraintsReference

/-!
# Continuous sections of immersed source maps

A continuous section of a continuous locally injective map over an open set
is automatically an open embedding. Consequently a physical ball branch can
be supplied as any continuous right inverse, without a separate open-embedding
assumption and without a global openness assumption on the source map.
-/

namespace ExtendibilityPaper.ImmersedConstraints

/-- Local injectivity of the projection makes every continuous section over
an open set an open embedding. The spaces need not be manifolds. -/
theorem isOpenEmbedding_of_continuous_section
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (hloc : IsLocallyInjective f)
    (U : Set Y) (hU : IsOpen U) (σ : U → X) (hσ : Continuous σ)
    (hright : ∀ u, f (σ u) = u.val) : Topology.IsOpenEmbedding σ := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hσ
  · intro u v huv
    apply Subtype.ext
    simpa only [hright] using congrArg f huv
  · intro T hT
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨V, hV, huV, hinj⟩ := hloc (σ u)
    let O : Set Y := Subtype.val '' (T ∩ σ ⁻¹' V)
    have hO : IsOpen O := hU.isOpenMap_subtype_val _ (hT.inter (hV.preimage hσ))
    refine ⟨f ⁻¹' O ∩ V, ?_, (hO.preimage hf).inter hV, ?_⟩
    · rintro x ⟨⟨v, hv, hvx⟩, hxV⟩
      refine ⟨v, hv.1, ?_⟩
      apply hinj hv.2 hxV
      exact (hright v).trans hvx
    · exact ⟨⟨u, ⟨hu, huV⟩, (hright u).symm⟩, huV⟩

namespace BallSection

universe u v w

variable {E : Type u} [MetricSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w} [TopologicalSpace P]

/-- Build a ball branch from a continuous right inverse alone. Local
injectivity already guarantees that its image is open in the source. -/
def ofContinuousSection (s : Source H P) (center : E) (r : ℝ)
    (σ : ↥(Metric.ball center r) → P) (hσ : Continuous σ)
    (hright : ∀ x, s.map (σ x) = x.val) : BallSection s center r where
  «section» := σ
  isOpenEmbedding_section := isOpenEmbedding_of_continuous_section s.map
    s.continuous_map s.locally_injective _ Metric.isOpen_ball σ hσ hright
  right_inverse := hright

@[simp] theorem ofContinuousSection_section (s : Source H P) (center : E) (r : ℝ)
    (σ : ↥(Metric.ball center r) → P) (hσ : Continuous σ)
    (hright : ∀ x, s.map (σ x) = x.val) :
    (ofContinuousSection s center r σ hσ hright).section = σ := rfl

@[simp] theorem ofContinuousSection_patch (s : Source H P) (center : E) (r : ℝ)
    (σ : ↥(Metric.ball center r) → P) (hσ : Continuous σ)
    (hright : ∀ x, s.map (σ x) = x.val) :
    (ofContinuousSection s center r σ hσ hright).patch = Set.range σ := rfl

end BallSection

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.isOpenEmbedding_of_continuous_section,
      ``ExtendibilityPaper.ImmersedConstraints.BallSection.ofContinuousSection] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
