import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit
import ExtendibilityPaper.Quantum.ImmersedSourceSections

/-!
# Geometric admitted provenance under a source embedding

An injective source inclusion carries the actual ball sections and the same
physical configurations into a new host. The source and target data domains
and admission radii are independent: target admission is checked at the
original target radius, without extending data or shrinking that radius.
No quantum state, recovery, or local extendibility is used here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.ImmersedConstraints
open Set Geometry.MicroRecipe
universe u v w w'
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] {Q : Type w'} [TopologicalSpace Q]
variable {s : Source H P} {t : Source H Q}

namespace SourceEmbedding
variable (e : SourceEmbedding s t) (he : Continuous e.map)

/-- Transporting a branch retains exactly its own source sheet over any
physical region, rather than adding other sheets of the target source. -/
theorem mapSection_patch_inter_preimage {center : E} {r : ℝ}
    (b : BallSection s center r) (V : Set E) :
    (e.mapSection he b).patch ∩ t.map ⁻¹' V = e.map '' (b.patch ∩ s.map ⁻¹' V) := by
  rw [e.mapSection_patch]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,by simpa only [mem_preimage,e.physical] using hy⟩,rfl⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,by simpa only [mem_preimage,e.physical] using hy⟩

/-- The transported source gate is literally the injective image of the
original gate, with the physical gate itself unchanged. -/
theorem mapSection_sourceGate {center : E} {r : ℝ}
    (b : BallSection s center r) (g : Geometry.Gate E) :
    (e.mapSection he b).sourceGate g = (b.sourceGate g).image e.map := by
  unfold BallSection.sourceGate Geometry.Gate.image
  rw [Geometry.Gate.mk.injEq]
  exact ⟨e.mapSection_patch_inter_preimage he b g.support,
    e.mapSection_patch_inter_preimage he b g.input,
    e.mapSection_patch_inter_preimage he b g.output⟩

variable {Usrc Utgt : Set E} {Rsrc Rtgt r : ℝ}
variable {Wsrc : Set P} {Wtgt : Set Q} {Γ : Set (Configuration E)}
variable (hW : e.map '' Wsrc ⊆ Wtgt)

/-- Re-admit the same physical recipe at the target data radius. The target
admission is independent of the source's chart or data radius. -/
def mapAdmittedRecipe (q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ)
    (hadmit : Metric.ball q.query.center Rtgt ⊆ Utgt) :
    AdmittedRecipe t (U:=Utgt) (R:=Rtgt) Wtgt r Γ where
  query := {
    center := q.query.center
    branch := e.mapSection he q.query.branch
    patch_subset := by
      rw [e.mapSection_patch]
      exact (image_mono q.query.patch_subset).trans hW
    data_admitted := hadmit }
  configuration := q.configuration
  allowed := q.allowed
  enclosed := q.enclosed

@[simp] theorem mapAdmittedRecipe_configuration
    (q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ)
    (hadmit : Metric.ball q.query.center Rtgt ⊆ Utgt) :
    (e.mapAdmittedRecipe he hW q hadmit).configuration = q.configuration := rfl

@[simp] theorem mapAdmittedRecipe_center
    (q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ)
    (hadmit : Metric.ball q.query.center Rtgt ⊆ Utgt) :
    (e.mapAdmittedRecipe he hW q hadmit).query.center = q.query.center := rfl

theorem mapAdmittedRecipe_sourceGate
    (q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ)
    (hadmit : Metric.ball q.query.center Rtgt ⊆ Utgt) :
    (e.mapAdmittedRecipe he hW q hadmit).query.branch.sourceGate
      (e.mapAdmittedRecipe he hW q hadmit).configuration.toGate =
      (q.query.branch.sourceGate q.configuration.toGate).image e.map :=
  e.mapSection_sourceGate he q.query.branch q.configuration.toGate

include e hW in
/-- A target buffer around all host points supplies original-radius
admission at every transported branch center. -/
theorem recipe_admitted_of_host_buffer (hr : 0<r)
    (hbuffer : ∀ x∈Wtgt, Metric.ball (t.map x) Rtgt ⊆ Utgt)
    (q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ) :
    Metric.ball q.query.center Rtgt ⊆ Utgt := by
  let x : Metric.ball q.query.center r := ⟨q.query.center,Metric.mem_ball_self hr⟩
  have hx : e.map (q.query.branch.section x) ∈ Wtgt :=
    hW ⟨q.query.branch.section x,q.query.patch_subset ⟨x,rfl⟩,rfl⟩
  have hh := hbuffer _ hx
  simpa only [e.physical,q.query.branch.right_inverse] using hh

end SourceEmbedding

namespace HasAdmittedRecipeProvenance
variable (e : SourceEmbedding s t) (he : Continuous e.map)
variable {Usrc Utgt : Set E} {Rsrc Rtgt r : ℝ}
variable {Wsrc : Set P} {Wtgt : Set Q} {Γ : Set (Configuration E)}
variable (hW : e.map '' Wsrc ⊆ Wtgt) {C : Geometry.Circuit P}
include he hW

/-- It suffices to admit the actual recipe used for each gate, at the target
radius. Unused source recipes impose no condition in this form. -/
theorem image_of_gate_provenance
    (hp : ∀ L∈C, ∀ i : Fin L.count,
      ∃ q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ,
        q.query.branch.sourceGate q.configuration.toGate = L.gate i ∧
        Metric.ball q.query.center Rtgt ⊆ Utgt) :
    HasAdmittedRecipeProvenance t (U:=Utgt) (R:=Rtgt) Wtgt r Γ
      (C.image e.map e.injective) := by
  intro L hL i
  obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL
  obtain ⟨q,hq,hadmit⟩ := hp L₀ hL₀ i
  refine ⟨e.mapAdmittedRecipe he hW q hadmit,?_⟩
  rw [e.mapAdmittedRecipe_sourceGate,hq]
  rfl

/-- Actual geometric provenance transports while the domain and admission
radius change independently. All original gate configurations are retained. -/
theorem image
    (hp : HasAdmittedRecipeProvenance s (U:=Usrc) (R:=Rsrc) Wsrc r Γ C)
    (hadmit : ∀ q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ,
      Metric.ball q.query.center Rtgt ⊆ Utgt) :
    HasAdmittedRecipeProvenance t (U:=Utgt) (R:=Rtgt) Wtgt r Γ
      (C.image e.map e.injective) := by
  apply image_of_gate_provenance e he hW
  intro L hL i
  obtain ⟨q,hq⟩ := hp L hL i
  exact ⟨q,hq,hadmit q⟩

/-- A complete target buffer derives the target-radius admission; neither a
radius extension of ball data nor a quantum consistency premise is needed. -/
theorem image_of_host_buffer
    (hp : HasAdmittedRecipeProvenance s (U:=Usrc) (R:=Rsrc) Wsrc r Γ C)
    (hr : 0<r) (hbuffer : ∀ x∈Wtgt, Metric.ball (t.map x) Rtgt ⊆ Utgt) :
    HasAdmittedRecipeProvenance t (U:=Utgt) (R:=Rtgt) Wtgt r Γ
      (C.image e.map e.injective) :=
  image e he hW hp (e.recipe_admitted_of_host_buffer hW hr hbuffer)

/-- The placed chronological circuit has both the exact image transform and
actual admitted target provenance, ready for the ordinary geometric compiler. -/
theorem image_transforms {Y Z : Set P}
    (hC : C.Transforms Y Z)
    (hp : HasAdmittedRecipeProvenance s (U:=Usrc) (R:=Rsrc) Wsrc r Γ C)
    (hadmit : ∀ q : AdmittedRecipe s (U:=Usrc) (R:=Rsrc) Wsrc r Γ,
      Metric.ball q.query.center Rtgt ⊆ Utgt) :
    (C.image e.map e.injective).Transforms (e.map '' Y) (e.map '' Z) ∧
      HasAdmittedRecipeProvenance t (U:=Utgt) (R:=Rtgt) Wtgt r Γ
        (C.image e.map e.injective) :=
  ⟨hC.image e.map e.injective,image e he hW hp hadmit⟩

end HasAdmittedRecipeProvenance
end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapSection_patch_inter_preimage,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapSection_sourceGate,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapAdmittedRecipe,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.mapAdmittedRecipe_sourceGate,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.recipe_admitted_of_host_buffer,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image_of_gate_provenance,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image_of_host_buffer,
      ``ExtendibilityPaper.ImmersedConstraints.HasAdmittedRecipeProvenance.image_transforms] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
