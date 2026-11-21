import ExtendibilityPaper.Quantum.ImmersedFullSourceEquivalence
import ExtendibilityPaper.Quantum.ImmersedSourceRoundTrip

/-!
# Composition of source inclusions and literal quantum readouts

Source composition preserves occurrence multiplicity. Pulling back through
two inclusions is exactly their composite partial trace. A bijective outer
reparametrization therefore leaves every subsource readout unchanged, on
all operators and with arbitrary correlated spectators.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding
open FiniteSystem Set Matrix
universe u v w z k
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type z} [TopologicalSpace Q] [CompactSpace Q]
variable {Z : Type k} [TopologicalSpace Z] [CompactSpace Z]
variable {s : Source H P} {t : Source H Q} {r : Source H Z}
variable (e : SourceEmbedding s t) (f : SourceEmbedding t r)

/-- First apply e, then f. The individual source occurrences stay distinct. -/
def comp : SourceEmbedding s r where
  map := f.map ∘ e.map
  injective := f.injective.comp e.injective
  physical x := (f.physical (e.map x)).trans (e.physical x)

omit [CompactSpace P] [CompactSpace Q] [CompactSpace Z] in
@[simp] theorem comp_map (x : P) : (e.comp f).map x = f.map (e.map x) := rfl

omit [CompactSpace P] [CompactSpace Q] [CompactSpace Z] in
@[simp] theorem comp_occurrenceMap (i : s.Occurrence) :
    (e.comp f).occurrenceMap i = f.occurrenceMap (e.occurrenceMap i) := rfl

omit [CompactSpace P] [CompactSpace Q] [CompactSpace Z] in
theorem image_comp (V : Set P) : (e.comp f).map '' V = f.map '' (e.map '' V) :=
  (image_image f.map e.map V).symm

omit [CompactSpace P] [CompactSpace Q] [CompactSpace Z] in
theorem image_comp_subset {V : Set P} {W : Set Q} {D : Set Z}
    (hVW : e.map '' V ⊆ W) (hWD : f.map '' W ⊆ D) :
    (e.comp f).map '' V ⊆ D := by
  rw [image_comp]
  exact (image_mono hVW).trans hWD

/-- The literal pullbacks compose, including genuine partial trace at the
intermediate source; no quantum commutation equation is assumed. -/
theorem pullback_comp {V : Set P} {W : Set Q} {D : Set Z}
    (hVW : e.map '' V ⊆ W) (hWD : f.map '' W ⊆ D)
    (X : Operator (r.RegionBasis D)) :
    (e.pullback hVW).toLinearMap ((f.pullback hWD).toLinearMap X) =
      ((e.comp f).pullback (image_comp_subset e f hVW hWD)).toLinearMap X :=
  restriction_fromTarget_compOn e f (e.comp f) V W D
    (fun _ _ => rfl) hVW hWD (image_comp_subset e f hVW hWD) X

theorem pullback_comp_ancilla {V : Set P} {W : Set Q} {D : Set Z}
    (hVW : e.map '' V ⊆ W) (hWD : f.map '' W ⊆ D)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × r.RegionBasis D)) :
    ((e.pullback hVW).ancilla A).toLinearMap (((f.pullback hWD).ancilla A).toLinearMap X) =
      (((e.comp f).pullback (image_comp_subset e f hVW hWD)).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (pullback_comp e f hVW hWD (bipartiteBlock X a b)) x) y

theorem pullback_comp_ancilla_state {V : Set P} {W : Set Q} {D : Set Z}
    (hVW : e.map '' V ⊆ W) (hWD : f.map '' W ⊆ D)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × r.RegionBasis D)) :
    ((e.pullback hVW).ancilla A).mapState (((f.pullback hWD).ancilla A).mapState ρ) =
      (((e.comp f).pullback (image_comp_subset e f hVW hWD)).ancilla A).mapState ρ :=
  QState.ext (pullback_comp_ancilla e f hVW hWD A ρ.val)

/-- Actual full-host restriction followed by subsource occurrence coordinates. -/
def fullReadout (V : Set P) : QChannel t.FullBasis (s.RegionBasis V) :=
  (e.fromTarget V).comp (t.readout (e.map '' V))

/-- Any containing intermediate host gives the same actual subsource readout. -/
theorem pullback_readout {V : Set P} {W : Set Q} (hVW : e.map '' V ⊆ W)
    (X : Operator t.FullBasis) :
    (e.pullback hVW).toLinearMap ((t.readout W).toLinearMap X) =
      (e.fullReadout V).toLinearMap X := by
  exact congrArg (e.fromTarget V).toLinearMap
    (restriction_comp (H:=t.localBasis) (t.regionSites_subset_all W)
      (t.regionSites_mono hVW) X)

theorem pullback_readout_ancilla {V : Set P} {W : Set Q} (hVW : e.map '' V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × t.FullBasis)) :
    ((e.pullback hVW).ancilla A).toLinearMap (((t.readout W).ancilla A).toLinearMap X) =
      ((e.fullReadout V).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (pullback_readout e hVW (bipartiteBlock X a b)) x) y

/-- A bijective reparametrization of the outer source leaves every literal
subsource readout unchanged after composing the actual point maps. -/
theorem fullReadout_comp_fullToTarget (hf : Function.Surjective f.map)
    (V : Set P) (X : Operator t.FullBasis) :
    ((e.comp f).fullReadout V).toLinearMap ((f.fullToTarget hf).toLinearMap X) =
      (e.fullReadout V).toLinearMap X := by
  have h₁ : e.map '' V ⊆ e.map '' V := Subset.rfl
  have h₂ : f.map '' (e.map '' V) ⊆ f.map '' (e.map '' V) := Subset.rfl
  calc
    _ = ((e.comp f).pullback (image_comp_subset e f h₁ h₂)).toLinearMap
        ((r.readout (f.map '' (e.map '' V))).toLinearMap
          ((f.fullToTarget hf).toLinearMap X)) :=
      (pullback_readout (e.comp f) (image_comp_subset e f h₁ h₂) _).symm
    _ = (e.pullback h₁).toLinearMap ((f.pullback h₂).toLinearMap
        ((r.readout (f.map '' (e.map '' V))).toLinearMap
          ((f.fullToTarget hf).toLinearMap X))) := (pullback_comp e f h₁ h₂ _).symm
    _ = (e.pullback h₁).toLinearMap ((t.readout (e.map '' V)).toLinearMap X) :=
      congrArg (e.pullback h₁).toLinearMap (f.pullback_readout_fullToTarget hf h₂ X)
    _ = _ := pullback_readout e h₁ X

/-- The covariance law acts on all spectator blocks using the same physical
source maps and the same physical reparametrization channel. -/
theorem fullReadout_comp_fullToTarget_ancilla (hf : Function.Surjective f.map)
    (V : Set P) (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × t.FullBasis)) :
    (((e.comp f).fullReadout V).ancilla A).toLinearMap
      (((f.fullToTarget hf).ancilla A).toLinearMap X) =
      ((e.fullReadout V).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (fullReadout_comp_fullToTarget e f hf V (bipartiteBlock X a b)) x) y

theorem fullReadout_comp_fullToTarget_ancilla_state (hf : Function.Surjective f.map)
    (V : Set P) (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.FullBasis)) :
    (((e.comp f).fullReadout V).ancilla A).mapState
      (((f.fullToTarget hf).ancilla A).mapState ρ) =
      ((e.fullReadout V).ancilla A).mapState ρ :=
  QState.ext (fullReadout_comp_fullToTarget_ancilla e f hf V A ρ.val)

/-- The same conclusion can be used through any target host containing the
composite subsource image. -/
theorem pullback_comp_readout_fullToTarget (hf : Function.Surjective f.map)
    {V : Set P} {D : Set Z} (hVD : (e.comp f).map '' V ⊆ D)
    (X : Operator t.FullBasis) :
    ((e.comp f).pullback hVD).toLinearMap
      ((r.readout D).toLinearMap ((f.fullToTarget hf).toLinearMap X)) =
      (e.fullReadout V).toLinearMap X :=
  (pullback_readout (e.comp f) hVD _).trans (fullReadout_comp_fullToTarget e f hf V X)

theorem pullback_comp_readout_fullToTarget_ancilla_state (hf : Function.Surjective f.map)
    {V : Set P} {D : Set Z} (hVD : (e.comp f).map '' V ⊆ D)
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × t.FullBasis)) :
    (((e.comp f).pullback hVD).ancilla A).mapState
      (((r.readout D).ancilla A).mapState (((f.fullToTarget hf).ancilla A).mapState ρ)) =
      ((e.fullReadout V).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (pullback_comp_readout_fullToTarget e f hf hVD
    (bipartiteBlock ρ.val a b)) x) y

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.comp,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.comp_occurrenceMap,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_ancilla_state,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_readout_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout_comp_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout_comp_fullToTarget_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fullReadout_comp_fullToTarget_ancilla_state,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_readout_fullToTarget,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.pullback_comp_readout_fullToTarget_ancilla_state] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
