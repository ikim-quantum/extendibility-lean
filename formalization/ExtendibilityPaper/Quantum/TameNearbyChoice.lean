import ExtendibilityPaper.Quantum.TameNearbyInverse

/-! Macro choices agree after the same actual source-sheet embedding.
Equality of physical images alone is insufficient: the source embedding is
retained so distinct immersed occurrences are never identified. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyChoice
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe WorkingCollar TameStateFamily
open TameMacroRecovery TameNearbyBidirectional TameCoreReadout TameNearbyCoreReadout
open ImmersedConstraints TameNearbyWitnessRestriction

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p q : Point b R} {hr : 0 < r} {hw : 8*r < R}


variable {c : ℝ} {hc : 0≤c} {hcR : c<R}
variable (e : SourceEmbedding (workingSource H q c hc hcR)
  (workingSource H p (8*r) (by linarith) hw))
variable (hW : e.map '' witnessRegion b c (2*r) ⊆ cut p (8*r) (3*r))

/-- Concrete source readout after a retained macro witness channel. -/
def comparison (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p hr hw)) :
    QChannel (OriginalBasis (H:=H) p) (OriginalBasis (H:=H) q) :=
  (channel e (visible_subset_host e hr hW)).comp Ψ

/-- Pointwise equality of source-sheet maps gives equality of the actual
physical channel, including all occurrence-coordinate changes. -/
theorem comparison_congr
    (e' : SourceEmbedding (workingSource H q c hc hcR)
      (workingSource H p (8*r) (by linarith) hw))
    (hW' : e'.map '' witnessRegion b c (2*r) ⊆ cut p (8*r) (3*r))
    (he : ∀ x, e.map x = e'.map x)
    (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p hr hw)) :
    comparison e hW Ψ = comparison e' hW' Ψ := by
  have heq : e = e' := by
    cases e with
    | mk f hi hf =>
      cases e' with
      | mk g hj hg =>
        have hfg : f = g := funext he
        cases hfg
        rfl
  cases heq
  rfl

/-- The protected target core is independent of the macro choice on every
joint input, because it lies in the source's genuinely protected region. -/
theorem coreReadout_comparison_eq
    (hcore : e.map '' (original b c '' deepOriginal q.collar (5*r)) ⊆ cut p (8*r) (-3*r))
    (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p hr hw))
    (h₁ : MacroCore.{u,v,w,uA} p Ψ₁) (h₂ : MacroCore.{u,v,w,uA} p Ψ₂)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    ((TameCoreReadout.coreReadout q (5*r)).ancilla A).mapState
      (((comparison e hW Ψ₁).ancilla A).mapState ρ) =
    ((TameCoreReadout.coreReadout q (5*r)).ancilla A).mapState
      (((comparison e hW Ψ₂).ancilla A).mapState ρ) := by
  let K := deepOriginal q.collar (5*r)
  let hV := visible_subset_host e hr hW
  change ((originalSubsetReadout q K).ancilla A).mapState
      (((channel e hV).comp Ψ₁).ancilla A |>.mapState ρ) =
    ((originalSubsetReadout q K).ancilla A).mapState
      (((channel e hV).comp Ψ₂).ancilla A |>.mapState ρ)
  rw [QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp,
    originalSubsetReadout_channel_ancilla_state,originalSubsetReadout_channel_ancilla_state]
  simp only [subsetReadout,QChannel.mapState_ancilla_comp]
  rw [TameNearbyInverse.macroCore_restrict Ψ₁ h₁ hcore A ρ,
    TameNearbyInverse.macroCore_restrict Ψ₂ h₂ hcore A ρ]

/-- Positivity and membership in the actual target IC are stated separately
from protected-core geometry. Together they force equality of comparisons. -/
theorem comparison_eqOn (data : BallDataOn H U R) (hrR : r≤R)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hqbuffer : q.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (hcore : e.map '' (original b c '' deepOriginal q.collar (5*r)) ⊆ cut p (8*r) (-3*r))
    (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p hr hw))
    (h₁ : MacroCore.{u,v,w,uA} p Ψ₁) (h₂ : MacroCore.{u,v,w,uA} p Ψ₂)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (hpres₁ : MapsTo ((comparison e hW Ψ₁).ancilla A).mapState
      (statesA data hr hw hrR p A) (statesA data hr hw hrR q A))
    (hpres₂ : MapsTo ((comparison e hW Ψ₂).ancilla A).mapState
      (statesA data hr hw hrR p A) (statesA data hr hw hrR q A)) :
    EqOn ((comparison e hW Ψ₁).ancilla A).mapState ((comparison e hW Ψ₂).ancilla A).mapState
      (statesA data hr hw hrR p A) := by
  intro ρ hρ
  apply coreReadout_injOn_stateSetWithAncilla q data hr hscale hmicro hsmall hqbuffer hdata A
    (hpres₁ hρ) (hpres₂ hρ)
  exact coreReadout_comparison_eq e hW hcore Ψ₁ Ψ₂ h₁ h₂ A ρ

/-- Actual positive macro witnesses supply both membership premises;
no equality of quantum marginals is assumed. -/
theorem comparison_eqOn_of_macroPreserves (data : BallDataOn H U R) (hrR : r≤R)
    {micro : ℝ} (hscale : 512*r≤R) (hmicro : 0<micro)
    (hsmall : micro≤r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hqbuffer : q.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (he : IsEmbedding e.map) (hcw : 2*r<c)
    (hcore : e.map '' (original b c '' deepOriginal q.collar (5*r)) ⊆ cut p (8*r) (-3*r))
    (Ψ₁ Ψ₂ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p hr hw))
    (h₁ : MacroCore.{u,v,w,uA} p Ψ₁) (h₂ : MacroCore.{u,v,w,uA} p Ψ₂)
    (hw₁ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ₁)
    (hw₂ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ₂)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    EqOn ((comparison e hW Ψ₁).ancilla A).mapState ((comparison e hW Ψ₂).ancilla A).mapState
      (statesA data hr hw hrR p A) := by
  have hpres (Ψ : QChannel (OriginalBasis (H:=H) p) (Host (H:=H) p hr hw))
      (hΨ : MacroPreservesA.{u,v,w,uA} data hrR p Ψ) :
      MapsTo ((comparison e hW Ψ).ancilla A).mapState
        (statesA data hr hw hrR p A) (statesA data hr hw hrR q A) := by
    intro ρ hρ
    change (((channel e (visible_subset_host e hr hW)).comp Ψ).ancilla A).mapState ρ ∈ _
    rw [QChannel.mapState_ancilla_comp]
    have h := channel_mem_stateSetWithAncilla e he data hr hrR hcw hW A
      ((Ψ.ancilla A).mapState ρ) (hΨ A ρ hρ)
    rw [stateSetWithAncilla_width_eq hc hcR (by linarith) hw data A hr hrR hcw (by linarith) q] at h
    exact h
  exact comparison_eqOn e hW data hrR hscale hmicro hsmall hqbuffer hdata hcore Ψ₁ Ψ₂ h₁ h₂
    A (hpres Ψ₁ hw₁) (hpres Ψ₂ hw₂)

end ExtendibilityPaper.TameNearbyChoice

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameNearbyChoice.comparison_congr,
      ``ExtendibilityPaper.TameNearbyChoice.coreReadout_comparison_eq,
      ``ExtendibilityPaper.TameNearbyChoice.comparison_eqOn,
      ``ExtendibilityPaper.TameNearbyChoice.comparison_eqOn_of_macroPreserves] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
