import ExtendibilityPaper.Quantum.BoundaryGluing

/-!
# Attaching a bridge: the merging theorem from boundary gluing

Manuscript references (labels in `main.tex`): the bridge
`W = A₁A₂T` and the sets `Σ_{1,1}(W,g)`, `Σ_{11}(W,g)` (`eq:bridge_ic_vacuum_joint`),
and `thm:merging_thm`, whose proof reduces to `thm:boundary_gluing`
(`BoundaryGluing.boundary_gluing_recovery`) by gluing both components of
`N = N₁ ⊔ N₂` at once and matching the collars with `prop:collar-recovery`.

Encoding, in one ambient source `s : Source H P`:

* `Mx` is the extended region `M^{+2r₁}` carrying the consistent extension `ρ̂` of `ρ`, and
  `Wx` the extended bridge region carrying `ω̂`.  Their intersection `Mx ∩ Wx` is the seam
  collar `N^{(-r₁,r₁]}` of *both* components of `N`; `SeamSplit Mx Wx Bs Cs` splits it into
  the halves `B = N^{(-r₁,0]}` (`Bs`) and `C = N^{(0,r₁]}` (`Cs`).  Treating the two
  components as a single seam is exactly the manuscript's "nothing requires the glued
  boundary to be connected": one application of boundary gluing glues both.
* `Sigma11` is `Σ₁₁(W,g)`: visible states on `W` with an outer consistent witness on `Wx`
  whose restriction to `A₁ ∪ A₂ = A12` is the restriction of a fixed global state `σg`
  (the `σ` of `prop:global-state`), `σ|_Y = s.readout Y σg`.
* `merging_thm`: given `ω ∈ Sigma11` (non-emptiness, `thm:bridge_nonempty`, is *not* used) and a
  consistent `ρ̂` with the vacuum seam `ρ̂|_C = σ|_C` (`eq:vacuum_seam`), there is a channel
  `Φ : C → C D` (`D = Wx \ Mx`) such that `τ = (id ⊗ Φ)ρ̂` is consistent on `Mx ∪ Wx`,
  restricts to `ρ̂` and an extension `ω̂` of `ω`, and `ρ' = τ|_{M ∪ W}` lies in the
  information convex set of `M ∪ W` with `ρ'|_M = ρ̂|_M`, `ρ'|_W = ω`.
  `merging_thm_rel` is the relative version (abstract system `Q` attached to `Mx`).

The collar match is the proof's content: `ρ̂|_C = σ|_C = ω̂|_C` (vacuum seam and `Σ₁₁`, via
`C ⊆ A₁ ∪ A₂`), and one and the same collar-recovery channel `C → C B` (`prop:collar-recovery`,
hypotheses `hcolL`, `hcolR`) then gives equal restrictions to `B ∪ C`, i.e. `SeamAgree`.

Remaining geometric hypotheses (not derived here): `SeamSplit`, `AdmittedBallsInOnePart`,
the set inclusions (`Cs ⊆ A12 ⊆ W ⊆ Wx`, `M ⊆ Mx`, `Cs ⊆ Mx`), that `ρ̂`, `ω̂`-class states
are recovered across the seam (`hRL`, `hRR`, Markov hypotheses of boundary gluing) and
across the collar (`hcolL`, `hcolR`), and that the bridge is standard/tame
(this is what makes `A12` embedded, i.e. why `σ|_{A12}` makes sense).
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

open ExtendibilityPaper ExtendibilityPaper.FiniteSystem ExtendibilityPaper.MarkovGluing
  ExtendibilityPaper.MarkovTensor Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000

universe u v w q

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {U : Set E} {R r : ℝ}

/-- `Σ₁₁(W,g)` (`eq:bridge_ic_vacuum_joint`): states of the information convex set of the
bridge `W` (visible in the extended region `Wx`) whose restriction to `A₁ ∪ A₂ = A12`
is that of the global state `σg`. -/
def Sigma11 (data : BallDataOn H U R) (W Wx A12 : Set P) (hA : A12 ⊆ W) (hW : W ⊆ Wx)
    (σg : s.State) (r : ℝ) (hr : r ≤ R) : Set (s.RegionState W) :=
  {ω | ω ∈ informationConvexOn s data W Wx hW r hr ∧
    (s.restriction hA).mapState ω = (s.readout A12).mapState σg}

section Merging

variable {s} {M W Mx Wx Bs Cs A12 : Set P}

/-- Seam agreement from the vacuum seam and collar recovery. -/
theorem seamAgree_of_vacuum_collar (hCMx : Cs ⊆ Mx) (hCWx : Cs ⊆ Wx)
    (Rc : QChannel (s.RegionBasis Cs) (s.RegionBasis (Mx ∩ Wx)))
    (ρ : s.RegionState Mx) (ω : s.RegionState Wx)
    (hL : (s.restriction (Set.inter_subset_left : Mx ∩ Wx ⊆ Mx)).mapState ρ =
      Rc.mapState ((s.restriction hCMx).mapState ρ))
    (hR : (s.restriction (Set.inter_subset_right : Mx ∩ Wx ⊆ Wx)).mapState ω =
      Rc.mapState ((s.restriction hCWx).mapState ω))
    (hC : (s.restriction hCMx).mapState ρ = (s.restriction hCWx).mapState ω) :
    s.SeamAgree Mx Wx ρ ω := by
  unfold Source.SeamAgree
  rw [hL, hR, hC]

/-- **Attaching a bridge** (`thm:merging_thm`), ambient-source form. -/
theorem merging_thm (h : s.SeamSplit Mx Wx Bs Cs) (data : BallDataOn H U R) (hr : r ≤ R)
    (hball : AdmittedBallsInOnePart s U R r Mx Wx)
    (hM : M ⊆ Mx) (hW : W ⊆ Wx) (hA : A12 ⊆ W) (hCA : Cs ⊆ A12) (hCMx : Cs ⊆ Mx)
    (σg : s.State)
    -- collar recovery `C → C B` (`prop:collar-recovery`), one channel for both states
    (Rc : QChannel (s.RegionBasis Cs) (s.RegionBasis (Mx ∩ Wx)))
    (hcolL : ∀ ρ : s.RegionState Mx, IsConsistentOn s data Mx r hr ρ →
      (s.restriction (Set.inter_subset_left : Mx ∩ Wx ⊆ Mx)).mapState ρ =
        Rc.mapState ((s.restriction hCMx).mapState ρ))
    (hcolR : ∀ ω : s.RegionState Wx, IsConsistentOn s data Wx r hr ω →
      (s.restriction (Set.inter_subset_right : Mx ∩ Wx ⊆ Wx)).mapState ω =
        Rc.mapState ((s.restriction (hCA.trans (hA.trans hW))).mapState ω))
    -- Markov hypotheses of boundary gluing, as recovery channels
    (hRL : ∀ ρ : s.RegionState Mx, IsConsistentOn s data Mx r hr ρ →
      ∃ RL : QChannel (s.RegionBasis Bs) (s.RegionBasis Bs × s.RegionBasis Cs),
        idTensorMapLM RL.toLinearMap
          (partialTraceRight (groupLeft (relabel (Source.leftEquiv h) ρ)).val) =
          (relabel (Source.leftEquiv h) ρ).val)
    (hRR : ∀ ω : s.RegionState Wx, IsConsistentOn s data Wx r hr ω →
      ∃ RR : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (Wx \ Mx)),
        idTensorMapLM RR.toLinearMap
          (partialTraceRight (groupLeft (relabel (Source.rightEquiv h) ω)).val) =
          (relabel (Source.rightEquiv h) ω).val)
    (ω : s.RegionState W) (hω : ω ∈ Sigma11 s data W Wx A12 hA hW σg r hr) :
    ∃ ω' : s.RegionState Wx, IsConsistentOn s data Wx r hr ω' ∧
      (s.restriction hW).mapState ω' = ω ∧
      ∃ Φ : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (Wx \ Mx)),
        ∀ ρ' : s.RegionState Mx, IsConsistentOn s data Mx r hr ρ' →
          (s.restriction hCMx).mapState ρ' = (s.readout Cs).mapState σg →
          ∃ τ : s.RegionState (Mx ∪ Wx),
            IsConsistentOn s data (Mx ∪ Wx) r hr τ ∧
            relabel (Source.glueEquiv h) τ =
              gluedStateTypes Φ (relabel (Source.leftEquiv h) ρ') ∧
            (s.restriction (Set.subset_union_left : Mx ⊆ Mx ∪ Wx)).mapState τ = ρ' ∧
            (s.restriction (Set.subset_union_right : Wx ⊆ Mx ∪ Wx)).mapState τ = ω' ∧
            (s.restriction (Set.union_subset_union hM hW)).mapState τ ∈
              informationConvexOn s data (M ∪ W) (Mx ∪ Wx) (Set.union_subset_union hM hW) r hr ∧
            (s.restriction (Set.subset_union_left : M ⊆ M ∪ W)).mapState
                ((s.restriction (Set.union_subset_union hM hW)).mapState τ) =
              (s.restriction hM).mapState ρ' ∧
            (s.restriction (Set.subset_union_right : W ⊆ M ∪ W)).mapState
                ((s.restriction (Set.union_subset_union hM hW)).mapState τ) = ω := by
  obtain ⟨⟨ω', hω'c, hω'⟩, hωA⟩ := hω
  obtain ⟨RR, hRR'⟩ := hRR ω' hω'c
  obtain ⟨Φ, hΦ⟩ := boundary_gluing_recovery h data hr hball ω' hω'c
    (cmi_eq_zero_of_recovery _ RR hRR')
  have hCW : Cs ⊆ Wx := hCA.trans (hA.trans hW)
  have hωC : (s.restriction hCW).mapState ω' = (s.readout Cs).mapState σg := by
    have e1 : (s.restriction hCW).mapState ω' =
        (s.restriction hCA).mapState ((s.restriction hA).mapState ω) := by
      rw [← hω']
      change _ = (s.restriction hCA).mapState ((s.restriction hA).mapState
        ((s.restriction hW).mapState ω'))
      rw [s.restriction_trans, s.restriction_trans]
    rw [e1, hωA, s.restriction_readout]
  refine ⟨ω', hω'c, hω', Φ, fun ρ' hρc hvac => ?_⟩
  have hag : s.SeamAgree Mx Wx ρ' ω' :=
    seamAgree_of_vacuum_collar hCMx hCW Rc ρ' ω' (hcolL ρ' hρc) (hcolR ω' hω'c)
      (by rw [hvac, hωC])
  obtain ⟨RL, hRL'⟩ := hRL ρ' hρc
  obtain ⟨τ, hτc, hτe, hτ1, hτ2, -⟩ := hΦ ρ' hρc hag (cmi_eq_zero_of_recovery _ RL hRL')
  refine ⟨τ, hτc, hτe, hτ1, hτ2, ⟨τ, hτc, rfl⟩, ?_, ?_⟩
  · rw [s.restriction_trans]
    have := s.restriction_trans hM (Set.subset_union_left : Mx ⊆ Mx ∪ Wx) τ
    rw [hτ1] at this
    exact this.symm
  · rw [s.restriction_trans]
    have := s.restriction_trans hW (Set.subset_union_right : Wx ⊆ Mx ∪ Wx) τ
    rw [hτ2] at this
    exact this.symm.trans hω'

/-- **Attaching a bridge, relative version** (`thm:merging_thm`, last sentence): an abstract
system `Q` is kept alongside `Mx`.  The left Markov hypothesis is taken directly as
`I(QA:C|B) = 0`. -/
theorem merging_thm_rel (h : s.SeamSplit Mx Wx Bs Cs) (data : BallDataOn H U R) (hr : r ≤ R)
    (hball : AdmittedBallsInOnePart s U R r Mx Wx)
    (hW : W ⊆ Wx) (hA : A12 ⊆ W) (hCA : Cs ⊆ A12) (hCMx : Cs ⊆ Mx)
    (σg : s.State)
    (Rc : QChannel (s.RegionBasis Cs) (s.RegionBasis (Mx ∩ Wx)))
    (hcolL : ∀ ρ : s.RegionState Mx, IsConsistentOn s data Mx r hr ρ →
      (s.restriction (Set.inter_subset_left : Mx ∩ Wx ⊆ Mx)).mapState ρ =
        Rc.mapState ((s.restriction hCMx).mapState ρ))
    (hcolR : ∀ ω : s.RegionState Wx, IsConsistentOn s data Wx r hr ω →
      (s.restriction (Set.inter_subset_right : Mx ∩ Wx ⊆ Wx)).mapState ω =
        Rc.mapState ((s.restriction (hCA.trans (hA.trans hW))).mapState ω))
    (hRR : ∀ ω : s.RegionState Wx, IsConsistentOn s data Wx r hr ω →
      ∃ RR : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (Wx \ Mx)),
        idTensorMapLM RR.toLinearMap
          (partialTraceRight (groupLeft (relabel (Source.rightEquiv h) ω)).val) =
          (relabel (Source.rightEquiv h) ω).val)
    (ω : s.RegionState W) (hω : ω ∈ Sigma11 s data W Wx A12 hA hW σg r hr) :
    ∃ ω' : s.RegionState Wx, IsConsistentOn s data Wx r hr ω' ∧
      (s.restriction hW).mapState ω' = ω ∧
      ∃ Φ : QChannel (s.RegionBasis Cs) (s.RegionBasis Cs × s.RegionBasis (Wx \ Mx)),
        ∀ (Q : Type q) [Fintype Q] [DecidableEq Q] (ρ' : QState (Q × s.RegionBasis Mx)),
          IsConsistentOn s data Mx r hr (Source.ptQ Q ρ') →
          (s.restriction hCMx).mapState (Source.ptQ Q ρ') = (s.readout Cs).mapState σg →
          conditionalMutualInfo (relabel (Source.leftEquivAnc h Q) ρ') = 0 →
          ∃ τ : QState (Q × s.RegionBasis (Mx ∪ Wx)),
            IsConsistentOn s data (Mx ∪ Wx) r hr (Source.ptQ Q τ) ∧
            relabel (Source.glueEquivAnc h Q) τ =
              gluedStateTypes Φ (relabel (Source.leftEquivAnc h Q) ρ') ∧
            (QChannel.ancilla Q
              (s.restriction (Set.subset_union_left : Mx ⊆ Mx ∪ Wx))).mapState τ = ρ' ∧
            (s.restriction (Set.subset_union_right : Wx ⊆ Mx ∪ Wx)).mapState
              (Source.ptQ Q τ) = ω' := by
  obtain ⟨⟨ω', hω'c, hω'⟩, hωA⟩ := hω
  obtain ⟨RR, hRR'⟩ := hRR ω' hω'c
  obtain ⟨Φ, hΦ⟩ := boundary_gluing_rel h data hr hball ω' hω'c
    (cmi_eq_zero_of_recovery _ RR hRR')
  have hCW : Cs ⊆ Wx := hCA.trans (hA.trans hW)
  have hωC : (s.restriction hCW).mapState ω' = (s.readout Cs).mapState σg := by
    have e1 : (s.restriction hCW).mapState ω' =
        (s.restriction hCA).mapState ((s.restriction hA).mapState ω) := by
      rw [← hω']
      change _ = (s.restriction hCA).mapState ((s.restriction hA).mapState
        ((s.restriction hW).mapState ω'))
      rw [s.restriction_trans, s.restriction_trans]
    rw [e1, hωA, s.restriction_readout]
  refine ⟨ω', hω'c, hω', Φ, fun Q _ _ ρ' hρc hvac hcmi => ?_⟩
  have hag : s.SeamAgree Mx Wx (Source.ptQ Q ρ') ω' :=
    seamAgree_of_vacuum_collar hCMx hCW Rc _ ω' (hcolL _ hρc) (hcolR ω' hω'c)
      (by rw [hvac, hωC])
  obtain ⟨τ, hτc, hτe, hτ1, hτ2, -⟩ := hΦ Q ρ' hρc hag hcmi
  exact ⟨τ, hτc, hτe, hτ1, hτ2⟩

end Merging

end ExtendibilityPaper.ImmersedConstraints

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ImmersedConstraints.seamAgree_of_vacuum_collar,
      ``ExtendibilityPaper.ImmersedConstraints.merging_thm,
      ``ExtendibilityPaper.ImmersedConstraints.merging_thm_rel] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
