import ExtendibilityPaper.Quantum.BallFiniteSource
import ExtendibilityPaper.Quantum.ImmersedLocalWitness
import ExtendibilityPaper.Quantum.RecoveryRelabel
import ExtendibilityPaper.Quantum.PatchReplacement

/-!
# Actual finite-state witnesses on an embedded source region

Only the selected witness region must embed into the finite physical domain.
The rest of the compact source can overlap itself or leave that domain, and
the selected region need not be compact or closed. Its occurrence coordinates
are identified with exactly its physical image; literal restriction supplies
an actual positive witness, with every spectator correlation retained.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Topology
namespace ExtendibilityPaper.FiniteEmbeddedWitness
open ImmersedConstraints FiniteSystem Matrix
universe u v w uA
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {W : Set P}
variable (hW : InjOn s.map W) (hb : Bornology.IsBounded (s.map '' W))

/-- One physical label corresponds to exactly one occurrence in the selected
region, irrespective of other sheets outside it. -/
def occurrenceEquiv : s.regionSites W ≃ H.regionSites (s.map '' W) hb where
  toFun i := ⟨i.val.val.1,(H.mem_regionSites _ _ _).mpr
    ⟨i.val.val.2,(s.mem_regionSites _ _).mp i.property,i.val.property⟩⟩
  invFun i :=
    let hi := (H.mem_regionSites _ _ _).mp i.property
    ⟨⟨(i.val,hi.choose),hi.choose_spec.2⟩,
      (s.mem_regionSites _ _).mpr hi.choose_spec.1⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hi : H.position i.val.val.1 ∈ s.map '' W :=
        ⟨i.val.val.2,(s.mem_regionSites _ _).mp i.property,i.val.property⟩
      exact hW hi.choose_spec.1 ((s.mem_regionSites _ _).mp i.property)
        (hi.choose_spec.2.trans i.val.property.symm)
  right_inv i := by apply Subtype.ext; rfl

@[simp] theorem occurrenceEquiv_label (i : s.regionSites W) :
    (occurrenceEquiv s hW hb i).val = i.val.val.1 := rfl

def basisEquiv : s.RegionBasis W ≃ H.RegionBasis (s.map '' W) hb :=
  Equiv.piCongrLeft' (fun i : s.regionSites W => s.localBasis i.val) (occurrenceEquiv s hW hb)

theorem basisEquiv_apply_occurrenceEquiv (ψ : s.RegionBasis W) (i : s.regionSites W) :
    basisEquiv s hW hb ψ (occurrenceEquiv s hW hb i) = ψ i := by
  change ψ ((occurrenceEquiv s hW hb).symm (occurrenceEquiv s hW hb i)) = ψ i
  exact eq_of_heq (congr_arg_heq ψ ((occurrenceEquiv s hW hb).symm_apply_apply i))

theorem basisEquiv_symm_apply (ψ : H.RegionBasis (s.map '' W) hb) (i : s.regionSites W) :
    (basisEquiv s hW hb).symm ψ i = ψ (occurrenceEquiv s hW hb i) := by
  have hh := congrFun ((basisEquiv s hW hb).apply_symm_apply ψ) (occurrenceEquiv s hW hb i)
  rw [basisEquiv_apply_occurrenceEquiv] at hh
  exact hh

def toPhysical : QChannel (s.RegionBasis W) (H.RegionBasis (s.map '' W) hb) :=
  QChannel.reindex (basisEquiv s hW hb)

def fromPhysical : QChannel (H.RegionBasis (s.map '' W) hb) (s.RegionBasis W) :=
  QChannel.reindex (basisEquiv s hW hb).symm

@[simp] theorem toPhysical_fromPhysical (ρ : H.RegionState (s.map '' W) hb) :
    (toPhysical s hW hb).mapState ((fromPhysical s hW hb).mapState ρ) = ρ := by
  apply QState.ext
  exact reindex_inverse_apply (basisEquiv s hW hb) ρ.val

private theorem relabelBasis_occurrenceEquiv :
    relabelBasis (occurrenceEquiv s hW hb) (fun i => Equiv.refl (s.localBasis i.val)) =
      basisEquiv s hW hb := by
  apply Equiv.ext
  intro ψ
  funext i
  rfl

variable {center : E} {r : ℝ}

omit [ProperSpace E] [CompactSpace P] in
theorem branch_ball_subset (b : BallSection s center r) (hbranch : b.patch⊆W) :
    ball center r ⊆ s.map '' W := by
  intro x hx
  exact ⟨b.section ⟨x,hx⟩,hbranch ⟨⟨x,hx⟩,rfl⟩,b.right_inverse ⟨x,hx⟩⟩

include hW in
omit [ProperSpace E] [CompactSpace P] in
theorem branch_patch_iff (b : BallSection s center r) (hbranch : b.patch⊆W)
    {x : P} (hx : x∈W) : x∈b.patch ↔ s.map x∈ball center r := by
  constructor
  · exact b.map_mem_ball
  · intro hxb
    refine ⟨⟨s.map x,hxb⟩,?_⟩
    exact hW (hbranch ⟨⟨s.map x,hxb⟩,rfl⟩) hx (b.right_inverse ⟨s.map x,hxb⟩)

private theorem branch_mem_iff (b : BallSection s center r) (hbranch : b.patch⊆W)
    (i : s.regionSites W) :
    i.val ∈ s.regionSites b.patch ↔
      (occurrenceEquiv s hW hb i).val ∈ H.regionSites (ball center r) isBounded_ball := by
  rw [s.mem_regionSites,branch_patch_iff s hW b hbranch ((s.mem_regionSites _ _).mp i.property),
    H.mem_regionSites]
  exact i.val.property ▸ Iff.rfl

private theorem branch_subsetBasisEquiv (b : BallSection s center r) (hbranch : b.patch⊆W) :
    subsetBasisEquiv (H:=s.localBasis) (H':=H.siteBasis) (occurrenceEquiv s hW hb)
      (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hbranch)
      (H.regionSites_mono isBounded_ball hb (branch_ball_subset s b hbranch))
      (branch_mem_iff s hW hb b hbranch) = b.basisEquiv := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  exact (b.basisEquiv_symm_apply ψ i).symm

/-- Source branch readout is the literal physical marginal of its ball. -/
theorem branch_readout (b : BallSection s center r) (hbranch : b.patch⊆W)
    (X : Operator (s.RegionBasis W)) :
    b.toPhysical.toLinearMap ((s.restriction hbranch).toLinearMap X) =
      (H.restriction isBounded_ball hb (branch_ball_subset s b hbranch)).toLinearMap
        ((toPhysical s hW hb).toLinearMap X) := by
  have h := restriction_relabel (H:=s.localBasis) (H':=H.siteBasis) (occurrenceEquiv s hW hb)
    (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hbranch)
    (H.regionSites_mono isBounded_ball hb (branch_ball_subset s b hbranch))
    (branch_mem_iff s hW hb b hbranch) X
  rw [relabelBasis_occurrenceEquiv,branch_subsetBasisEquiv s hW hb b hbranch] at h
  exact h.symm

variable {V : Set P}

private theorem nested_mem_iff (hVW : V⊆W)
    (hbV : Bornology.IsBounded (s.map '' V)) (i : s.regionSites W) :
    i.val ∈ s.regionSites V ↔
      (occurrenceEquiv s hW hb i).val ∈ H.regionSites (s.map '' V) hbV := by
  rw [s.mem_regionSites,H.mem_regionSites]
  constructor
  · intro hi
    exact ⟨i.val.val.2,hi,i.val.property⟩
  · rintro ⟨x,hx,hxe⟩
    have he : x=i.val.val.2 := hW (hVW hx) ((s.mem_regionSites _ _).mp i.property)
      (hxe.trans i.val.property.symm)
    exact he ▸ hx

private theorem nested_subsetBasisEquiv (hVW : V⊆W)
    (hbV : Bornology.IsBounded (s.map '' V)) :
    subsetBasisEquiv (H:=s.localBasis) (H':=H.siteBasis) (occurrenceEquiv s hW hb)
      (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hVW)
      (H.regionSites_mono hbV hb (image_mono hVW))
      (nested_mem_iff s hW hb hVW hbV) = basisEquiv s (hW.mono hVW) hbV := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  exact (basisEquiv_symm_apply s (hW.mono hVW) hbV ψ i).symm

/-- Nested source restrictions retain precisely the same physical factors,
on all operators. -/
theorem nested_readout (hVW : V⊆W) (hbV : Bornology.IsBounded (s.map '' V))
    (X : Operator (s.RegionBasis W)) :
    (toPhysical s (hW.mono hVW) hbV).toLinearMap ((s.restriction hVW).toLinearMap X) =
      (H.restriction hbV hb (image_mono hVW)).toLinearMap
        ((toPhysical s hW hb).toLinearMap X) := by
  have h := restriction_relabel (H:=s.localBasis) (H':=H.siteBasis) (occurrenceEquiv s hW hb)
    (fun i => Equiv.refl (s.localBasis i.val)) (s.regionSites_mono hVW)
    (H.regionSites_mono hbV hb (image_mono hVW)) (nested_mem_iff s hW hb hVW hbV) X
  rw [relabelBasis_occurrenceEquiv,nested_subsetBasisEquiv s hW hb hVW hbV] at h
  exact h.symm

variable {U : Set E} (hU : Bornology.IsBounded U) (hWU : s.map '' W ⊆ U)

/-- Literal restriction to the physical image followed by occurrence
coordinates. No state on the rest of the source is introduced. -/
def toSource : QChannel (H.RegionBasis U hU) (s.RegionBasis W) :=
  (fromPhysical s hW (hU.subset hWU)).comp (H.restriction (hU.subset hWU) hU hWU)

/-- In physical coordinates the channel is precisely ordinary partial trace,
on arbitrary operators. -/
theorem toPhysical_toSource_operator (X : Operator (H.RegionBasis U hU)) :
    (toPhysical s hW (hU.subset hWU)).toLinearMap ((toSource s hW hU hWU).toLinearMap X) =
      (H.restriction (hU.subset hWU) hU hWU).toLinearMap X := by
  exact reindex_inverse_apply (basisEquiv s hW (hU.subset hWU))
    ((H.restriction (hU.subset hWU) hU hWU).toLinearMap X)

/-- The source restriction and direct finite physical marginal agree on all
operators, before states or spectators are chosen. -/
theorem restriction_toSource_operator (hVW : V⊆W) (X : Operator (H.RegionBasis U hU)) :
    (s.restriction hVW).toLinearMap ((toSource s hW hU hWU).toLinearMap X) =
      (toSource s (hW.mono hVW) hU ((image_mono hVW).trans hWU)).toLinearMap X := by
  apply reindex_injective (basisEquiv s (hW.mono hVW)
    (hU.subset ((image_mono hVW).trans hWU)))
  change (toPhysical s (hW.mono hVW) _).toLinearMap
    ((s.restriction hVW).toLinearMap ((toSource s hW hU hWU).toLinearMap X)) =
      (toPhysical s (hW.mono hVW) _).toLinearMap
        ((toSource s (hW.mono hVW) hU ((image_mono hVW).trans hWU)).toLinearMap X)
  rw [nested_readout s hW (hU.subset hWU) hVW,
    toPhysical_toSource_operator,toPhysical_toSource_operator]
  exact restriction_comp (H:=H.siteBasis) (H.regionSites_mono _ _ hWU)
    (H.regionSites_mono _ _ (image_mono hVW)) X

/-- The constructed source state has exactly the supplied physical marginal. -/
theorem toPhysical_toSource (σ : H.RegionState U hU) :
    (toPhysical s hW (hU.subset hWU)).mapState ((toSource s hW hU hWU).mapState σ) =
      (H.restriction (hU.subset hWU) hU hWU).mapState σ := by
  rw [toSource,QChannel.mapState_comp,toPhysical_fromPhysical]

/-- Taking a subregion from the actual host witness equals its direct
physical finite-state restriction in the subregion's own coordinates. -/
theorem restriction_toSource (hVW : V⊆W) (σ : H.RegionState U hU) :
    (s.restriction hVW).mapState ((toSource s hW hU hWU).mapState σ) =
      (toSource s (hW.mono hVW) hU ((image_mono hVW).trans hWU)).mapState σ := by
  have he : (toPhysical s (hW.mono hVW)
        (hU.subset ((image_mono hVW).trans hWU))).mapState
      ((s.restriction hVW).mapState ((toSource s hW hU hWU).mapState σ)) =
      (H.restriction (hU.subset ((image_mono hVW).trans hWU)) (hU.subset hWU)
        (image_mono hVW)).mapState
          ((toPhysical s hW (hU.subset hWU)).mapState ((toSource s hW hU hWU).mapState σ)) := by
    apply QState.ext
    exact nested_readout s hW (hU.subset hWU) hVW _ _
  rw [toPhysical_toSource,H.restriction_trans,← toPhysical_toSource s (hW.mono hVW)] at he
  apply QState.ext
  exact reindex_injective (basisEquiv s (hW.mono hVW) _ ) (congrArg QState.val he)

/-- The nested restriction identity holds with all spectator correlations. -/
theorem restriction_toSource_ancilla (hVW : V⊆W)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU)) :
    ((s.restriction hVW).ancilla A).mapState (((toSource s hW hU hWU).ancilla A).mapState ρ) =
      ((toSource s (hW.mono hVW) hU ((image_mono hVW).trans hWU)).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (restriction_toSource_operator s hW hU hWU hVW
    (bipartiteBlock ρ.val a b)) x) y

variable {R : ℝ}

/-- The finite state satisfies every complete admitted branch in the selected
host, because the data are its own physical partial traces. -/
theorem toSource_isConsistent (σ : H.RegionState U hU) (hr : r≤R) :
    IsConsistentOn s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr
      ((toSource s hW hU hWU).mapState σ) := by
  apply (isConsistentOn_iff_reference_equations s _ W hr _).mpr
  intro q
  have he : q.branch.toPhysical.mapState
      ((s.restriction q.patch_subset).mapState ((toSource s hW hU hWU).mapState σ)) =
      (H.restriction isBounded_ball (hU.subset hWU)
        (branch_ball_subset s q.branch q.patch_subset)).mapState
          ((toPhysical s hW (hU.subset hWU)).mapState
            ((toSource s hW hU hWU).mapState σ)) := by
    apply QState.ext
    exact branch_readout s hW (hU.subset hWU) q.branch q.patch_subset _
  rw [he,toPhysical_toSource,H.restriction_trans]
  change _ = (H.restriction isBounded_ball isBounded_ball (ball_subset_ball hr)).mapState
    ((H.restriction isBounded_ball hU q.data_admitted).mapState σ)
  rw [H.restriction_trans]

/-- Any joint extension of the physical density supplies an actual positive
selected-host witness. In particular this applies to every purification. -/
theorem toSource_mem_witnessStatesWithAncilla (σ : H.RegionState U hU) (hr : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((toSource s hW hU hWU).ancilla A).mapState ρ ∈
      (constraints s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr).witnessStatesWithAncilla A := by
  change IsConsistentOn s _ W r hr _
  have ht : (QChannel.traceLeft A _).mapState (((toSource s hW hU hWU).ancilla A).mapState ρ) =
      (toSource s hW hU hWU).mapState ((QChannel.traceLeft A _).mapState ρ) := by
    apply QState.ext
    exact FiniteSystem.ancilla_traceLeft (toSource s hW hU hWU) ρ.val
  rw [ht,hρ]
  exact toSource_isConsistent s hW hU hWU σ hr

/-- The visible joint state is witnessed by the actual state on the whole
selected host, even when unused exterior points have no finite-domain state. -/
theorem toSource_mem_informationConvexWithAncilla (σ : H.RegionState U hU)
    (hVW : V⊆W) (hr : r≤R)
    (A : Type uA) [Fintype A] [DecidableEq A]
    (ρ : QState (A × H.RegionBasis U hU))
    (hρ : (QChannel.traceLeft A _).mapState ρ = σ) :
    ((toSource s (hW.mono hVW) hU ((image_mono hVW).trans hWU)).ancilla A).mapState ρ ∈
      (constraints s (BallDataOn.ofFiniteState (R:=R) hU σ) W r hr).informationConvexWithAncilla
        A (s.regionSites_mono hVW) := by
  exact ⟨((toSource s hW hU hWU).ancilla A).mapState ρ,
    toSource_mem_witnessStatesWithAncilla s hW hU hWU σ hr A ρ hρ,
    restriction_toSource_ancilla s hW hU hWU hVW A ρ⟩

/-- Ordinary visible membership uses the same supplied positive density. -/
theorem toSource_mem_informationConvexOn (σ : H.RegionState U hU)
    (hVW : V⊆W) (hr : r≤R) :
    (toSource s (hW.mono hVW) hU ((image_mono hVW).trans hWU)).mapState σ ∈
      informationConvexOn s (BallDataOn.ofFiniteState (R:=R) hU σ) V W hVW r hr := by
  exact ⟨(toSource s hW hU hWU).mapState σ,toSource_isConsistent s hW hU hWU σ hr,
    restriction_toSource s hW hU hWU hVW σ⟩

end ExtendibilityPaper.FiniteEmbeddedWitness

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteEmbeddedWitness.occurrenceEquiv,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toPhysical_fromPhysical,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.branch_readout,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.nested_readout,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toPhysical_toSource_operator,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.restriction_toSource_operator,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.restriction_toSource_ancilla,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_isConsistent,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_mem_witnessStatesWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_mem_informationConvexWithAncilla,
      ``ExtendibilityPaper.FiniteEmbeddedWitness.toSource_mem_informationConvexOn] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
