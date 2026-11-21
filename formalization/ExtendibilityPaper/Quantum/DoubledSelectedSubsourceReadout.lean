import ExtendibilityPaper.Quantum.DoubledSubsourceReadout
import ExtendibilityPaper.Quantum.SelectedSubsourceReadout
import ExtendibilityPaper.Quantum.FiniteSelectedReference

/-!
# From selected original-coordinate agreement to actual doubled-copy readouts

The original-coordinate reindexing is cancelled explicitly. The resulting
working-source density is the literal restriction of the same finite physical
reference, so geometric copy-map agreement supplies the required physical
marginals without any additional quantum equality assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Matrix Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.DoubledSelectedSubsourceReadout
open Geometry Geometry.TameParameterSpace WorkingCollar
open TameStateFamily ImmersedConstraints FiniteSystem

universe u v w z
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p : Point b R} {a : ℝ} {ha : 0≤a} {haR : a<R}

section ArbitraryHost
variable {P : Type z} [TopologicalSpace P] [CompactSpace P]
variable {t : Source H P}
variable (e : SourceEmbedding (workingSource H p a ha haR) t)

/-- Cancelling the original coordinates gives the actual source pullback on
all operators. -/
theorem fromOriginal_channel {V : Set P}
    (hV : e.map '' visibleRegion b a ⊆ V) (X : Operator (t.RegionBasis V)) :
    (fromOriginal a ha haR p).toLinearMap
      ((SelectedSubsourceReadout.channel e hV).toLinearMap X) =
      (e.pullback hV).toLinearMap X :=
  reindex_inverse_apply (originalBasisEquiv (H:=H) a ha haR p)
    ((e.pullback hV).toLinearMap X)

theorem fromOriginal_channel_ancilla {V : Set P}
    (hV : e.map '' visibleRegion b a ⊆ V)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × t.RegionBasis V)) :
    ((fromOriginal a ha haR p).ancilla A).toLinearMap
      (((SelectedSubsourceReadout.channel e hV).ancilla A).toLinearMap X) =
      ((e.pullback hV).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (fromOriginal_channel e hV (bipartiteBlock X i j)) x) y

variable (K : Set N) (r : ℝ) (hU : Bornology.IsBounded U)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r)))
variable (hWU : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r) ⊆ U)

/-- The finite reference in original coordinates becomes exactly the finite
physical density restricted to the visible source. -/
theorem fromOriginal_finiteChannel (X : Operator (H.RegionBasis U hU)) :
    (fromOriginal a ha haR p).toLinearMap
      ((FiniteSelectedReference.channel p a ha haR K r hU hW hWU).toLinearMap X) =
    (FiniteEmbeddedWitness.toSource (workingSource H p a ha haR)
      (hW.mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))) hU
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))).trans hWU)).toLinearMap X := by
  have hi := reindex_inverse_apply (originalBasisEquiv (H:=H) a ha haR p)
    ((TameSelectedStateFamily.visibleReadout a ha haR K r p).toLinearMap
      ((FiniteSelectedReference.witnessChannel p a ha haR K r hU hW hWU).toLinearMap X))
  exact hi.trans (FiniteEmbeddedWitness.restriction_toSource_operator
    (workingSource H p a ha haR) hW hU hWU
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r)) X)

theorem fromOriginal_finiteChannel_ancilla
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × H.RegionBasis U hU)) :
    ((fromOriginal a ha haR p).ancilla A).toLinearMap
      (((FiniteSelectedReference.channel p a ha haR K r hU hW hWU).ancilla A).toLinearMap X) =
    ((FiniteEmbeddedWitness.toSource (workingSource H p a ha haR)
      (hW.mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))) hU
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))).trans hWU)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (fromOriginal_finiteChannel K r hU hW hWU
    (bipartiteBlock X i j)) x) y

/-- Whole original-coordinate agreement implies the actual working-source
pullback equality, retaining all spectator correlations. -/
theorem pullback_eq_toSource_of_original_eq {V : Set P}
    (hV : e.map '' visibleRegion b a ⊆ V)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × t.RegionBasis V)) (σ : QState (A × H.RegionBasis U hU))
    (heq : ((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ =
      ((FiniteSelectedReference.channel p a ha haR K r hU hW hWU).ancilla A).mapState σ) :
    ((e.pullback hV).ancilla A).mapState ρ =
    ((FiniteEmbeddedWitness.toSource (workingSource H p a ha haR)
      (hW.mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))) hU
      ((image_mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))).trans hWU)).ancilla A).mapState σ := by
  have hc := congrArg ((fromOriginal a ha haR p).ancilla A).mapState heq
  apply QState.ext
  exact (fromOriginal_channel_ancilla e hV A ρ.val).symm.trans
    ((congrArg QState.val hc).trans
      (fromOriginal_finiteChannel_ancilla K r hU hW hWU A σ.val))

end ArbitraryHost

section ActualDouble
open DoubledOccurrenceReadout DoubledSubsourceReadout
variable {U₁ U₂ G : Set (Ambient d)} [CompactSpace U₁] [CompactSpace U₂]
variable (hG : IsClosed G) (hne : G.Nonempty) (hGU₁ : G⊆U₁) (hGU₂ : G⊆U₂)
variable (hrel : IsOpen ((Subtype.val : ↥(U₁ ∩ U₂) → Ambient d) ⁻¹' G))
local instance doubledCompact : CompactSpace (DoubledCompactSource.Source U₁ U₂ G) :=
  DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
local notation "doubleSource" => source H hG hne hGU₁ hGU₂ hrel
variable (e : SourceEmbedding (workingSource H p a ha haR) (source H hG hne hGU₁ hGU₂ hrel))
variable (K : Set N) (r : ℝ) (hU : Bornology.IsBounded U)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r)))
variable (hWU : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r) ⊆ U)
variable {T : Set (Ambient d)} (j : T → DoubledCompactSource.Source U₁ U₂ G)
variable (hj : ∀ x, DoubledCompactSource.physical U₁ U₂ G (j x) = x.val)
variable (L : Finset H.Site)
variable (hL : ∀ i ∈ L, H.position i ∈ (workingSource H p a ha haR).map '' visibleRegion b a)
variable (hT : ∀ i ∈ L, H.position i ∈ T)
variable (hmap : ∀ (i : L) (x : WorkingCollar.Completion b a), x ∈ visibleRegion b a →
  (workingSource H p a ha haR).map x = H.position i.val →
  e.map x = j ⟨H.position i.val,hT i.val i.property⟩)

include hL hWU in
/-- Every requested physical label belongs to the original finite host. -/
theorem labels_subset_finite : L ⊆ H.regionSites U hU := by
  intro i hi
  apply (H.mem_regionSites U hU i).mpr
  exact hWU ((image_mono (visibleRegion_subset_selectedWitnessRegion b a K (2*r))) (hL i hi))

include hmap in
/-- The selected-subsource equality delivered in original coordinates yields
the literal doubled-copy physical marginal of the same finite density. -/
theorem copyReadout_eq_of_original_eq
    {Z : Set (DoubledCompactSource.Source U₁ U₂ G)}
    (hV : e.map '' visibleRegion b a ⊆ Z)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (doubleSource).FullBasis)) (σ : QState (A × H.RegionBasis U hU))
    (heq : ((SelectedSubsourceReadout.channel e hV).ancilla A).mapState
        ((((doubleSource).readout Z).ancilla A).mapState ρ) =
      ((FiniteSelectedReference.channel p a ha haR K r hU hW hWU).ancilla A).mapState σ) :
    ((copyReadout H hG hne hGU₁ hGU₂ hrel j hj L hT).ancilla A).mapState ρ =
      ((restriction (H:=H.siteBasis) (labels_subset_finite K r hU hWU L hL)).ancilla A).mapState σ := by
  have hvisible := visibleRegion_subset_selectedWitnessRegion b a K (2*r)
  have himage := (image_mono hvisible).trans hWU
  have hb := hU.subset himage
  have hs := pullback_eq_toSource_of_original_eq e K r hU hW hWU hV A _ σ heq
  exact readout_eq_of_pullback_eq_fromFinite H hG hne hGU₁ hGU₂ hrel
    (workingSource H p a ha haR) e (hW.mono hvisible) hb j hj L hL hT hmap
    hV (H.regionSites U hU) (H.regionSites_mono hb hU himage) A ρ σ hs

end ActualDouble
end ExtendibilityPaper.DoubledSelectedSubsourceReadout

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_channel,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_channel_ancilla,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_finiteChannel,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.fromOriginal_finiteChannel_ancilla,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.pullback_eq_toSource_of_original_eq,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.labels_subset_finite,
      ``ExtendibilityPaper.DoubledSelectedSubsourceReadout.copyReadout_eq_of_original_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
