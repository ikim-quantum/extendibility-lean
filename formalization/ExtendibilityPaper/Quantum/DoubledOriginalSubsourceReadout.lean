import ExtendibilityPaper.Quantum.SelectedOriginalSubsource
import ExtendibilityPaper.Quantum.ImmersedSourceComposition
import ExtendibilityPaper.Quantum.DoubledSubsourceReadout
import ExtendibilityPaper.Quantum.FiniteSelectedReference
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality

/-!
# Actual doubled-copy readouts from original subsource agreement

Only the original host is reparametrized as the doubled source. The unused
working collar is never embedded into that source. Full joint original
subsource agreement yields the literal copied physical marginal of the
same finite-window reference.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Matrix Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.DoubledOriginalSubsourceReadout
open Geometry Geometry.TameParameterSpace WorkingCollar
open TameStateFamily TameCoreReadout ImmersedConstraints FiniteSystem

private theorem restriction_reindex_cast
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : α → Type*) (L : β → Type*) [∀i,Fintype (K i)] [∀i,DecidableEq (K i)]
    [∀i,Fintype (L i)] [∀i,DecidableEq (L i)]
    {a a' v : Finset α} {b b' w : Finset β}
    (ha : a = a') (hb : b = b') (hv : v ⊆ a) (hw : w ⊆ b)
    (f : Basis K a ≃ Basis L b) (g : Basis K v ≃ Basis L w)
    (hf : ∀ X : Operator (Basis K a),
      (restriction (H:=L) hw).toLinearMap ((QChannel.reindex f).toLinearMap X) =
        (QChannel.reindex g).toLinearMap ((restriction (H:=K) hv).toLinearMap X))
    (X : Operator (Basis K a')) :
    (restriction (H:=L) (hb ▸ hw)).toLinearMap
        ((QChannel.reindex (cast (by rw [ha,hb]) f)).toLinearMap X) =
      (QChannel.reindex g).toLinearMap ((restriction (H:=K) (ha ▸ hv)).toLinearMap X) := by
  cases ha
  cases hb
  exact hf X

universe u v w v' w'
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {M' : Type v'} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N' : Type w'} [TopologicalSpace N'] [ChartedSpace (Ambient (d - 1)) N']
variable [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d - 1)) ∞ N']
variable [CompactSpace M'] [T2Space M']
variable {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R R' : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {p : Point b R} {q : Point b' R'}
variable {a c : ℝ} {ha : 0≤a} {haR : a<R} {hc : 0≤c} {hcR : c<R'}
variable (e : SourceEmbedding (workingSource H p a ha haR) (workingSource H q c hc hcR))
variable (hvisible : e.map '' visibleRegion b a ⊆ visibleRegion b' c)

/-- The original host product and its full finite occurrence product have
exactly the same factors. -/
def fullCoordinates (q : Point b' R') : OriginalBasis (H:=H) q ≃ (originalSource H q).FullBasis :=
  (originalSource H q).fullBasisEquiv.symm

set_option maxHeartbeats 1600000 in
private theorem original_toTarget (K : Set M) (X : Operator (OriginalBasis (H:=H) p)) :
    ((originalSource H q).restriction (image_subset_range (SelectedOriginalSubsource.embedding e hvisible).map K)).toLinearMap
      ((QChannel.reindex (SelectedOriginalSubsource.originalCoordinates e hvisible)).toLinearMap X) =
      ((SelectedOriginalSubsource.embedding e hvisible).toTarget K).toLinearMap
        ((originalSubsetReadout p K).toLinearMap X) := by
  let s := originalSource H p
  let t := originalSource H q
  let k := SelectedOriginalSubsource.embedding e hvisible
  exact restriction_reindex_cast s.localBasis t.localBasis
    s.regionSites_univ (congrArg t.regionSites (image_univ (f:=k.map)))
    (s.regionSites_mono (subset_univ K)) (t.regionSites_mono (image_mono (subset_univ K)))
    (k.basisEquiv univ) (k.basisEquiv K)
    (fun Y => k.restriction_toTarget (subset_univ K) Y)
    ((QChannel.reindex s.fullBasisEquiv.symm).toLinearMap X)

/-- The whole original-coordinate readout has exactly the finite occurrence
pullback on the entire original subsource. -/
theorem fullReadout_original_channel (X : Operator (OriginalBasis (H:=H) q)) :
    ((SelectedOriginalSubsource.embedding e hvisible).fullReadout univ).toLinearMap
      ((QChannel.reindex (fullCoordinates (H:=H) q)).toLinearMap X) =
      (originalSubsetReadout p univ).toLinearMap
        ((SelectedOriginalSubsource.channel e hvisible).toLinearMap X) := by
  let k := SelectedOriginalSubsource.embedding e hvisible
  let K := range k.map
  let Y := (originalSubsetReadout q K).toLinearMap X
  have ht := original_toTarget e hvisible univ
    ((SelectedOriginalSubsource.channel e hvisible).toLinearMap X)
  have hc : (QChannel.reindex (SelectedOriginalSubsource.originalCoordinates e hvisible)).toLinearMap
      ((SelectedOriginalSubsource.channel e hvisible).toLinearMap X) = Y :=
    reindex_inverse_apply (SelectedOriginalSubsource.originalCoordinates e hvisible) Y
  rw [hc] at ht
  have he := congrArg (k.fromTarget univ).toLinearMap ht
  rw [k.fromTarget_toTarget] at he
  have hr : ((originalSource H q).restriction (image_subset_range k.map univ)).toLinearMap Y =
      ((originalSource H q).readout (k.map '' univ)).toLinearMap
        ((QChannel.reindex (fullCoordinates (H:=H) q)).toLinearMap X) :=
    restriction_comp (H:=(originalSource H q).localBasis)
      ((originalSource H q).regionSites_subset_all K)
      ((originalSource H q).regionSites_mono (image_subset_range k.map univ)) _
  rw [hr] at he
  exact he

/-- Every joint original state obeys the same coordinate identity. -/
theorem fullReadout_original_channel_ancilla
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × OriginalBasis (H:=H) q)) :
    (((SelectedOriginalSubsource.embedding e hvisible).fullReadout univ).ancilla A).toLinearMap
      (((QChannel.reindex (fullCoordinates (H:=H) q)).ancilla A).toLinearMap X) =
      ((originalSubsetReadout p univ).ancilla A).toLinearMap
        (((SelectedOriginalSubsource.channel e hvisible).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (fullReadout_original_channel e hvisible (bipartiteBlock X i j)) x) y

section FiniteReference
variable (K : Set N) (r₀ : ℝ) {U₀ : Set (Ambient d)} (hU₀ : Bornology.IsBounded U₀)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r₀)))
variable (hWU : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r₀) ⊆ U₀)

include hW in
/-- Injectivity is required only on the supplied selected physical reference;
it implies injectivity on the original source retained by this readout. -/
theorem original_injOn : InjOn (originalSource H p).map univ := by
  intro x _ y _ hxy
  apply original_injective b a
  apply hW
  · exact visibleRegion_subset_selectedWitnessRegion b a K (2*r₀) ⟨x,rfl⟩
  · exact visibleRegion_subset_selectedWitnessRegion b a K (2*r₀) ⟨y,rfl⟩
  · change p.completedMap a (original b a x) = p.completedMap a (original b a y)
    change p.f.map x = p.f.map y at hxy
    simpa only [p.completedMap_original] using hxy

include hWU in
/-- The original source uses only the same finite reference window. -/
theorem original_image_subset : (originalSource H p).map '' univ ⊆ U₀ := by
  rintro _ ⟨x,_,rfl⟩
  exact hWU ⟨original b a x,
    visibleRegion_subset_selectedWitnessRegion b a K (2*r₀) ⟨x,rfl⟩,
    p.completedMap_original a x⟩

/-- The finite selected reference, read on the whole original source,
is the literal finite-window reference in those source coordinates. -/
theorem originalReadout_finiteChannel (X : Operator (H.RegionBasis U₀ hU₀)) :
    (originalSubsetReadout p univ).toLinearMap
      ((FiniteSelectedReference.channel p a ha haR K r₀ hU₀ hW hWU).toLinearMap X) =
    (FiniteEmbeddedWitness.toSource (originalSource H p) (original_injOn K r₀ hW) hU₀
      (original_image_subset K r₀ hWU)).toLinearMap X := by
  have hsub := FiniteSelectedReference.originalSubset_subset (b:=b) a K r₀ (univ : Set M)
  have hread := FiniteSelectedReference.originalSubsetReadout_channel
    p a ha haR K r₀ hU₀ hW hWU univ X
  have hn := FiniteEmbeddedSourceNaturality.fromTarget_toSource
    (originalEmbedding (H:=H) a ha haR p) univ (hW.mono hsub) hU₀
    ((image_mono hsub).trans hWU) X
  exact hread.trans hn

theorem originalReadout_finiteChannel_ancilla
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × H.RegionBasis U₀ hU₀)) :
    ((originalSubsetReadout p univ).ancilla A).toLinearMap
      (((FiniteSelectedReference.channel p a ha haR K r₀ hU₀ hW hWU).ancilla A).toLinearMap X) =
    ((FiniteEmbeddedWitness.toSource (originalSource H p) (original_injOn K r₀ hW) hU₀
      (original_image_subset K r₀ hWU)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (originalReadout_finiteChannel K r₀ hU₀ hW hWU
    (bipartiteBlock X i j)) x) y

end FiniteReference

section ActualDouble
open DoubledOccurrenceReadout DoubledSubsourceReadout
variable {U₁ U₂ G : Set (Ambient d)} [CompactSpace U₁] [CompactSpace U₂]
variable (hG : IsClosed G) (hne : G.Nonempty) (hGU₁ : G⊆U₁) (hGU₂ : G⊆U₂)
variable (hrel : IsOpen ((Subtype.val : ↥(U₁ ∩ U₂) → Ambient d) ⁻¹' G))
local instance doubledCompact : CompactSpace (DoubledCompactSource.Source U₁ U₂ G) :=
  DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
local notation "doubleSource" => source H hG hne hGU₁ hGU₂ hrel
variable (f : SourceEmbedding (originalSource H q) (source H hG hne hGU₁ hGU₂ hrel))
variable (hf : Function.Surjective f.map)

/-- Push the entire original host state onto its actual doubled source.
This channel is chosen before any spectator or state. -/
def pushChannel : QChannel (OriginalBasis (H:=H) q) (doubleSource).FullBasis :=
  (f.fullToTarget hf).comp (QChannel.reindex (fullCoordinates (H:=H) q))

set_option maxHeartbeats 800000 in
/-- The composite original subsource readout agrees with the selected
original-coordinate readout, without embedding its completion into Double. -/
theorem composite_readout_push (X : Operator (OriginalBasis (H:=H) q)) :
    (((SelectedOriginalSubsource.embedding e hvisible).comp f).fullReadout univ).toLinearMap
      ((pushChannel hG hne hGU₁ hGU₂ hrel f hf).toLinearMap X) =
      (originalSubsetReadout p univ).toLinearMap
        ((SelectedOriginalSubsource.channel e hvisible).toLinearMap X) :=
  (SourceEmbedding.fullReadout_comp_fullToTarget
    (SelectedOriginalSubsource.embedding e hvisible) f hf univ _).trans
      (fullReadout_original_channel e hvisible X)

theorem composite_readout_push_ancilla
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × OriginalBasis (H:=H) q)) :
    ((((SelectedOriginalSubsource.embedding e hvisible).comp f).fullReadout univ).ancilla A).toLinearMap
      (((pushChannel hG hne hGU₁ hGU₂ hrel f hf).ancilla A).toLinearMap X) =
      ((originalSubsetReadout p univ).ancilla A).toLinearMap
        (((SelectedOriginalSubsource.channel e hvisible).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (composite_readout_push e hvisible hG hne hGU₁ hGU₂ hrel f hf
    (bipartiteBlock X i j)) x) y

variable (K : Set N) (r₀ : ℝ) {U₀ : Set (Ambient d)} (hU₀ : Bornology.IsBounded U₀)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r₀)))
variable (hWU : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r₀) ⊆ U₀)
variable {T : Set (Ambient d)} (j : T → DoubledCompactSource.Source U₁ U₂ G)
variable (hj : ∀ x, DoubledCompactSource.physical U₁ U₂ G (j x) = x.val)
variable (L : Finset H.Site)
variable (hL : ∀ i ∈ L, H.position i ∈ (originalSource H p).map '' univ)
variable (hT : ∀ i ∈ L, H.position i ∈ T)
variable (hmap : ∀ (i : L) (x : M), p.f.map x = H.position i.val →
  f.map (SelectedOriginalSubsource.originalMap e x) = j ⟨H.position i.val,hT i.val i.property⟩)

include hL hWU in
/-- The selected physical labels lie in the same original reference window. -/
theorem labels_subset_window : L ⊆ H.regionSites U₀ hU₀ := by
  intro i hi
  exact (H.mem_regionSites U₀ hU₀ i).mpr (original_image_subset K r₀ hWU (hL i hi))

include hmap in
set_option maxHeartbeats 1600000 in
/-- Whole original Yi agreement gives the exact copied physical marginal
of the pushed X state. The only copy-identification premise is the actual
geometric map on original source points; no exterior completion is embedded. -/
theorem copyReadout_push_eq_of_original_eq
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρX : QState (A × OriginalBasis (H:=H) q)) (ρphys : QState (A × H.RegionBasis U₀ hU₀))
    (heq : ((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX =
      ((FiniteSelectedReference.channel p a ha haR K r₀ hU₀ hW hWU).ancilla A).mapState ρphys) :
    ((copyReadout H hG hne hGU₁ hGU₂ hrel j hj L hT).ancilla A).mapState
      (((pushChannel hG hne hGU₁ hGU₂ hrel f hf).ancilla A).mapState ρX) =
      ((restriction (H:=H.siteBasis) (labels_subset_window K r₀ hU₀ hWU L hL)).ancilla A).mapState ρphys := by
  let g := (SelectedOriginalSubsource.embedding e hvisible).comp f
  let hsource := original_injOn K r₀ hW
  let himage := original_image_subset K r₀ hWU
  let hb := hU₀.subset himage
  have hs : ((g.fullReadout univ).ancilla A).mapState
        (((pushChannel hG hne hGU₁ hGU₂ hrel f hf).ancilla A).mapState ρX) =
      ((FiniteEmbeddedWitness.toSource (originalSource H p) hsource hU₀ himage).ancilla A).mapState ρphys := by
    have hp : ((g.fullReadout univ).ancilla A).mapState
          (((pushChannel hG hne hGU₁ hGU₂ hrel f hf).ancilla A).mapState ρX) =
        ((originalSubsetReadout p univ).ancilla A).mapState
          (((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX) :=
      QState.ext (composite_readout_push_ancilla e hvisible hG hne hGU₁ hGU₂ hrel f hf A ρX.val)
    have he := congrArg ((originalSubsetReadout p univ).ancilla A).mapState heq
    have hr : ((originalSubsetReadout p univ).ancilla A).mapState
          (((FiniteSelectedReference.channel p a ha haR K r₀ hU₀ hW hWU).ancilla A).mapState ρphys) =
        ((FiniteEmbeddedWitness.toSource (originalSource H p) hsource hU₀ himage).ancilla A).mapState ρphys :=
      QState.ext (originalReadout_finiteChannel_ancilla K r₀ hU₀ hW hWU A ρphys.val)
    exact hp.trans (he.trans hr)
  exact readout_eq_of_pullFull_eq_fromFinite H hG hne hGU₁ hGU₂ hrel
    (originalSource H p) g hsource hb j hj L hL hT (fun i x _ hx => hmap i x hx)
    (H.regionSites U₀ hU₀) (H.regionSites_mono hb hU₀ himage) A
    (((pushChannel hG hne hGU₁ hGU₂ hrel f hf).ancilla A).mapState ρX) ρphys hs

end ActualDouble
end ExtendibilityPaper.DoubledOriginalSubsourceReadout

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.DoubledOriginalSubsourceReadout.fullCoordinates,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.fullReadout_original_channel,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.fullReadout_original_channel_ancilla,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.original_injOn,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.original_image_subset,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.originalReadout_finiteChannel,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.originalReadout_finiteChannel_ancilla,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.pushChannel,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.composite_readout_push,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.composite_readout_push_ancilla,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.labels_subset_window,
      ``ExtendibilityPaper.DoubledOriginalSubsourceReadout.copyReadout_push_eq_of_original_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
