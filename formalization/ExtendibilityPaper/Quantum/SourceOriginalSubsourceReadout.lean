import ExtendibilityPaper.Quantum.SourceOccurrenceReadout
import ExtendibilityPaper.Quantum.DoubledOriginalSubsourceReadout

/-!
# Actual source-copy readouts from embedded original agreement

Literal copy factors in an arbitrary compact immersed host are read through
actual source inclusions. The selected original-subsource agreement implies
the finite physical marginal, without any global map to a native double and
without identifying distinct host points with coincident physical labels.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Matrix Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SourceOriginalSubsourceReadout
open FiniteSystem ImmersedConstraints SourceOccurrenceReadout

namespace Generic
universe u v w z
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable (H : AmbientSpinSystem.{u,v} E)
variable {Q : Type z} [TopologicalSpace Q] [CompactSpace Q]
variable (t : Source H Q)
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) (e : SourceEmbedding s t)
variable {W : Set P} (hinj : InjOn s.map W) (hb : Bornology.IsBounded (s.map '' W))

/-- Pull a full host density onto the selected subsource region by its
actual finite occurrence coordinates. -/
def pullFull : QChannel (t).FullBasis (s.RegionBasis W) :=
  (e.fromTarget W).comp ((t).readout (e.map '' W))

omit [ProperSpace E] in
/-- This is the same pullback as the existing source API on every admitted
host; the outer restriction is a genuine partial trace. -/
theorem pullback_readout {Z : Set (Q)}
    (hWZ : e.map '' W ⊆ Z) (X : Operator (t).FullBasis) :
    (e.pullback hWZ).toLinearMap (((t).readout Z).toLinearMap X) =
      (pullFull H t s e (W:=W)).toLinearMap X := by
  change (e.fromTarget W).toLinearMap
    (((t).restriction hWZ).toLinearMap (((t).readout Z).toLinearMap X)) = _
  exact congrArg (e.fromTarget W).toLinearMap
    (restriction_comp (H:=(t).localBasis) ((t).regionSites_subset_all Z)
      ((t).regionSites_mono hWZ) X)

omit [ProperSpace E] in
theorem pullback_readout_ancilla {Z : Set (Q)}
    (hWZ : e.map '' W ⊆ Z) (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (t).FullBasis)) :
    ((e.pullback hWZ).ancilla A).toLinearMap ((((t).readout Z).ancilla A).toLinearMap X) =
      ((pullFull H t s e (W:=W)).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (pullback_readout H t s e hWZ
    (bipartiteBlock X a b)) x) y

/-- Physical coordinates of the entire selected image. The inverse source
embedding is used before reading physical labels, so sheet multiplicity is preserved. -/
def hostOccurrenceEquiv : (t).regionSites (e.map '' W) ≃ H.regionSites (s.map '' W) hb :=
  (e.occurrenceEquiv W).symm.trans (FiniteEmbeddedWitness.occurrenceEquiv s hinj hb)

@[simp] theorem hostOccurrenceEquiv_label (i : (t).regionSites (e.map '' W)) :
    (hostOccurrenceEquiv H t s e hinj hb i).val = i.val.val.1 := rfl

def hostBasisEquiv : (t).RegionBasis (e.map '' W) ≃ H.RegionBasis (s.map '' W) hb :=
  relabelBasis (hostOccurrenceEquiv H t s e hinj hb) (fun _ => Equiv.refl _)

theorem hostBasisEquiv_eq : hostBasisEquiv H t s e hinj hb =
    (e.basisEquiv W).symm.trans (FiniteEmbeddedWitness.basisEquiv s hinj hb) := by
  apply Equiv.ext
  intro ψ
  funext i
  change _ = (e.basisEquiv W).symm ψ ((FiniteEmbeddedWitness.occurrenceEquiv s hinj hb).symm i)
  rw [e.basisEquiv_symm_apply]
  rfl

variable {T : Set E} (j : T → Q)
variable (hj : ∀ x, t.map (j x) = x.val)
variable (L : Finset H.Site) (hL : ∀ i ∈ L, H.position i ∈ s.map '' W)
variable (hT : ∀ i ∈ L, H.position i ∈ T)
variable (hmap : ∀ (i : L) (x : P), x ∈ W → s.map x = H.position i.val →
  e.map x = j ⟨H.position i.val,hT i.val i.property⟩)

include hj hL hT hmap in
omit [ProperSpace E] [CompactSpace P] in
/-- Every selected copy occurrence is present in the actual embedded image. -/
theorem copySites_subset_image : copySites H t j L ⊆
    (t).regionSites (e.map '' W) := by
  intro i hi
  have hiL := ((mem_copySites H t j L i).mp hi).2
  obtain ⟨x,hx,hphys⟩ := hL i.val.1 hiL
  have hcopy := congrArg (fun k => k.val.val.2)
    ((copyOccurrenceEquiv H t j hj L hT).symm_apply_apply ⟨i,hi⟩)
  apply ((t).mem_regionSites _ _).mpr
  exact ⟨x,hx,(hmap ⟨i.val.1,hiL⟩ x hx hphys).trans hcopy⟩

include hT hmap in
/-- Within the embedded image, selected source factors correspond precisely
to the selected physical labels. -/
theorem selected_mem_iff (i : (t).regionSites (e.map '' W)) :
    i.val ∈ copySites H t j L ↔
      (hostOccurrenceEquiv H t s e hinj hb i).val ∈ L := by
  rw [hostOccurrenceEquiv_label,mem_copySites]
  constructor
  · exact fun h => h.2
  · intro hiL
    obtain ⟨x,hx,hxi⟩ := ((t).mem_regionSites _ _).mp i.property
    have hphys : s.map x = H.position i.val.val.1 :=
      (e.physical x).symm.trans ((congrArg (t).map hxi).trans i.val.property)
    exact ⟨⟨⟨H.position i.val.val.1,hT _ hiL⟩,
      (hmap ⟨i.val.val.1,hiL⟩ x hx hphys).symm.trans hxi⟩,hiL⟩

include hL in
omit [CompactSpace P] in
theorem labels_subset : L ⊆ H.regionSites (s.map '' W) hb := by
  intro i hi
  exact (H.mem_regionSites _ _ _).mpr (hL i hi)

/-- The selected coordinate equivalence is the actual copy coordinate map. -/
theorem selectedBasisEquiv_eq :
    subsetBasisEquiv (H:=(t).localBasis) (H':=H.siteBasis)
      (hostOccurrenceEquiv H t s e hinj hb)
      (fun _ => Equiv.refl _) (copySites_subset_image H t s e j hj L hL hT hmap)
      (labels_subset H s hb L hL)
      (selected_mem_iff H t s e hinj hb j L hT hmap) =
    copyBasisEquiv H t j hj L hT := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  rfl

/-- The source's own physical-label marginal after its actual occurrence
coordinates are converted to the embedded physical image. -/
def physicalReadout : QChannel (s.RegionBasis W) (Basis H.siteBasis L) :=
  (restriction (H:=H.siteBasis) (labels_subset H s hb L hL)).comp
    (FiniteEmbeddedWitness.toPhysical s hinj hb)

theorem host_toPhysical (X : Operator ((t).RegionBasis (e.map '' W))) :
    (QChannel.reindex (hostBasisEquiv H t s e hinj hb)).toLinearMap X =
      (FiniteEmbeddedWitness.toPhysical s hinj hb).toLinearMap ((e.fromTarget W).toLinearMap X) := by
  rw [hostBasisEquiv_eq]
  ext i k
  rfl

include hmap in
/-- Geometric copy-map agreement implies the actual quantum readout identity
on every operator; no quantum commutation or readout equation is assumed. -/
theorem copyReadout_pullFull (X : Operator (t).FullBasis) :
    (copyReadout H t j hj L hT).toLinearMap X =
      (physicalReadout H s hinj hb L hL).toLinearMap
        ((pullFull H t s e (W:=W)).toLinearMap X) := by
  have hcopy := copySites_subset_image H t s e j hj L hL hT hmap
  have hlabels := labels_subset H s hb L hL
  have hh := restriction_relabel (H:=(t).localBasis) (H':=H.siteBasis)
    (hostOccurrenceEquiv H t s e hinj hb) (fun _ => Equiv.refl _)
    hcopy hlabels (selected_mem_iff H t s e hinj hb j L hT hmap)
    (((t).readout (e.map '' W)).toLinearMap X)
  rw [selectedBasisEquiv_eq H t s e hinj hb j hj L hL hT hmap] at hh
  have hc := congrArg (copyToPhysical H t j hj L hT).toLinearMap
    (restriction_comp (H:=(t).localBasis) ((t).regionSites_subset_all (e.map '' W)) hcopy X)
  have he := congrArg (restriction (H:=H.siteBasis) hlabels).toLinearMap
    (host_toPhysical H t s e hinj hb
      (((t).readout (e.map '' W)).toLinearMap X))
  exact hc.symm.trans (hh.symm.trans he)

include hmap in
/-- The same physical identity retains arbitrary external correlations. -/
theorem copyReadout_pullFull_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (t).FullBasis)) :
    ((copyReadout H t j hj L hT).ancilla A).toLinearMap X =
      ((physicalReadout H s hinj hb L hL).ancilla A).toLinearMap
        (((pullFull H t s e (W:=W)).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (copyReadout_pullFull H t s e hinj hb
    j hj L hL hT hmap (bipartiteBlock X a b)) x) y

include hmap in
theorem copyReadout_pullFull_state (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (t).FullBasis)) :
    ((copyReadout H t j hj L hT).ancilla A).mapState ρ =
      ((physicalReadout H s hinj hb L hL).ancilla A).mapState
        (((pullFull H t s e (W:=W)).ancilla A).mapState ρ) :=
  QState.ext (copyReadout_pullFull_ancilla H t s e hinj hb
    j hj L hL hT hmap A ρ.val)

include hmap in
/-- Whole-subsource agreement implies the literal source-copy marginal
agreement used by finite-source recovery. -/
theorem readout_eq_of_pullFull_eq (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (t).FullBasis)) (η : QState (A × s.RegionBasis W))
    (hη : ((pullFull H t s e (W:=W)).ancilla A).mapState ρ = η) :
    ((copyReadout H t j hj L hT).ancilla A).mapState ρ =
      ((physicalReadout H s hinj hb L hL).ancilla A).mapState η := by
  rw [copyReadout_pullFull_state H t s e hinj hb j hj L hL hT hmap A ρ,hη]

/-- An embedded selected source density constructed from a finite physical
host: literal physical restriction followed by the actual occurrence coordinates. -/
def fromFinitePhysical (V₀ : Finset H.Site) (hWV : H.regionSites (s.map '' W) hb ⊆ V₀) :
    QChannel (Basis H.siteBasis V₀) (s.RegionBasis W) :=
  (FiniteEmbeddedWitness.fromPhysical s hinj hb).comp (restriction (H:=H.siteBasis) hWV)

/-- Reading physical labels after this source construction is exactly finite
partial trace, on all operators. -/
theorem physicalReadout_fromFinite (V₀ : Finset H.Site)
    (hWV : H.regionSites (s.map '' W) hb ⊆ V₀) (X : Operator (Basis H.siteBasis V₀)) :
    (physicalReadout H s hinj hb L hL).toLinearMap
      ((fromFinitePhysical H s hinj hb V₀ hWV).toLinearMap X) =
      (restriction (H:=H.siteBasis) ((labels_subset H s hb L hL).trans hWV)).toLinearMap X := by
  have hi := reindex_inverse_apply (FiniteEmbeddedWitness.basisEquiv s hinj hb)
    ((restriction (H:=H.siteBasis) hWV).toLinearMap X)
  exact (congrArg (restriction (H:=H.siteBasis) (labels_subset H s hb L hL)).toLinearMap hi).trans
    (restriction_comp hWV (labels_subset H s hb L hL) X)

include hmap in
/-- Whole selected-subsource state agreement supplies the literal finite
physical readout equality needed by recovery, for the same external system. -/
theorem readout_eq_of_pullFull_eq_fromFinite (V₀ : Finset H.Site)
    (hWV : H.regionSites (s.map '' W) hb ⊆ V₀)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (t).FullBasis)) (σ : QState (A × Basis H.siteBasis V₀))
    (hσ : ((pullFull H t s e (W:=W)).ancilla A).mapState ρ =
      ((fromFinitePhysical H s hinj hb V₀ hWV).ancilla A).mapState σ) :
    ((copyReadout H t j hj L hT).ancilla A).mapState ρ =
      ((restriction (H:=H.siteBasis) ((labels_subset H s hb L hL).trans hWV)).ancilla A).mapState σ := by
  have hr := readout_eq_of_pullFull_eq H t s e hinj hb
    j hj L hL hT hmap A ρ _ hσ
  apply hr.trans
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (physicalReadout_fromFinite H s hinj hb L hL V₀ hWV
    (bipartiteBlock σ.val a b)) x) y

include hmap in
/-- The same consequence accepts the public SourceEmbedding.pullback on any
containing target host, as produced by subsource-agreement theorems. -/
theorem readout_eq_of_pullback_eq_fromFinite
    {Z : Set (Q)} (hWZ : e.map '' W ⊆ Z)
    (V₀ : Finset H.Site) (hWV : H.regionSites (s.map '' W) hb ⊆ V₀)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (t).FullBasis)) (σ : QState (A × Basis H.siteBasis V₀))
    (hσ : ((e.pullback hWZ).ancilla A).mapState ((((t).readout Z).ancilla A).mapState ρ) =
      ((fromFinitePhysical H s hinj hb V₀ hWV).ancilla A).mapState σ) :
    ((copyReadout H t j hj L hT).ancilla A).mapState ρ =
      ((restriction (H:=H.siteBasis) ((labels_subset H s hb L hL).trans hWV)).ancilla A).mapState σ := by
  have hp : ((pullFull H t s e (W:=W)).ancilla A).mapState ρ =
      ((e.pullback hWZ).ancilla A).mapState ((((t).readout Z).ancilla A).mapState ρ) :=
    QState.ext (pullback_readout_ancilla H t s e hWZ A ρ.val).symm
  exact readout_eq_of_pullFull_eq_fromFinite H t s e hinj hb
    j hj L hL hT hmap V₀ hWV A ρ σ (hp.trans hσ)

/-- The finite-source construction is the existing embedded-witness channel
when the physical host is supplied as a bounded ambient region. -/
theorem fromFinitePhysical_eq_toSource {Z : Set E} (hZ : Bornology.IsBounded Z)
    (hWZ : s.map '' W ⊆ Z) :
    fromFinitePhysical H s hinj hb (H.regionSites Z hZ) (H.regionSites_mono hb hZ hWZ) =
      FiniteEmbeddedWitness.toSource s hinj hZ hWZ := rfl

end Generic

section Original
open Geometry Geometry.TameParameterSpace WorkingCollar
open TameStateFamily TameCoreReadout DoubledOriginalSubsourceReadout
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

/-- The host's original basis is its full actual occurrence basis. This
channel introduces no auxiliary topological or physical source. -/
def hostChannel (q : Point b' R') : QChannel (OriginalBasis (H:=H) q)
    (originalSource H q).FullBasis :=
  QChannel.reindex (fullCoordinates (H:=H) q)

/-- Pulling back to the original subsource equals its selected readout in
original coordinates, on every operator. -/
theorem pullFull_hostChannel (X : Operator (OriginalBasis (H:=H) q)) :
    (Generic.pullFull H (originalSource H q) (originalSource H p)
      (SelectedOriginalSubsource.embedding e hvisible) (W:=univ)).toLinearMap
      ((hostChannel (H:=H) q).toLinearMap X) =
    (originalSubsetReadout p univ).toLinearMap
      ((SelectedOriginalSubsource.channel e hvisible).toLinearMap X) :=
  fullReadout_original_channel e hvisible X

theorem pullFull_hostChannel_ancilla
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × OriginalBasis (H:=H) q)) :
    ((Generic.pullFull H (originalSource H q) (originalSource H p)
      (SelectedOriginalSubsource.embedding e hvisible) (W:=univ)).ancilla A).toLinearMap
      (((hostChannel (H:=H) q).ancilla A).toLinearMap X) =
    ((originalSubsetReadout p univ).ancilla A).toLinearMap
      (((SelectedOriginalSubsource.channel e hvisible).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (pullFull_hostChannel e hvisible (bipartiteBlock X i j)) x) y

variable (K : Set N) (r₀ : ℝ) {U₀ : Set (Ambient d)} (hU₀ : Bornology.IsBounded U₀)
variable (hW : InjOn (workingSource H p a ha haR).map (selectedWitnessRegion b a K (2*r₀)))
variable (hWU : (workingSource H p a ha haR).map '' selectedWitnessRegion b a K (2*r₀) ⊆ U₀)
variable {T : Set (Ambient d)} (j : T → M')
variable (hj : ∀ x, (originalSource H q).map (j x) = x.val)
variable (L : Finset H.Site)
variable (hL : ∀ i ∈ L, H.position i ∈ (originalSource H p).map '' univ)
variable (hT : ∀ i ∈ L, H.position i ∈ T)
variable (hmap : ∀ (i : L) (x : M), p.f.map x = H.position i.val →
  SelectedOriginalSubsource.originalMap e x = j ⟨H.position i.val,hT i.val i.property⟩)

include hL hWU in
/-- Every retained copy label lies in the unchanged finite reference window. -/
theorem labels_subset_window : L ⊆ H.regionSites U₀ hU₀ := by
  intro i hi
  exact (H.mem_regionSites U₀ hU₀ i).mpr (original_image_subset K r₀ hWU (hL i hi))

include hmap in
/-- Actual whole-subannulus agreement implies the literal copied physical
marginal in the original host itself. Only source-level copy-map agreement is
needed; no bijection to a native doubled space is present. -/
theorem copyReadout_eq_of_original_eq
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρX : QState (A × OriginalBasis (H:=H) q)) (ρphys : QState (A × H.RegionBasis U₀ hU₀))
    (heq : ((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX =
      ((FiniteSelectedReference.channel p a ha haR K r₀ hU₀ hW hWU).ancilla A).mapState ρphys) :
    ((copyReadout H (originalSource H q) j hj L hT).ancilla A).mapState
      (((hostChannel (H:=H) q).ancilla A).mapState ρX) =
      ((restriction (H:=H.siteBasis) (labels_subset_window K r₀ hU₀ hWU L hL)).ancilla A).mapState ρphys := by
  let g := SelectedOriginalSubsource.embedding e hvisible
  let hsource := original_injOn K r₀ hW
  let himage := original_image_subset K r₀ hWU
  let hb := hU₀.subset himage
  have hs : ((Generic.pullFull H (originalSource H q) (originalSource H p) g (W:=univ)).ancilla A).mapState
        (((hostChannel (H:=H) q).ancilla A).mapState ρX) =
      ((FiniteEmbeddedWitness.toSource (originalSource H p) hsource hU₀ himage).ancilla A).mapState ρphys := by
    have hp : ((Generic.pullFull H (originalSource H q) (originalSource H p) g (W:=univ)).ancilla A).mapState
          (((hostChannel (H:=H) q).ancilla A).mapState ρX) =
        ((originalSubsetReadout p univ).ancilla A).mapState
          (((SelectedOriginalSubsource.channel e hvisible).ancilla A).mapState ρX) :=
      QState.ext (pullFull_hostChannel_ancilla e hvisible A ρX.val)
    have he := congrArg ((originalSubsetReadout p univ).ancilla A).mapState heq
    have hr : ((originalSubsetReadout p univ).ancilla A).mapState
          (((FiniteSelectedReference.channel p a ha haR K r₀ hU₀ hW hWU).ancilla A).mapState ρphys) =
        ((FiniteEmbeddedWitness.toSource (originalSource H p) hsource hU₀ himage).ancilla A).mapState ρphys :=
      QState.ext (originalReadout_finiteChannel_ancilla K r₀ hU₀ hW hWU A ρphys.val)
    exact hp.trans (he.trans hr)
  exact Generic.readout_eq_of_pullFull_eq_fromFinite H (originalSource H q)
    (originalSource H p) g hsource hb j hj L hL hT (fun i x _ hx => hmap i x hx)
    (H.regionSites U₀ hU₀) (H.regionSites_mono hb hU₀ himage) A
    (((hostChannel (H:=H) q).ancilla A).mapState ρX) ρphys hs

end Original
end ExtendibilityPaper.SourceOriginalSubsourceReadout

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.pullFull,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.pullback_readout,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.pullback_readout_ancilla,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copySites_subset_image,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.selected_mem_iff,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.selectedBasisEquiv_eq,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copyReadout_pullFull,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copyReadout_pullFull_ancilla,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.copyReadout_pullFull_state,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.readout_eq_of_pullFull_eq,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.fromFinitePhysical,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.physicalReadout_fromFinite,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.readout_eq_of_pullFull_eq_fromFinite,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.readout_eq_of_pullback_eq_fromFinite,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.Generic.fromFinitePhysical_eq_toSource,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.hostChannel,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.pullFull_hostChannel,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.pullFull_hostChannel_ancilla,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.labels_subset_window,
      ``ExtendibilityPaper.SourceOriginalSubsourceReadout.copyReadout_eq_of_original_eq] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
