import ExtendibilityPaper.Quantum.TameAnchoredChannel
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredCore
import ExtendibilityPaper.Quantum.TameNearbyCoreReadout
import ExtendibilityPaper.Quantum.TameNearbyInverse

/-! Read every nearby source in one fixed core of the reference completion.
The coordinates are the actual anchor embeddings, and the core contains each
source's depth-five core while lying inside its protected depth-three core. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameAnchoredCoreReadout
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameMacroRecovery TameNearbyBidirectional ImmersedConstraints
open TameCoreReadout TameAnchoredChannel FiniteSystem

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p : Point b R} {hr : 0<r} {hw : 8*r<R}
variable (a : Anchor p hr hw)

def fixedCore (_a : Anchor p hr hw) : Set (Completion b (8*r)) :=
  original b (8*r) '' deepOriginal p.collar (4*r)

def sourceCore (q : a.domain) : Set M :=
  anchorOriginalCore a.map (fixedCore a) q

theorem sourceCore_sandwich (q : a.domain) :
    deepOriginal q.val.collar (5*r) ⊆ sourceCore a q ∧
      sourceCore a q ⊆ deepOriginal q.val.collar (3*r) :=
  anchorOriginalCore_sandwich a.map Subtype.val (fixedCore a)
    (fun q => (a.closed_map q).injective) a.deep_inside a.deep_cover q

/-- The original source is embedded into the one fixed reference completion. -/
def originalAnchor (q : a.domain) :
    SourceEmbedding (originalSource H q.val) (workingSource H p (8*r) (by linarith) hw) where
  map x := a.map q (original b (4*r) x)
  injective := (a.closed_map q).injective.comp (original_injective b (4*r))
  physical x := (a.physical q (original b (4*r) x)).trans
    (q.val.completedMap_original (4*r) x)

theorem originalAnchor_image (q : a.domain) :
    (originalAnchor (H:=H) a q).map '' sourceCore a q = fixedCore a := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx
  · intro z hz
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := a.deep_cover q hz
    exact ⟨x,show a.map q (original b (4*r) x) ∈ fixedCore a by rwa [he],he⟩

abbrev FixedBasis := (workingSource H p (8*r) (by linarith) hw).RegionBasis (fixedCore a)

def coreEquiv (q : a.domain) :
    (originalSource H q.val).RegionBasis (sourceCore a q) ≃ FixedBasis (H:=H) a :=
  cast (congrArg (fun K => (originalSource H q.val).RegionBasis (sourceCore a q) ≃
    (workingSource H p (8*r) (by linarith) hw).RegionBasis K)
    (originalAnchor_image (H:=H) a q))
    ((originalAnchor (H:=H) a q).basisEquiv (sourceCore a q))

def coreCoordinates (q : a.domain) :
    QChannel ((originalSource H q.val).RegionBasis (sourceCore a q)) (FixedBasis (H:=H) a) :=
  QChannel.reindex (coreEquiv a q)

private theorem cast_basisEquiv_symm_apply {α β : Type*} (A : α → Type*) (B : β → Type*)
    {s : Finset α} {t t' : Finset β} (ht : t = t')
    (e : Basis A s ≃ Basis B t) (ψ : Basis B t') (i : s) :
    (cast (congrArg (fun z => Basis A s ≃ Basis B z) ht) e).symm ψ i =
      e.symm (fun j => ψ ⟨j.val, ht ▸ j.property⟩) i := by
  cases ht
  rfl

/-- The fixed-core coordinates preserve the physical label and the literal
anchor image of every source occurrence. -/
def coreOccurrence (q : a.domain)
    (i : (originalSource H q.val).regionSites (sourceCore a q)) :
    (workingSource H p (8*r) (by linarith) hw).regionSites (fixedCore a) :=
  ⟨(originalAnchor a q).occurrenceMap i.val,
    (workingSource H p (8*r) (by linarith) hw).mem_regionSites _ _ |>.mpr
      ((originalSource H q.val).mem_regionSites _ _ |>.mp i.property)⟩

theorem coreEquiv_symm_apply (q : a.domain) (ψ : FixedBasis (H:=H) a)
    (i : (originalSource H q.val).regionSites (sourceCore a q)) :
    (coreEquiv a q).symm ψ i = ψ (coreOccurrence a q i) := by
  exact (cast_basisEquiv_symm_apply _ _
    (congrArg (workingSource H p (8*r) (by linarith) hw).regionSites
      (originalAnchor_image (H:=H) a q))
    ((originalAnchor a q).basisEquiv (sourceCore a q)) ψ i).trans
      ((originalAnchor a q).basisEquiv_symm_apply _ _ _)

/-- A physical partial trace followed by the actual fixed-anchor coordinates. -/
def coreReadout (q : a.domain) : QChannel (OriginalBasis (H:=H) q.val) (FixedBasis (H:=H) a) :=
  (coreCoordinates a q).comp (originalSubsetReadout q.val (sourceCore a q))

theorem originalSubsetReadout_restrict (q : Point b R) {K L : Set M} (hKL : K ⊆ L)
    (X : Operator (OriginalBasis (H:=H) q)) :
    ((originalSource H q).restriction hKL).toLinearMap
      ((originalSubsetReadout q L).toLinearMap X) = (originalSubsetReadout q K).toLinearMap X :=
  restriction_comp ((originalSource H q).regionSites_subset_all L)
    ((originalSource H q).regionSites_mono hKL) _

theorem originalSubsetReadout_restrict_ancilla (q : Point b R) {K L : Set M} (hKL : K ⊆ L)
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × OriginalBasis (H:=H) q)) :
    (((originalSource H q).restriction hKL).ancilla A).toLinearMap
      (((originalSubsetReadout q L).ancilla A).toLinearMap X) =
        ((originalSubsetReadout q K).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (originalSubsetReadout_restrict q hKL
    (Matrix.bipartiteBlock X i j)) x) y

/-- The larger fixed core determines every admitted state because it contains
the actual depth-five reconstruction core. -/
theorem coreReadout_injOn (data : BallDataOn H U R) {micro : ℝ}
    (hscale : 512*r ≤ R) (hmicro : 0<micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (q : a.domain) (hbuffer : q.val.HasDataBuffer U (8*r))
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn ((coreReadout (H:=H) a q).ancilla A).mapState
      (stateSetWithAncilla data (8*r) (by linarith) hw A hr (by linarith) (by linarith) q.val) := by
  intro ρ hρ σ hσ he
  apply TameCoreReadout.coreReadout_injOn_stateSetWithAncilla q.val data hr hscale
    hmicro hmicroMax hbuffer hdata A hρ hσ
  have hcore : ((originalSubsetReadout q.val (sourceCore a q)).ancilla A).mapState ρ =
      ((originalSubsetReadout q.val (sourceCore a q)).ancilla A).mapState σ := by
    rw [coreReadout,QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp] at he
    apply QState.ext
    have h := congrArg QState.val he
    ext ⟨i,x⟩ ⟨j,y⟩
    simpa [coreCoordinates,QChannel.ancilla,QChannel.mapState,QChannel.reindex,
      Matrix.idTensorMapLM_apply,Matrix.idTensorMap_apply,Matrix.bipartiteBlock_apply,
      Matrix.equivReindexMap,Matrix.coe_reindexLinearEquiv,Matrix.reindex_apply] using
      congrFun (congrFun h (i,coreEquiv a q x)) (j,coreEquiv a q y)
  apply QState.ext
  have h := congrArg (((originalSource H q.val).restriction (sourceCore_sandwich a q).1).ancilla A).mapState hcore
  have hv := congrArg QState.val h
  simpa only [QChannel.mapState, originalSubsetReadout_restrict_ancilla,
    TameCoreReadout.coreReadout] using hv

end ExtendibilityPaper.TameAnchoredCoreReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameAnchoredCoreReadout.originalAnchor,
      ``ExtendibilityPaper.TameAnchoredCoreReadout.originalAnchor_image,
      ``ExtendibilityPaper.TameAnchoredCoreReadout.coreReadout,
      ``ExtendibilityPaper.TameAnchoredCoreReadout.coreEquiv_symm_apply,
      ``ExtendibilityPaper.TameAnchoredCoreReadout.coreReadout_injOn] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
