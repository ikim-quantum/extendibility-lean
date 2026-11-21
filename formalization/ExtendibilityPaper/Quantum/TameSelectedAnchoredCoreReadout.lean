import ExtendibilityPaper.Quantum.TameSelectedAnchoredChannel
import ExtendibilityPaper.Quantum.TameSelectedCollarReconstruction
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut
import ExtendibilityPaper.Geometry.WorkingCollarAnchoredCore
import ExtendibilityPaper.Quantum.TameNearbyCoreReadout
import ExtendibilityPaper.Quantum.TameWidthSubsetReadout

/-! Read every nearby source in one fixed core of the reference completion.
The coordinates are the actual anchor embeddings, and the core contains each
source's depth-five core while lying inside its protected depth-three core. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameSelectedAnchoredCoreReadout
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameStateFamily TameSelectedMacroRecovery TameSelectedNearbyChannel ImmersedConstraints
open TameCoreReadout TameSelectedAnchoredChannel FiniteSystem

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
/-- The selected working cut is exactly an original-source region, including
the untouched fixed collar. -/
theorem cut_eq_original_image (p : Point b R) (a k : ℝ) (K : Set N)
    (ha : 0 ≤ a) (haR : a < R) (hk : 0 < k) (hka : k ≤ a) :
    TameSelectedMacroRecovery.cut p a K (-k) =
      original b a '' selectedDeepOriginal p.collar K k := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact selectedCut_neg_eq_original_image hu.some a a k ha hk hka haR K

/-- A readout entirely in original occurrence coordinates. -/
def selectedOriginalReadout (p : Point b R) (K : Set N) (k : ℝ) :=
  originalSubsetReadout (H:=H) p (selectedDeepOriginal p.collar K k)

def selectedCoreToDeep (p : Point b R) (K : Set N) {r : ℝ}
    (hr : 0 < r) (hw : 8*r < R) :=
  QChannel.reindex (originalSubsetEquiv (H:=H) p (8*r) (by positivity) hw
    (selectedDeepOriginal p.collar K (5*r))
    (show original b (8*r) '' selectedDeepOriginal p.collar K (5*r) =
      TameSelectedMacroRecovery.cut p (8*r) K (-5*r) by
      simpa only [neg_mul] using (cut_eq_original_image p (8*r) (5*r) K
        (by positivity) hw (by positivity) (by linarith)).symm))

theorem selectedCoreToDeep_readout (p : Point b R) (K : Set N) {r : ℝ}
    (hr : 0 < r) (hw : 8*r < R) (X : Operator (OriginalBasis (H:=H) p)) :
    (selectedCoreToDeep p K hr hw).toLinearMap
      ((selectedOriginalReadout p K (5*r)).toLinearMap X) =
    (TameSelectedCollarReconstruction.deepReadout p K hr hw).toLinearMap X :=
  originalSubsetEquiv_readout p (8*r) (by positivity) hw
    (selectedDeepOriginal p.collar K (5*r)) _
    (TameSelectedCollarReconstruction.deep_subset_visible p K hr) X

theorem selectedCoreToDeep_readout_ancilla_state (p : Point b R) (K : Set N) {r : ℝ}
    (hr : 0 < r) (hw : 8*r < R) (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × OriginalBasis (H:=H) p)) :
    ((selectedCoreToDeep p K hr hw).ancilla A).mapState
      (((selectedOriginalReadout p K (5*r)).ancilla A).mapState ρ) =
    ((TameSelectedCollarReconstruction.deepReadout p K hr hw).ancilla A).mapState ρ := by
  apply QState.ext
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (selectedCoreToDeep_readout p K hr hw
    (Matrix.bipartiteBlock ρ.val i j)) x) y

/-- The actual selected positive-witness reconstruction implies injectivity
of the original-coordinate selected core readout. -/
theorem selectedOriginalReadout_injOn (p : Point b R) (K : Set N) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 512*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(Geometry.packingBound d 32 : ℝ)^2))
    (hK : IsClopen K) (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn ((selectedOriginalReadout (H:=H) p K (5*r)).ancilla A).mapState
      (TameSelectedStateFamily.stateSetWithAncilla data (8*r) (by linarith) (by linarith)
        A K hr (by linarith) (by linarith) p) := by
  intro ρ hρ σ hσ he
  apply TameSelectedCollarReconstruction.deepReadout_injOn_stateSetWithAncilla
    p K data hr hscale hmicro hmicroMax hK hbuffer hdata A hρ hσ
  rw [← selectedCoreToDeep_readout_ancilla_state, ← selectedCoreToDeep_readout_ancilla_state, he]

variable {p : Point b R} {hr : 0<r} {hw : 8*r<R}
variable {K : Set N}
variable (a : Anchor p K hr hw)

def fixedCore (_a : Anchor p K hr hw) : Set (Completion b (8*r)) :=
  original b (8*r) '' selectedDeepOriginal p.collar K (4*r)

def sourceCore (q : a.domain) : Set M :=
  anchorOriginalCore a.map (fixedCore a) q

omit [CompactSpace M] [T2Space M] in
theorem sourceCore_sandwich (q : a.domain) :
    selectedDeepOriginal q.val.collar K (5*r) ⊆ sourceCore a q ∧
      sourceCore a q ⊆ selectedDeepOriginal q.val.collar K (3*r) :=
  by
    constructor
    · intro x hx
      exact a.deep_inside q ⟨_,⟨x,hx,rfl⟩,rfl⟩
    · intro x hx
      obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := a.deep_cover q hx
      exact original_injective b (4*r) ((a.closed_map q).injective he) ▸ hy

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

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
theorem originalSubsetReadout_restrict (q : Point b R) {K L : Set M} (hKL : K ⊆ L)
    (X : Operator (OriginalBasis (H:=H) q)) :
    ((originalSource H q).restriction hKL).toLinearMap
      ((originalSubsetReadout q L).toLinearMap X) = (originalSubsetReadout q K).toLinearMap X :=
  restriction_comp ((originalSource H q).regionSites_subset_all L)
    ((originalSource H q).regionSites_mono hKL) _

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [T2Space M] in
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
    (hK : IsClopen K)
    (hdata : Admission.IsReferenceExtendible data
      (Geometry.MicroRecipe.standardScheduledConfigurations d micro r))
    (q : a.domain) (hbuffer : q.val.HasDataBuffer U (8*r))
    (A : Type*) [Fintype A] [DecidableEq A] :
    InjOn ((coreReadout (H:=H) a q).ancilla A).mapState
      (TameSelectedStateFamily.stateSetWithAncilla data (8*r) (by linarith) hw A K hr (by linarith) (by linarith) q.val) := by
  intro ρ hρ σ hσ he
  apply selectedOriginalReadout_injOn q.val K data hr hscale
    hmicro hmicroMax hK hbuffer hdata A hρ hσ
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
    selectedOriginalReadout] using hv

end ExtendibilityPaper.TameSelectedAnchoredCoreReadout

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.cut_eq_original_image,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.selectedCoreToDeep_readout,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.selectedOriginalReadout_injOn,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.sourceCore_sandwich,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.originalAnchor,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.originalAnchor_image,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreReadout,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreEquiv_symm_apply,
      ``ExtendibilityPaper.TameSelectedAnchoredCoreReadout.coreReadout_injOn] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
