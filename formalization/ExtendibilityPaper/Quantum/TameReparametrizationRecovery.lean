import ExtendibilityPaper.Geometry.WorkingCollarReparametrization
import ExtendibilityPaper.Quantum.ImmersedSourceImageCoordinates
import ExtendibilityPaper.Quantum.TameRelativeStateFamily

/-! # Actual selected-state and recovery transport under source reparametrization

The smooth source map acts on the complete working collar and preserves its
selected exterior components. It therefore transports every positive witness
and every correlated visible state. Original-subset readouts commute with
the derived occurrence channels, without a quantum compatibility premise.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameReparametrization
open Geometry Geometry.TameParameterSpace WorkingCollar ImmersedConstraints TameStateFamily TameCoreReadout
universe u uA
variable {d:ℕ} [NeZero d]
variable {M M':Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
variable {N N':Type*} [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (Ambient (d-1)) N] [ChartedSpace (Ambient (d-1)) N']
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N']
variable [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M']
variable {b:SmoothBoundary d M N} {b':SmoothBoundary d M' N'} {R:ℝ}
variable {H:AmbientSpinSystem.{0,u} (Ambient d)}
variable (e:SmoothBoundaryReparametrization b' b) (p:Point b R)
  (a:ℝ) (ha:0≤a) (haR:a<R)

def workingEmbedding : SourceEmbedding (workingSource H (e.point p) a ha haR) (workingSource H p a ha haR) where
  map:=completionHomeomorph e a
  injective:=(completionHomeomorph e a).injective
  physical:=completedMap_completionHomeomorph e a p

def visibleToTarget : QChannel (VisibleBasis (H:=H) a ha haR (e.point p)) (VisibleBasis (H:=H) a ha haR p) :=
  (workingEmbedding e p a ha haR).toRegion _ _ (completionHomeomorph_image_visibleRegion e a)

def visibleFromTarget : QChannel (VisibleBasis (H:=H) a ha haR p) (VisibleBasis (H:=H) a ha haR (e.point p)) :=
  (workingEmbedding e p a ha haR).fromRegion _ _ (completionHomeomorph_image_visibleRegion e a)

/-- The same physical change of original source labels is used for all spectators. -/
def toTarget : QChannel (OriginalBasis (H:=H) (e.point p)) (OriginalBasis (H:=H) p) :=
  (toOriginal a ha haR p).comp ((visibleToTarget e p a ha haR).comp (fromOriginal a ha haR (e.point p)))

def fromTarget : QChannel (OriginalBasis (H:=H) p) (OriginalBasis (H:=H) (e.point p)) :=
  (toOriginal a ha haR (e.point p)).comp ((visibleFromTarget e p a ha haR).comp (fromOriginal a ha haR p))

theorem fromTarget_toTarget (A:Type*) [Fintype A] [DecidableEq A]
    (ρ:QState (A×OriginalBasis (H:=H) (e.point p))) :
    ((fromTarget e p a ha haR).ancilla A).mapState (((toTarget e p a ha haR).ancilla A).mapState ρ)=ρ := by
  simp only [fromTarget,toTarget,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  rw [show ((visibleFromTarget e p a ha haR).ancilla A).mapState
      (((visibleToTarget e p a ha haR).ancilla A).mapState
        (((fromOriginal a ha haR (e.point p)).ancilla A).mapState ρ)) =
      ((fromOriginal a ha haR (e.point p)).ancilla A).mapState ρ from
    (workingEmbedding e p a ha haR).fromRegion_toRegion _ _ _ A _]
  exact toOriginal_fromOriginal_ancilla a ha haR A (e.point p) ρ

theorem toTarget_fromTarget (A:Type*) [Fintype A] [DecidableEq A]
    (ρ:QState (A×OriginalBasis (H:=H) p)) :
    ((toTarget e p a ha haR).ancilla A).mapState (((fromTarget e p a ha haR).ancilla A).mapState ρ)=ρ := by
  simp only [fromTarget,toTarget,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  rw [show ((visibleToTarget e p a ha haR).ancilla A).mapState
      (((visibleFromTarget e p a ha haR).ancilla A).mapState
        (((fromOriginal a ha haR p).ancilla A).mapState ρ)) =
      ((fromOriginal a ha haR p).ancilla A).mapState ρ from
    (workingEmbedding e p a ha haR).toRegion_fromRegion _ _ _ A _]
  exact toOriginal_fromOriginal_ancilla a ha haR A p ρ

variable {U:Set (Ambient d)} (data:BallDataOn H U R) (K:Set N)
  {r:ℝ} (hr:0<r) (hrR:r≤R) (hw:2*r<a)

theorem stateSetWithAncilla_toTarget_iff (A:Type*) [Fintype A] [DecidableEq A]
    (ρ:QState (A×OriginalBasis (H:=H) (e.point p))) :
    ρ∈TameSelectedStateFamily.stateSetWithAncilla data a ha haR A (e.boundary ⁻¹' K) hr hrR hw (e.point p) ↔
      ((toTarget e p a ha haR).ancilla A).mapState ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hw p := by
  change ((fromOriginal a ha haR (e.point p)).ancilla A).mapState ρ ∈
    TameSelectedStateFamily.rawStateSetWithAncilla data a ha haR A (e.boundary ⁻¹' K) hr hrR hw (e.point p) ↔
    ((fromOriginal a ha haR p).ancilla A).mapState
      (((toTarget e p a ha haR).ancilla A).mapState ρ) ∈
        TameSelectedStateFamily.rawStateSetWithAncilla data a ha haR A K hr hrR hw p
  simp only [toTarget,QChannel.mapState_ancilla_comp,fromOriginal_toOriginal_ancilla]
  exact (workingEmbedding e p a ha haR).informationConvexWithAncilla_toRegion_iff
    (completionHomeomorph e a).isEmbedding data
    (completionHomeomorph_image_visibleRegion e a)
    (completionHomeomorph_image_selectedWitnessRegion e a K (2*r))
    (visibleRegion_subset_selectedWitnessRegion b' a (e.boundary ⁻¹' K) (2*r))
    (visibleRegion_subset_selectedWitnessRegion b a K (2*r)) hrR A _

theorem stateSetWithAncilla_fromTarget_iff (A:Type*) [Fintype A] [DecidableEq A]
    (ρ:QState (A×OriginalBasis (H:=H) p)) :
    ρ∈TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hw p ↔
      ((fromTarget e p a ha haR).ancilla A).mapState ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A (e.boundary ⁻¹' K) hr hrR hw (e.point p) := by
  have hh:=stateSetWithAncilla_toTarget_iff e p a ha haR data K hr hrR hw A
    (((fromTarget e p a ha haR).ancilla A).mapState ρ)
  rw [toTarget_fromTarget] at hh
  exact hh.symm

variable (C':Set M') (C:Set M) (hC:e.source '' C'=C)

include hC in
private theorem image_original : (workingEmbedding (H:=H) e p a ha haR).map '' (original b' a '' C')=original b a '' C := by
  rw [show (workingEmbedding (H:=H) e p a ha haR).map=completionHomeomorph e a from rfl,
    completionHomeomorph_image_original,hC]

/-- Exact original-subset coordinates, induced by the geometric source image. -/
def subsetToTarget : QChannel ((originalSource H (e.point p)).RegionBasis C') ((originalSource H p).RegionBasis C) :=
  ((originalEmbedding a ha haR p).fromTarget C).comp
    (((workingEmbedding e p a ha haR).toRegion _ _ (image_original e p a ha haR C' C hC)).comp
      ((originalEmbedding a ha haR (e.point p)).toTarget C'))

def subsetFromTarget : QChannel ((originalSource H p).RegionBasis C) ((originalSource H (e.point p)).RegionBasis C') :=
  ((originalEmbedding a ha haR (e.point p)).fromTarget C').comp
    (((workingEmbedding e p a ha haR).fromRegion _ _ (image_original e p a ha haR C' C hC)).comp
      ((originalEmbedding a ha haR p).toTarget C))

theorem subsetFromTarget_subsetToTarget (A:Type*) [Fintype A] [DecidableEq A]
    (ρ:QState (A×(originalSource H (e.point p)).RegionBasis C')) :
    ((subsetFromTarget e p a ha haR C' C hC).ancilla A).mapState
      (((subsetToTarget e p a ha haR C' C hC).ancilla A).mapState ρ)=ρ := by
  simp only [subsetFromTarget,subsetToTarget,QChannel.mapState_ancilla_comp]
  rw [SourceEmbedding.toTarget_fromTarget_ancilla_state,SourceEmbedding.fromRegion_toRegion,
    SourceEmbedding.fromTarget_toTarget_ancilla_state]

theorem readout_toTarget (A:Type*) [Fintype A] [DecidableEq A]
    (ρ:QState (A×OriginalBasis (H:=H) (e.point p))) :
    ((originalSubsetReadout p C).ancilla A).mapState (((toTarget e p a ha haR).ancilla A).mapState ρ)=
      ((subsetToTarget e p a ha haR C' C hC).ancilla A).mapState
        (((originalSubsetReadout (e.point p) C').ancilla A).mapState ρ) := by
  have h1 (σ:QState (A×VisibleBasis (H:=H) a ha haR p)) :
      ((originalSubsetReadout p C).ancilla A).mapState (((toOriginal a ha haR p).ancilla A).mapState σ)=
      (((originalEmbedding a ha haR p).fromTarget C).ancilla A).mapState
        ((((workingSource H p a ha haR).restriction (original_image_subset_visible a C)).ancilla A).mapState σ) := by
    apply QState.ext
    exact originalSubsetReadout_toOriginal_ancilla p a ha haR C A σ.val
  have h2 :
      ((((workingSource H (e.point p) a ha haR).restriction (original_image_subset_visible a C')).ancilla A).mapState
        (((fromOriginal a ha haR (e.point p)).ancilla A).mapState ρ))=
      (((originalEmbedding a ha haR (e.point p)).toTarget C').ancilla A).mapState
        (((originalSubsetReadout (e.point p) C').ancilla A).mapState ρ) := by
    apply QState.ext
    exact originalSubsetReadout_toTarget_ancilla (e.point p) a ha haR C' A ρ.val
  simp only [toTarget,subsetToTarget,QChannel.mapState_ancilla_comp]
  rw [h1]
  have hnat := (workingEmbedding (H:=H) e p a ha haR).restriction_toRegion
    (image_original e p a ha haR C' C hC) (completionHomeomorph_image_visibleRegion e a)
    (original_image_subset_visible a C') (original_image_subset_visible a C) A
    (((fromOriginal a ha haR (e.point p)).ancilla A).mapState ρ)
  exact congrArg (((originalEmbedding a ha haR p).fromTarget C).ancilla A).mapState
    (hnat.trans (congrArg
      (((workingEmbedding (H:=H) e p a ha haR).toRegion _ _
        (image_original e p a ha haR C' C hC)).ancilla A).mapState h2))

theorem readout_fromTarget (A:Type*) [Fintype A] [DecidableEq A]
    (ρ:QState (A×OriginalBasis (H:=H) p)) :
    ((originalSubsetReadout (e.point p) C').ancilla A).mapState (((fromTarget e p a ha haR).ancilla A).mapState ρ)=
      ((subsetFromTarget e p a ha haR C' C hC).ancilla A).mapState
        (((originalSubsetReadout p C).ancilla A).mapState ρ) := by
  have hh:=congrArg ((subsetFromTarget e p a ha haR C' C hC).ancilla A).mapState
    (readout_toTarget e p a ha haR C' C hC A (((fromTarget e p a ha haR).ancilla A).mapState ρ))
  rw [toTarget_fromTarget,subsetFromTarget_subsetToTarget] at hh
  exact hh.symm

include hC in
/-- A single actual recovery on the reparameterized source gives one actual
recovery on the original source, uniformly for all correlated spectators. -/
theorem exists_recovery
    (hrec:∃Φ:QChannel ((originalSource H (e.point p)).RegionBasis C') (OriginalBasis (H:=H) (e.point p)),
      ∀(A:Type uA) [Fintype A] [DecidableEq A],∀ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A (e.boundary ⁻¹' K) hr hrR hw (e.point p),
        (Φ.ancilla A).mapState (((originalSubsetReadout (e.point p) C').ancilla A).mapState ρ)=ρ) :
    ∃Φ:QChannel ((originalSource H p).RegionBasis C) (OriginalBasis (H:=H) p),
      ∀(A:Type uA) [Fintype A] [DecidableEq A],∀ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hw p,
        (Φ.ancilla A).mapState (((originalSubsetReadout p C).ancilla A).mapState ρ)=ρ := by
  obtain ⟨Φ,hΦ⟩:=hrec
  refine ⟨(toTarget e p a ha haR).comp (Φ.comp (subsetFromTarget e p a ha haR C' C hC)),?_⟩
  intro A _ _ ρ hρ
  rw [QChannel.mapState_ancilla_comp,QChannel.mapState_ancilla_comp,←readout_fromTarget]
  rw [hΦ A _ ((stateSetWithAncilla_fromTarget_iff e p a ha haR data K hr hrR hw A ρ).mp hρ)]
  exact toTarget_fromTarget e p a ha haR A ρ

open Geometry.TameRelative

variable {K':Set N'} (F:Reference b R K) (F':Reference b' R K')
  (q:Region F') (hq:q.val=e.point F.base) (hfixed:e.boundary ⁻¹' K=K')
  (hcollar:e.source '' (Region.collar F' q).region=F.collar.region)

include hq hfixed hcollar in
/-- Recovery in any reparameterized reference yields recovery in the original
reference's full closed-collar basis, using the same channel for every spectator. -/
theorem exists_reference_recovery
    (hrec:∃Φ:QChannel (TameRelativeStateFamily.FixedBasis H F') (OriginalBasis (H:=H) q.val),
      ∀(A:Type uA) [Fintype A] [DecidableEq A],∀ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K' hr hrR hw q.val,
        (Φ.ancilla A).mapState (((TameRelativeStateFamily.readout H F' q).ancilla A).mapState ρ)=ρ) :
    ∃Φ:QChannel (TameRelativeStateFamily.FixedBasis H F) (OriginalBasis (H:=H) F.base),
      ∀(A:Type uA) [Fintype A] [DecidableEq A],∀ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K hr hrR hw F.base,
        (Φ.ancilla A).mapState
          (((TameRelativeStateFamily.readout H F (Region.basePoint F)).ancilla A).mapState ρ)=ρ := by
  obtain ⟨Φ,hΦ⟩:=hrec
  have hraw : ∃Ψ:QChannel ((originalSource H q.val).RegionBasis (Region.collar F' q).region)
      (OriginalBasis (H:=H) q.val),
      ∀(A:Type uA) [Fintype A] [DecidableEq A],∀ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K' hr hrR hw q.val,
        (Ψ.ancilla A).mapState
          (((originalSubsetReadout q.val (Region.collar F' q).region).ancilla A).mapState ρ)=ρ := by
    refine ⟨Φ.comp (TameRelativeStateFamily.coordinates H F' q),?_⟩
    intro A _ _ ρ hρ
    exact hΦ A ρ hρ
  have hbc : (Region.collar F (Region.basePoint F)).region=F.collar.region := by
    exact congrArg (fun c:ClosedFixedNormalCollar F.base K=>c.region) (Subsingleton.elim _ _)
  have hraw' : ∃Ψ:QChannel ((originalSource H (e.point F.base)).RegionBasis (Region.collar F' q).region)
      (OriginalBasis (H:=H) (e.point F.base)),
      ∀(A:Type uA) [Fintype A] [DecidableEq A],∀ρ∈
        TameSelectedStateFamily.stateSetWithAncilla data a ha haR A (e.boundary ⁻¹' K) hr hrR hw (e.point F.base),
        (Ψ.ancilla A).mapState
          (((originalSubsetReadout (e.point F.base) (Region.collar F' q).region).ancilla A).mapState ρ)=ρ := by
    rw [hfixed]
    exact Eq.mp (congrArg (fun z:Point b' R=>
      ∃Ψ:QChannel ((originalSource H z).RegionBasis (Region.collar F' q).region)
        (OriginalBasis (H:=H) z),
        ∀(A:Type uA) [Fintype A] [DecidableEq A],∀ρ∈
          TameSelectedStateFamily.stateSetWithAncilla data a ha haR A K' hr hrR hw z,
          (Ψ.ancilla A).mapState
            (((originalSubsetReadout z (Region.collar F' q).region).ancilla A).mapState ρ)=ρ) hq) hraw
  obtain ⟨Ψ,hΨ⟩:=exists_recovery e F.base a ha haR data K hr hrR hw
    (Region.collar F' q).region (Region.collar F (Region.basePoint F)).region
    (hcollar.trans hbc.symm) hraw'
  refine ⟨Ψ.comp (QChannel.reindex (TameRelativeStateFamily.basisEquiv H F (Region.basePoint F)).symm),?_⟩
  intro A _ _ ρ hρ
  simp only [TameRelativeStateFamily.readout,TameRelativeStateFamily.coordinates,
    QChannel.mapState_ancilla_comp,QChannel.reindex_ancilla_symm_mapState]
  exact hΨ A ρ hρ

end ExtendibilityPaper.TameReparametrization

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameReparametrization.workingEmbedding,
      ``ExtendibilityPaper.TameReparametrization.visibleToTarget,
      ``ExtendibilityPaper.TameReparametrization.visibleFromTarget,
      ``ExtendibilityPaper.TameReparametrization.toTarget,
      ``ExtendibilityPaper.TameReparametrization.fromTarget,
      ``ExtendibilityPaper.TameReparametrization.fromTarget_toTarget,
      ``ExtendibilityPaper.TameReparametrization.toTarget_fromTarget,
      ``ExtendibilityPaper.TameReparametrization.stateSetWithAncilla_toTarget_iff,
      ``ExtendibilityPaper.TameReparametrization.stateSetWithAncilla_fromTarget_iff,
      ``ExtendibilityPaper.TameReparametrization.subsetToTarget,
      ``ExtendibilityPaper.TameReparametrization.subsetFromTarget,
      ``ExtendibilityPaper.TameReparametrization.subsetFromTarget_subsetToTarget,
      ``ExtendibilityPaper.TameReparametrization.readout_toTarget,
      ``ExtendibilityPaper.TameReparametrization.readout_fromTarget,
      ``ExtendibilityPaper.TameReparametrization.exists_recovery,
      ``ExtendibilityPaper.TameReparametrization.exists_reference_recovery] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
