import ExtendibilityPaper.Quantum.SelectedSubsourceReadout
import ExtendibilityPaper.Quantum.TameCoreReadout

/-!
# Original-source inclusions from selected working-source readouts

Visible containment alone restricts a working-source embedding to an actual
inclusion of the original sources. Its literal occurrence readout is exactly
the selected subsource channel on original-coordinate states. Unused exterior
completion points are never required to lie in the original host.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Matrix Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SelectedOriginalSubsource
open Geometry Geometry.TameParameterSpace WorkingCollar
open TameStateFamily TameCoreReadout ImmersedConstraints FiniteSystem

private theorem cast_basisEquiv_symm_apply {α β : Type*} (A : α → Type*) (B : β → Type*)
    {s s' : Finset α} {t t' : Finset β} (hs : s = s') (ht : t = t')
    (e : Basis A s ≃ Basis B t) (ψ : Basis B t') (i : s') :
    (cast (by rw [hs,ht]) e : Basis A s' ≃ Basis B t').symm ψ i =
      e.symm (fun j => ψ ⟨j.val,ht ▸ j.property⟩) ⟨i.val,hs.symm ▸ i.property⟩ := by
  cases hs
  cases ht
  rfl

private theorem source_originalBasisEquiv_symm_apply
    {E : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Q] [CompactSpace Q] {s : Source H P} {t : Source H Q}
    (f : SourceEmbedding s t) (ψ : t.RegionBasis (range f.map)) (i : s.Occurrence) :
    f.originalBasisEquiv.symm ψ i =
      ψ ⟨f.occurrenceMap i,(t.mem_regionSites _ _).mpr ⟨i.val.2,rfl⟩⟩ := by
  exact (cast_basisEquiv_symm_apply _ _ s.regionSites_univ
    (congrArg t.regionSites image_univ) (f.basisEquiv univ)
    ψ ⟨i,s.mem_allSites i⟩).trans (f.basisEquiv_symm_apply _ _ _)

private theorem cast_region_equiv_symm
    {E : Type*} [MetricSpace E] {H : AmbientSpinSystem E}
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)
    {V W : Set P} (h : V=W) {D : Type*} (f : D ≃ s.RegionBasis V)
    (ψ : s.RegionBasis W) :
    (h ▸ f).symm ψ = f.symm (fun i => ψ ⟨i.val,(congrArg s.regionSites h) ▸ i.property⟩) := by
  cases h
  rfl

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

/-- The original host coordinate is the first coordinate of its working
completion; no choice or physical inverse is used. -/
def originalMap (x : M) : M' := (e.map (original b a x)).val.1

include hvisible in
/-- Visible containment is exactly what identifies the image with the
original copy, before any quantum state is supplied. -/
theorem original_originalMap (x : M) :
    original b' c (originalMap e x) = e.map (original b a x) := by
  have hz := (mem_visibleRegion b' c _).mp (hvisible ⟨original b a x,⟨x,rfl⟩,rfl⟩)
  apply Subtype.ext
  exact Prod.ext rfl hz.symm

/-- An actual original-source inclusion, preserving every occurrence and
its physical label even if the immersions overlap elsewhere. -/
def embedding : SourceEmbedding (originalSource H p) (originalSource H q) where
  map := originalMap e
  injective := by
    intro x y hxy
    apply original_injective b a
    apply e.injective
    exact (original_originalMap e hvisible x).symm.trans
      ((congrArg (original b' c) hxy).trans (original_originalMap e hvisible y))
  physical := by
    intro x
    change q.f.map (originalMap e x) = p.f.map x
    calc
      _ = q.completedMap c (original b' c (originalMap e x)) := (q.completedMap_original c _).symm
      _ = q.completedMap c (e.map (original b a x)) := congrArg _ (original_originalMap e hvisible x)
      _ = p.completedMap a (original b a x) := e.physical _
      _ = _ := p.completedMap_original a x

/-- The whole original subsource image is the exact visible image selected
by the working-source embedding. -/
theorem original_image_range :
    original b' c '' range (embedding e hvisible).map = e.map '' visibleRegion b a := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨original b a x,⟨x,rfl⟩,(original_originalMap e hvisible x).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨originalMap e x,⟨x,rfl⟩,original_originalMap e hvisible x⟩

/-- The original tensor product uses the original source's designated finite
instances; the map is its literal occurrence-coordinate equivalence. -/
def originalCoordinates : OriginalBasis (H:=H) p ≃
    (originalSource H q).RegionBasis (range (embedding e hvisible).map) :=
  (embedding e hvisible).originalBasisEquiv

/-- Coordinates of the same selected occurrence factors in the completion. -/
def imageCoordinates : (originalSource H q).RegionBasis (range (embedding e hvisible).map) ≃
    (workingSource H q c hc hcR).RegionBasis (e.map '' visibleRegion b a) :=
  originalSubsetEquiv q c hc hcR (range (embedding e hvisible).map) (original_image_range e hvisible)

/-- The two actual occurrence routes induce the same dependent tensor map. -/
theorem imageCoordinates_compatible :
    (originalBasisEquiv (H:=H) a ha haR p).trans (e.basisEquiv (visibleRegion b a)) =
      (originalCoordinates e hvisible).trans (imageCoordinates e hvisible) := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  change (originalBasisEquiv a ha haR p).symm ((e.basisEquiv (visibleRegion b a)).symm ψ) i =
    (embedding e hvisible).originalBasisEquiv.symm ((imageCoordinates e hvisible).symm ψ) i
  rw [originalBasisEquiv_symm_apply,e.basisEquiv_symm_apply,source_originalBasisEquiv_symm_apply]
  unfold imageCoordinates originalSubsetEquiv
  rw [cast_region_equiv_symm]
  erw [SourceEmbedding.basisEquiv_symm_apply]
  apply eq_of_heq
  apply congr_arg_heq ψ
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact (original_originalMap e hvisible i.val.2).symm

/-- Literal original-host restriction followed by the original subsource's
own occurrence coordinates. This physical channel is independent of states. -/
def channel : QChannel (OriginalBasis (H:=H) q) (OriginalBasis (H:=H) p) :=
  (QChannel.reindex (originalCoordinates e hvisible).symm).comp
    (originalSubsetReadout q (range (embedding e hvisible).map))

/-- Restriction through the working completions gives precisely the actual
original-source readout, on every operator. -/
theorem selected_channel_fromOriginal (X : Operator (OriginalBasis (H:=H) q)) :
    (SelectedSubsourceReadout.channel e hvisible).toLinearMap
      ((fromOriginal c hc hcR q).toLinearMap X) = (channel e hvisible).toLinearMap X := by
  have hread := originalSubsetEquiv_readout q c hc hcR
    (range (embedding e hvisible).map) (original_image_range e hvisible) hvisible X
  change (toOriginal a ha haR p).toLinearMap ((e.fromTarget (visibleRegion b a)).toLinearMap
    (((workingSource H q c hc hcR).restriction hvisible).toLinearMap
      ((fromOriginal c hc hcR q).toLinearMap X))) = _
  rw [← hread]
  have he := congrArg (fun f => (QChannel.reindex f.symm).toLinearMap
    ((QChannel.reindex (imageCoordinates e hvisible)).toLinearMap
      ((originalSubsetReadout q (range (embedding e hvisible).map)).toLinearMap X)))
    (imageCoordinates_compatible e hvisible)
  exact he.trans (congrArg (QChannel.reindex (originalCoordinates e hvisible).symm).toLinearMap
    (reindex_inverse_apply (imageCoordinates e hvisible).symm
      ((originalSubsetReadout q (range (embedding e hvisible).map)).toLinearMap X)))

/-- The same channel identity retains every correlated spectator. -/
theorem selected_channel_fromOriginal_ancilla
    (A : Type*) [Fintype A] [DecidableEq A] (X : Operator (A × OriginalBasis (H:=H) q)) :
    ((SelectedSubsourceReadout.channel e hvisible).ancilla A).toLinearMap
      (((fromOriginal c hc hcR q).ancilla A).toLinearMap X) =
      ((channel e hvisible).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (selected_channel_fromOriginal e hvisible (bipartiteBlock X i j)) x) y

theorem selected_channel_fromOriginal_ancilla_state
    (A : Type*) [Fintype A] [DecidableEq A] (ρ : QState (A × OriginalBasis (H:=H) q)) :
    ((SelectedSubsourceReadout.channel e hvisible).ancilla A).mapState
      (((fromOriginal c hc hcR q).ancilla A).mapState ρ) =
      ((channel e hvisible).ancilla A).mapState ρ :=
  QState.ext (selected_channel_fromOriginal_ancilla e hvisible A ρ.val)

end ExtendibilityPaper.SelectedOriginalSubsource

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SelectedOriginalSubsource.original_originalMap,
      ``ExtendibilityPaper.SelectedOriginalSubsource.embedding,
      ``ExtendibilityPaper.SelectedOriginalSubsource.original_image_range,
      ``ExtendibilityPaper.SelectedOriginalSubsource.imageCoordinates_compatible,
      ``ExtendibilityPaper.SelectedOriginalSubsource.channel,
      ``ExtendibilityPaper.SelectedOriginalSubsource.selected_channel_fromOriginal,
      ``ExtendibilityPaper.SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla,
      ``ExtendibilityPaper.SelectedOriginalSubsource.selected_channel_fromOriginal_ancilla_state] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
