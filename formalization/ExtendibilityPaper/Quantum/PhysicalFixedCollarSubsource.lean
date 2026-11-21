import ExtendibilityPaper.Quantum.PhysicalFixedCollar
import ExtendibilityPaper.Quantum.SelectedSubsourceReadout

/-!
# Physical fixed-collar readout through an arbitrary subsource

An embedded completed subsource selects actual host occurrences of its closed
fixed collar. Those occurrences have injective physical labels because the
reference collar itself is physically embedded. Their canonical label
coordinates turn the selected subsource's fixed readout into the literal
host restriction, on every operator and with every spectator.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.PhysicalFixedCollarSubsource
open Geometry Geometry.TameParameterSpace Geometry.TameRelative WorkingCollar
open TameStateFamily TameCoreReadout ImmersedConstraints FiniteSystem
universe u v w z uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ} {fixed : Set N}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type z} [TopologicalSpace P] [CompactSpace P] {t : Source H P}
variable (F : Reference b R fixed) (p : Region F)
variable {a : ℝ} {ha : 0≤a} {haR : a<R}
variable (e : SourceEmbedding (workingSource H p.val a ha haR) t)

/-- The full closed collar in the host's source coordinates. -/
def hostCollar : Set P := e.map '' (original b a '' (Region.collar F p).region)

include H in
/-- Original source collar coordinates cannot identify distinct physical
points because the reference's actual closed collar is embedded. -/
theorem original_collar_injOn : InjOn p.val.f.map (Region.collar F p).region := by
  intro x hx y hy hxy
  have he := PhysicalFixedCollar.physical_injOn H F
    (Region.toReference F p ⟨x,hx⟩).property (Region.toReference F p ⟨y,hy⟩).property
    ((Region.toReference_physical F p ⟨x,hx⟩).trans
      (hxy.trans (Region.toReference_physical F p ⟨y,hy⟩).symm))
  exact congrArg Subtype.val ((Region.toReference F p).injective (Subtype.ext he))

omit [CompactSpace P] in
/-- Host physical injectivity is derived only on these actual collar
occurrences. The rest of the host or subsource may overlap physically. -/
theorem hostCollar_injOn : InjOn t.map (hostCollar F p e) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ hxy
  have he : p.val.f.map x = p.val.f.map y := by
    simpa only [e.physical,show (workingSource H p.val a ha haR).map = p.val.completedMap a from rfl,
      p.val.completedMap_original] using hxy
  have hh := original_collar_injOn (H:=H) F p hx hy he
  subst y
  rfl

omit [CompactSpace P] in
/-- The physical image contains exactly the common complete closed collar. -/
theorem image_hostCollar : t.map '' hostCollar F p e = PhysicalFixedCollar.physicalRegion F := by
  calc
    _ = p.val.f.map '' (Region.collar F p).region := by
      unfold hostCollar
      rw [image_image,image_image]
      congr 1
      funext x
      exact (e.physical _).trans (p.val.completedMap_original a x)
    _ = _ := PhysicalFixedCollar.image_collar F p

/-- Only literal physical site labels are changed; the selected source
occurrences are retained until this injective collar identification. -/
def hostOccurrenceEquiv : t.regionSites (hostCollar F p e) ≃
    H.regionSites (PhysicalFixedCollar.physicalRegion F) (PhysicalFixedCollar.physicalRegion_bounded F) where
  toFun i := ⟨i.val.val.1,(H.mem_regionSites _ _ _).mpr (by
    rw [← image_hostCollar F p e]
    exact ⟨i.val.val.2,(t.mem_regionSites _ _).mp i.property,i.val.property⟩)⟩
  invFun i :=
    let hi : H.position i.val ∈ t.map '' hostCollar F p e :=
      (image_hostCollar F p e).symm ▸ (H.mem_regionSites _ _ _).mp i.property
    ⟨⟨(i.val,hi.choose),hi.choose_spec.2⟩,(t.mem_regionSites _ _).mpr hi.choose_spec.1⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hi : H.position i.val.val.1 ∈ t.map '' hostCollar F p e :=
        ⟨i.val.val.2,(t.mem_regionSites _ _).mp i.property,i.val.property⟩
      exact hostCollar_injOn F p e hi.choose_spec.1 ((t.mem_regionSites _ _).mp i.property)
        (hi.choose_spec.2.trans i.val.property.symm)
  right_inv i := by apply Subtype.ext; rfl

@[simp] theorem hostOccurrenceEquiv_label (i : t.regionSites (hostCollar F p e)) :
    (hostOccurrenceEquiv F p e i).val = i.val.val.1 := rfl

/-- Canonical physical coordinates of the actual host collar factors. -/
def hostBasisEquiv : t.RegionBasis (hostCollar F p e) ≃ PhysicalFixedCollar.PhysicalBasis H F :=
  Equiv.piCongrLeft' (fun i : t.regionSites (hostCollar F p e) => t.localBasis i.val)
    (hostOccurrenceEquiv F p e)

theorem hostBasisEquiv_symm_apply (ψ : PhysicalFixedCollar.PhysicalBasis H F)
    (i : t.regionSites (hostCollar F p e)) :
    (hostBasisEquiv F p e).symm ψ i = ψ (hostOccurrenceEquiv F p e i) := by
  have hh := congrFun ((hostBasisEquiv F p e).apply_symm_apply ψ) (hostOccurrenceEquiv F p e i)
  have happ (φ : t.RegionBasis (hostCollar F p e)) :
      hostBasisEquiv F p e φ (hostOccurrenceEquiv F p e i) = φ i := by
    change φ ((hostOccurrenceEquiv F p e).symm (hostOccurrenceEquiv F p e i)) = φ i
    exact eq_of_heq (congr_arg_heq φ ((hostOccurrenceEquiv F p e).symm_apply_apply i))
  rw [happ] at hh
  exact hh

def hostCoordinates : QChannel (t.RegionBasis (hostCollar F p e))
    (PhysicalFixedCollar.PhysicalBasis H F) := QChannel.reindex (hostBasisEquiv F p e)

/-- The explicit source and reference coordinate changes are exactly the
canonical physical-label bijection of the host collar. -/
theorem coordinates_eq :
    (e.basisEquiv (original b a '' (Region.collar F p).region)).symm.trans
      (((originalEmbedding (H:=H) a ha haR p.val).basisEquiv (Region.collar F p).region).symm.trans
        ((TameRelativeStateFamily.basisEquiv H F p).trans (PhysicalFixedCollar.basisEquiv H F))) =
      hostBasisEquiv F p e := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  obtain ⟨j,rfl⟩ := (e.occurrenceEquiv (original b a '' (Region.collar F p).region)).surjective i
  obtain ⟨k,rfl⟩ := ((originalEmbedding (H:=H) a ha haR p.val).occurrenceEquiv
    (Region.collar F p).region).surjective j
  change e.basisEquiv (original b a '' (Region.collar F p).region)
    ((originalEmbedding (H:=H) a ha haR p.val).basisEquiv (Region.collar F p).region
      ((TameRelativeStateFamily.basisEquiv H F p).symm ((PhysicalFixedCollar.basisEquiv H F).symm ψ)))
    (e.occurrenceEquiv (original b a '' (Region.collar F p).region)
      ((originalEmbedding (H:=H) a ha haR p.val).occurrenceEquiv (Region.collar F p).region k)) = _
  rw [e.basisEquiv_apply_occurrenceEquiv,SourceEmbedding.basisEquiv_apply_occurrenceEquiv,
    TameRelativeStateFamily.basisEquiv_symm_apply]
  change (FiniteEmbeddedWitness.basisEquiv (originalSource H F.base)
    (PhysicalFixedCollar.physical_injOn H F) (PhysicalFixedCollar.physicalRegion_bounded F)).symm ψ
      (TameRelativeStateFamily.occurrenceEquiv H F p k) = _
  rw [FiniteEmbeddedWitness.basisEquiv_symm_apply]
  exact (hostBasisEquiv_symm_apply F p e ψ
    (e.occurrenceEquiv (original b a '' (Region.collar F p).region)
      ((originalEmbedding (H:=H) a ha haR p.val).occurrenceEquiv (Region.collar F p).region k))).symm

/-- This comparison holds for every operator on the actual host collar,
independently of consistency, local data, or witness extensions. -/
theorem coordinates_operator (X : Operator (t.RegionBasis (hostCollar F p e))) :
    (PhysicalFixedCollar.toPhysical H F).toLinearMap
      ((TameRelativeStateFamily.coordinates H F p).toLinearMap
        (((originalEmbedding (H:=H) a ha haR p.val).fromTarget (Region.collar F p).region).toLinearMap
          ((e.fromTarget (original b a '' (Region.collar F p).region)).toLinearMap X))) =
      (hostCoordinates F p e).toLinearMap X := by
  change (QChannel.reindex
    ((e.basisEquiv (original b a '' (Region.collar F p).region)).symm.trans
      (((originalEmbedding (H:=H) a ha haR p.val).basisEquiv (Region.collar F p).region).symm.trans
        ((TameRelativeStateFamily.basisEquiv H F p).trans (PhysicalFixedCollar.basisEquiv H F))))).toLinearMap X = _
  rw [coordinates_eq]
  rfl

omit [CompactSpace P] in
/-- Actual source containment of the whole collar follows from containment
of the subsource's visible region. -/
theorem hostCollar_subset {V : Set P} (hV : e.map '' visibleRegion b a ⊆ V) :
    hostCollar F p e ⊆ V :=
  (image_mono (original_image_subset_visible a (Region.collar F p).region)).trans hV

/-- The physical fixed-collar readout of the selected subsource channel is
literal host restriction followed by canonical physical-label coordinates. -/
theorem readout_channel {V : Set P} (hV : e.map '' visibleRegion b a ⊆ V)
    (X : Operator (t.RegionBasis V)) :
    (PhysicalFixedCollar.toPhysical H F).toLinearMap
      ((TameRelativeStateFamily.readout H F p).toLinearMap
        ((SelectedSubsourceReadout.channel e hV).toLinearMap X)) =
      (hostCoordinates F p e).toLinearMap
        ((t.restriction (hostCollar_subset F p e hV)).toLinearMap X) := by
  have he : (originalSubsetReadout p.val (Region.collar F p).region).toLinearMap
      ((SelectedSubsourceReadout.channel e hV).toLinearMap X) =
      ((originalEmbedding (H:=H) a ha haR p.val).fromTarget (Region.collar F p).region).toLinearMap
        ((e.pullback (hostCollar_subset F p e hV)).toLinearMap X) := by
    change (originalSubsetReadout p.val (Region.collar F p).region).toLinearMap
      ((toOriginal a ha haR p.val).toLinearMap ((e.pullback hV).toLinearMap X)) = _
    rw [originalSubsetReadout_toOriginal]
    exact congrArg ((originalEmbedding (H:=H) a ha haR p.val).fromTarget (Region.collar F p).region).toLinearMap
      (e.restriction_pullback (original_image_subset_visible a (Region.collar F p).region) hV X)
  change (PhysicalFixedCollar.toPhysical H F).toLinearMap
    ((TameRelativeStateFamily.coordinates H F p).toLinearMap
      ((originalSubsetReadout p.val (Region.collar F p).region).toLinearMap
        ((SelectedSubsourceReadout.channel e hV).toLinearMap X))) = _
  rw [he]
  exact coordinates_operator F p e
    ((t.restriction (hostCollar_subset F p e hV)).toLinearMap X)

/-- The exact same physical readout identity holds for all spectator blocks. -/
theorem readout_channel_ancilla {V : Set P} (hV : e.map '' visibleRegion b a ⊆ V)
    (A : Type uA) [Fintype A] [DecidableEq A] (X : Operator (A × t.RegionBasis V)) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).toLinearMap
      (((TameRelativeStateFamily.readout H F p).ancilla A).toLinearMap
        (((SelectedSubsourceReadout.channel e hV).ancilla A).toLinearMap X)) =
      ((hostCoordinates F p e).ancilla A).toLinearMap
        (((t.restriction (hostCollar_subset F p e hV)).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (readout_channel F p e hV (Matrix.bipartiteBlock X i j)) x) y

/-- Full joint physical collar density is literal restriction of the actual
host joint state. No separate-marginal replacement is used. -/
theorem readout_channel_ancilla_state {V : Set P} (hV : e.map '' visibleRegion b a ⊆ V)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis V)) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState
      (((TameRelativeStateFamily.readout H F p).ancilla A).mapState
        (((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ)) =
      ((hostCoordinates F p e).ancilla A).mapState
        (((t.restriction (hostCollar_subset F p e hV)).ancilla A).mapState ρ) := by
  apply QState.ext
  exact readout_channel_ancilla F p e hV A ρ.val

/-- Naming the actual collar image K changes only its set presentation. -/
def hostCoordinatesOn {K : Set P} (hK : hostCollar F p e = K) :
    QChannel (t.RegionBasis K) (PhysicalFixedCollar.PhysicalBasis H F) :=
  hK ▸ hostCoordinates F p e

omit [CompactSpace P] in
theorem injOn_of_image_eq {K : Set P} (hK : hostCollar F p e = K) : InjOn t.map K :=
  hK ▸ hostCollar_injOn F p e

omit [CompactSpace P] in
theorem image_of_image_eq {K : Set P} (hK : hostCollar F p e = K) :
    t.map '' K = PhysicalFixedCollar.physicalRegion F := hK ▸ image_hostCollar F p e

omit [CompactSpace P] in
theorem subset_of_image_eq {K V : Set P} (hK : hostCollar F p e = K)
    (hV : e.map '' visibleRegion b a ⊆ V) : K⊆V := hK ▸ hostCollar_subset F p e hV

/-- Exact actual-source image equality identifies the common collar readout
on all operators, even when the host has other sheets at the same positions. -/
theorem readout_channel_of_image_eq {K V : Set P} (hK : hostCollar F p e = K)
    (hV : e.map '' visibleRegion b a ⊆ V) (X : Operator (t.RegionBasis V)) :
    (PhysicalFixedCollar.toPhysical H F).toLinearMap
      ((TameRelativeStateFamily.readout H F p).toLinearMap
        ((SelectedSubsourceReadout.channel e hV).toLinearMap X)) =
      (hostCoordinatesOn F p e hK).toLinearMap
        ((t.restriction (subset_of_image_eq F p e hK hV)).toLinearMap X) := by
  subst K
  exact readout_channel F p e hV X

/-- The named actual common collar preserves the full spectator density. -/
theorem readout_channel_of_image_eq_ancilla_state {K V : Set P}
    (hK : hostCollar F p e = K) (hV : e.map '' visibleRegion b a ⊆ V)
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × t.RegionBasis V)) :
    ((PhysicalFixedCollar.toPhysical H F).ancilla A).mapState
      (((TameRelativeStateFamily.readout H F p).ancilla A).mapState
        (((SelectedSubsourceReadout.channel e hV).ancilla A).mapState ρ)) =
      ((hostCoordinatesOn F p e hK).ancilla A).mapState
        (((t.restriction (subset_of_image_eq F p e hK hV)).ancilla A).mapState ρ) := by
  subst K
  exact readout_channel_ancilla_state F p e hV A ρ

end ExtendibilityPaper.PhysicalFixedCollarSubsource

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.PhysicalFixedCollarSubsource.original_collar_injOn,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.hostCollar_injOn,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.image_hostCollar,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.hostOccurrenceEquiv,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.coordinates_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.coordinates_operator,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_ancilla,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_ancilla_state,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.injOn_of_image_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.image_of_image_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_of_image_eq,
      ``ExtendibilityPaper.PhysicalFixedCollarSubsource.readout_channel_of_image_eq_ancilla_state] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
