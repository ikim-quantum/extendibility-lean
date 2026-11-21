import ExtendibilityPaper.Quantum.DoubledOccurrenceReadout
import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.Quantum.ImmersedSourcePullback

/-!
# Actual doubled-copy readouts through an embedded subsource

Only geometric source-map agreement is supplied. The equality of quantum
readouts follows from the literal occurrence bijections and naturality of
finite partial trace, retaining every external correlation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
open Set Matrix

namespace ExtendibilityPaper.DoubledSubsourceReadout
open FiniteSystem ImmersedConstraints DoubledOccurrenceReadout

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable (H : AmbientSpinSystem.{u,v} E) {U V G : Set E}
variable [CompactSpace U] [CompactSpace V]
variable (hG : IsClosed G) (hne : G.Nonempty) (hGU : G ⊆ U) (hGV : G ⊆ V)
variable (hrel : IsOpen ((Subtype.val : ↥(U ∩ V) → E) ⁻¹' G))
local instance doubledCompact : CompactSpace (Geometry.DoubledCompactSource.Source U V G) :=
  Geometry.DoubledCompactSource.compactSpace_source
    (isCompact_iff_compactSpace.mpr inferInstance) (isCompact_iff_compactSpace.mpr inferInstance)
local notation "t" => source H hG hne hGU hGV hrel
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) (e : SourceEmbedding s (source H hG hne hGU hGV hrel))
variable {W : Set P} (hinj : InjOn s.map W) (hb : Bornology.IsBounded (s.map '' W))

/-- Pull a full doubled density onto the selected subsource region by its
actual finite occurrence coordinates. -/
def pullFull : QChannel (t).FullBasis (s.RegionBasis W) :=
  (e.fromTarget W).comp ((t).readout (e.map '' W))

omit [ProperSpace E] in
/-- This is the same pullback as the existing source API on every admitted
host; the outer restriction is a genuine partial trace. -/
theorem pullback_readout {Z : Set (Geometry.DoubledCompactSource.Source U V G)}
    (hWZ : e.map '' W ⊆ Z) (X : Operator (t).FullBasis) :
    (e.pullback hWZ).toLinearMap (((t).readout Z).toLinearMap X) =
      (pullFull H hG hne hGU hGV hrel s e (W:=W)).toLinearMap X := by
  change (e.fromTarget W).toLinearMap
    (((t).restriction hWZ).toLinearMap (((t).readout Z).toLinearMap X)) = _
  exact congrArg (e.fromTarget W).toLinearMap
    (restriction_comp (H:=(t).localBasis) ((t).regionSites_subset_all Z)
      ((t).regionSites_mono hWZ) X)

omit [ProperSpace E] in
theorem pullback_readout_ancilla {Z : Set (Geometry.DoubledCompactSource.Source U V G)}
    (hWZ : e.map '' W ⊆ Z) (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (t).FullBasis)) :
    ((e.pullback hWZ).ancilla A).toLinearMap ((((t).readout Z).ancilla A).toLinearMap X) =
      ((pullFull H hG hne hGU hGV hrel s e (W:=W)).ancilla A).toLinearMap X := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (pullback_readout H hG hne hGU hGV hrel s e hWZ
    (bipartiteBlock X a b)) x) y

/-- Physical coordinates of the entire selected image. The inverse source
embedding is used before reading physical labels, so sheet multiplicity is preserved. -/
def hostOccurrenceEquiv : (t).regionSites (e.map '' W) ≃ H.regionSites (s.map '' W) hb :=
  (e.occurrenceEquiv W).symm.trans (FiniteEmbeddedWitness.occurrenceEquiv s hinj hb)

@[simp] theorem hostOccurrenceEquiv_label (i : (t).regionSites (e.map '' W)) :
    (hostOccurrenceEquiv H hG hne hGU hGV hrel s e hinj hb i).val = i.val.val.1 := rfl

def hostBasisEquiv : (t).RegionBasis (e.map '' W) ≃ H.RegionBasis (s.map '' W) hb :=
  relabelBasis (hostOccurrenceEquiv H hG hne hGU hGV hrel s e hinj hb) (fun _ => Equiv.refl _)

theorem hostBasisEquiv_eq : hostBasisEquiv H hG hne hGU hGV hrel s e hinj hb =
    (e.basisEquiv W).symm.trans (FiniteEmbeddedWitness.basisEquiv s hinj hb) := by
  apply Equiv.ext
  intro ψ
  funext i
  change _ = (e.basisEquiv W).symm ψ ((FiniteEmbeddedWitness.occurrenceEquiv s hinj hb).symm i)
  rw [e.basisEquiv_symm_apply]
  rfl

variable {T : Set E} (j : T → Geometry.DoubledCompactSource.Source U V G)
variable (hj : ∀ x, Geometry.DoubledCompactSource.physical U V G (j x) = x.val)
variable (L : Finset H.Site) (hL : ∀ i ∈ L, H.position i ∈ s.map '' W)
variable (hT : ∀ i ∈ L, H.position i ∈ T)
variable (hmap : ∀ (i : L) (x : P), x ∈ W → s.map x = H.position i.val →
  e.map x = j ⟨H.position i.val,hT i.val i.property⟩)

include hj hL hT hmap in
omit [ProperSpace E] [CompactSpace P] in
/-- Every selected copy occurrence is present in the actual embedded image. -/
theorem copySites_subset_image : copySites H hG hne hGU hGV hrel j L ⊆
    (t).regionSites (e.map '' W) := by
  intro i hi
  have hiL := ((mem_copySites H hG hne hGU hGV hrel j L i).mp hi).2
  obtain ⟨x,hx,hphys⟩ := hL i.val.1 hiL
  have hcopy := congrArg (fun k => k.val.val.2)
    ((copyOccurrenceEquiv H hG hne hGU hGV hrel j hj L hT).symm_apply_apply ⟨i,hi⟩)
  apply ((t).mem_regionSites _ _).mpr
  exact ⟨x,hx,(hmap ⟨i.val.1,hiL⟩ x hx hphys).trans hcopy⟩

include hT hmap in
/-- Within the embedded image, selected source factors correspond precisely
to the selected physical labels. -/
theorem selected_mem_iff (i : (t).regionSites (e.map '' W)) :
    i.val ∈ copySites H hG hne hGU hGV hrel j L ↔
      (hostOccurrenceEquiv H hG hne hGU hGV hrel s e hinj hb i).val ∈ L := by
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
      (hostOccurrenceEquiv H hG hne hGU hGV hrel s e hinj hb)
      (fun _ => Equiv.refl _) (copySites_subset_image H hG hne hGU hGV hrel s e j hj L hL hT hmap)
      (labels_subset H s hb L hL)
      (selected_mem_iff H hG hne hGU hGV hrel s e hinj hb j L hT hmap) =
    copyBasisEquiv H hG hne hGU hGV hrel j hj L hT := by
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
    (QChannel.reindex (hostBasisEquiv H hG hne hGU hGV hrel s e hinj hb)).toLinearMap X =
      (FiniteEmbeddedWitness.toPhysical s hinj hb).toLinearMap ((e.fromTarget W).toLinearMap X) := by
  rw [hostBasisEquiv_eq]
  ext i k
  rfl

include hmap in
/-- Geometric copy-map agreement implies the actual quantum readout identity
on every operator; no quantum commutation or readout equation is assumed. -/
theorem copyReadout_pullFull (X : Operator (t).FullBasis) :
    (copyReadout H hG hne hGU hGV hrel j hj L hT).toLinearMap X =
      (physicalReadout H s hinj hb L hL).toLinearMap
        ((pullFull H hG hne hGU hGV hrel s e (W:=W)).toLinearMap X) := by
  have hcopy := copySites_subset_image H hG hne hGU hGV hrel s e j hj L hL hT hmap
  have hlabels := labels_subset H s hb L hL
  have hh := restriction_relabel (H:=(t).localBasis) (H':=H.siteBasis)
    (hostOccurrenceEquiv H hG hne hGU hGV hrel s e hinj hb) (fun _ => Equiv.refl _)
    hcopy hlabels (selected_mem_iff H hG hne hGU hGV hrel s e hinj hb j L hT hmap)
    (((t).readout (e.map '' W)).toLinearMap X)
  rw [selectedBasisEquiv_eq H hG hne hGU hGV hrel s e hinj hb j hj L hL hT hmap] at hh
  have hc := congrArg (copyToPhysical H hG hne hGU hGV hrel j hj L hT).toLinearMap
    (restriction_comp (H:=(t).localBasis) ((t).regionSites_subset_all (e.map '' W)) hcopy X)
  have he := congrArg (restriction (H:=H.siteBasis) hlabels).toLinearMap
    (host_toPhysical H hG hne hGU hGV hrel s e hinj hb
      (((t).readout (e.map '' W)).toLinearMap X))
  exact hc.symm.trans (hh.symm.trans he)

include hmap in
/-- The same physical identity retains arbitrary external correlations. -/
theorem copyReadout_pullFull_ancilla (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × (t).FullBasis)) :
    ((copyReadout H hG hne hGU hGV hrel j hj L hT).ancilla A).toLinearMap X =
      ((physicalReadout H s hinj hb L hL).ancilla A).toLinearMap
        (((pullFull H hG hne hGU hGV hrel s e (W:=W)).ancilla A).toLinearMap X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (copyReadout_pullFull H hG hne hGU hGV hrel s e hinj hb
    j hj L hL hT hmap (bipartiteBlock X a b)) x) y

include hmap in
theorem copyReadout_pullFull_state (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (t).FullBasis)) :
    ((copyReadout H hG hne hGU hGV hrel j hj L hT).ancilla A).mapState ρ =
      ((physicalReadout H s hinj hb L hL).ancilla A).mapState
        (((pullFull H hG hne hGU hGV hrel s e (W:=W)).ancilla A).mapState ρ) :=
  QState.ext (copyReadout_pullFull_ancilla H hG hne hGU hGV hrel s e hinj hb
    j hj L hL hT hmap A ρ.val)

include hmap in
/-- Whole-subsource agreement implies the literal doubled-copy marginal
agreement used by finite-source recovery. -/
theorem readout_eq_of_pullFull_eq (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (t).FullBasis)) (η : QState (A × s.RegionBasis W))
    (hη : ((pullFull H hG hne hGU hGV hrel s e (W:=W)).ancilla A).mapState ρ = η) :
    ((copyReadout H hG hne hGU hGV hrel j hj L hT).ancilla A).mapState ρ =
      ((physicalReadout H s hinj hb L hL).ancilla A).mapState η := by
  rw [copyReadout_pullFull_state H hG hne hGU hGV hrel s e hinj hb j hj L hL hT hmap A ρ,hη]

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
    (hσ : ((pullFull H hG hne hGU hGV hrel s e (W:=W)).ancilla A).mapState ρ =
      ((fromFinitePhysical H s hinj hb V₀ hWV).ancilla A).mapState σ) :
    ((copyReadout H hG hne hGU hGV hrel j hj L hT).ancilla A).mapState ρ =
      ((restriction (H:=H.siteBasis) ((labels_subset H s hb L hL).trans hWV)).ancilla A).mapState σ := by
  have hr := readout_eq_of_pullFull_eq H hG hne hGU hGV hrel s e hinj hb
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
    {Z : Set (Geometry.DoubledCompactSource.Source U V G)} (hWZ : e.map '' W ⊆ Z)
    (V₀ : Finset H.Site) (hWV : H.regionSites (s.map '' W) hb ⊆ V₀)
    (A : Type*) [Fintype A] [DecidableEq A]
    (ρ : QState (A × (t).FullBasis)) (σ : QState (A × Basis H.siteBasis V₀))
    (hσ : ((e.pullback hWZ).ancilla A).mapState ((((t).readout Z).ancilla A).mapState ρ) =
      ((fromFinitePhysical H s hinj hb V₀ hWV).ancilla A).mapState σ) :
    ((copyReadout H hG hne hGU hGV hrel j hj L hT).ancilla A).mapState ρ =
      ((restriction (H:=H.siteBasis) ((labels_subset H s hb L hL).trans hWV)).ancilla A).mapState σ := by
  have hp : ((pullFull H hG hne hGU hGV hrel s e (W:=W)).ancilla A).mapState ρ =
      ((e.pullback hWZ).ancilla A).mapState ((((t).readout Z).ancilla A).mapState ρ) :=
    QState.ext (pullback_readout_ancilla H hG hne hGU hGV hrel s e hWZ A ρ.val).symm
  exact readout_eq_of_pullFull_eq_fromFinite H hG hne hGU hGV hrel s e hinj hb
    j hj L hL hT hmap V₀ hWV A ρ σ (hp.trans hσ)

/-- The finite-source construction is the existing embedded-witness channel
when the physical host is supplied as a bounded ambient region. -/
theorem fromFinitePhysical_eq_toSource {Z : Set E} (hZ : Bornology.IsBounded Z)
    (hWZ : s.map '' W ⊆ Z) :
    fromFinitePhysical H s hinj hb (H.regionSites Z hZ) (H.regionSites_mono hb hZ hWZ) =
      FiniteEmbeddedWitness.toSource s hinj hZ hWZ := rfl

end ExtendibilityPaper.DoubledSubsourceReadout

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.DoubledSubsourceReadout.pullFull,
      ``ExtendibilityPaper.DoubledSubsourceReadout.pullback_readout,
      ``ExtendibilityPaper.DoubledSubsourceReadout.pullback_readout_ancilla,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copySites_subset_image,
      ``ExtendibilityPaper.DoubledSubsourceReadout.selected_mem_iff,
      ``ExtendibilityPaper.DoubledSubsourceReadout.selectedBasisEquiv_eq,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copyReadout_pullFull,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copyReadout_pullFull_ancilla,
      ``ExtendibilityPaper.DoubledSubsourceReadout.copyReadout_pullFull_state,
      ``ExtendibilityPaper.DoubledSubsourceReadout.readout_eq_of_pullFull_eq,
      ``ExtendibilityPaper.DoubledSubsourceReadout.fromFinitePhysical,
      ``ExtendibilityPaper.DoubledSubsourceReadout.physicalReadout_fromFinite,
      ``ExtendibilityPaper.DoubledSubsourceReadout.readout_eq_of_pullFull_eq_fromFinite,
      ``ExtendibilityPaper.DoubledSubsourceReadout.readout_eq_of_pullback_eq_fromFinite,
      ``ExtendibilityPaper.DoubledSubsourceReadout.fromFinitePhysical_eq_toSource] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
