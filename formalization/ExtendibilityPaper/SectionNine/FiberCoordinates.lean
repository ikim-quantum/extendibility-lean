import ExtendibilityPaper.SectionNine.FiberMoving
import ExtendibilityPaper.SectionNine.FiberAnchors
import ExtendibilityPaper.SectionNine.BridgeCompactness

/-! Moving readout tests in the literal host coordinates of the bridge
information convex set. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry Geometry.TameParameterSpace WorkingCollar Geometry.MicroRecipe
open TameSelectedQuantumChart
open FiniteSystem TameStateFamily TameSelectedTransportReadoutPath TameSelectedNearbyChannel
universe u v w vH wH uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {MH : Type vH} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type wH} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {b : SmoothBoundary d M N} {bH : SmoothBoundary d MH NH} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U X₀ : Set (Ambient d)}

variable {P : Type*} [TopologicalSpace P]
variable {f : Point bH R} {KH : Set NH} {hr : 0<r} {micro : ℝ}
variable {host : P → BufferedRelativePoint f KH (8*r) U}
variable {hw : 8*r<R} {K : Set N} {X : Set (Ambient d)}
variable (Y : Family (b := b) (H := H) (X₀ := X) (hr := hr) (hw := hw) host K)
variable (hX : Bornology.IsBounded X) (p : P)
open TameSelectedTransportReadoutReference ImmersedConstraints

/-- Native coordinates agree with an annular reference exactly when the
corresponding literal host subsystem has that physical density. -/
theorem known_iff_image
    (A : Type uA) [Fintype A] [DecidableEq A] (ref : QState (A × H.RegionBasis X hX))
    (ρ : QState (A × OriginalBasis (H := H) (host p).val)) :
    Y.Known hX A ref p ρ ↔
      (((workingSource H (host p).val (8*r) (by linarith only [hr]) hw).restriction
        (Y.large_visible p)).ancilla A).mapState
          (((fromOriginal (8*r) (by linarith only [hr]) hw (host p).val).ancilla A).mapState ρ) =
        ((FiniteEmbeddedWitness.toSource _ (Y.visibleImage_embedded p) hX
          (Y.visibleImage_enclosed p)).ancilla A).mapState ref := by
  refine ⟨Y.known_on_visibleImage hX p A ref ρ,?_⟩
  intro hi
  change ((Y.readout p).ancilla A).mapState ρ = _
  rw [←Y.large_readout p A ρ]
  let e := Y.large p
  let s := workingSource H (Y.point p) (3*r) (by linarith only [hr]) (by linarith only [hr,hw])
  let hV := visibleRegion_subset_selectedWitnessRegion b (3*r) K (2*r)
  have he := FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla_state e (visibleRegion b (3*r))
    (Y.visibleImage_embedded p) hX (Y.visibleImage_enclosed p) A ref
  have ht := FiniteEmbeddedWitness.restriction_toSource_ancilla s (Y.embedded p) hX (Y.enclosed p) hV A ref
  simp only [nativeReadout, SelectedSubsourceReadout.channel, SourceEmbedding.pullback,
    Family.reference, FiniteSelectedReference.channel,TameSelectedStateFamily.witnessReadout,
    QChannel.mapState_ancilla_comp]
  exact congrArg _ ((congrArg ((e.fromTarget (visibleRegion b (3*r))).ancilla A).mapState hi).trans
    (he.trans ht.symm))

/-- Ordinary host-coordinate marginal, without a spectator. -/
theorem reference_iff_image (ref : H.RegionState X hX)
    (ρ : QState (OriginalBasis (H := H) (host p).val)) :
    (Y.readout p).mapState ρ = (Y.reference hX p).mapState ref ↔
      ((workingSource H (host p).val (8*r) (by linarith only [hr]) hw).restriction
        (Y.large_visible p)).mapState
          ((fromOriginal (8*r) (by linarith only [hr]) hw (host p).val).mapState ρ) =
        (FiniteEmbeddedWitness.toSource _ (Y.visibleImage_embedded p) hX
          (Y.visibleImage_enclosed p)).mapState ref := by
  have h := known_iff_image Y hX p PUnit.{1} ((QChannel.addTrivialAncilla _).mapState ref)
    ((QChannel.addTrivialAncilla _).mapState ρ)
  simpa only [Family.Known,Family.visibleImage,QChannel.ancilla_addTrivialAncilla_state,
    QChannel.addTrivialAncilla_mapState_injective.eq_iff] using h

section TwoAnnuli

private theorem width_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ 8*r := by linarith only [hr]

variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable {X₂ : Bool → Set (Ambient d)} {K₂ : Bool → Set N}
variable (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hX₂ : ∀ i, Bornology.IsBounded (X₂ i)) (hXU : ∀ i, X₂ i ⊆ U)
variable (ann : ∀ i, Family (b := b) (H := H) (X₀ := X₂ i) (hr := hr)
  (hw := MainScales.constants_working_width_lt hr hscale) host (K₂ i))

/-- Convert the comparison fibers to the two literal partial trace
equations in Section 9's `SigmaSeparate`. The reference on the whole
immersed source is used only through its two specified readouts. -/
theorem physicalFrozen_iff_sigmaSeparate
    (σg : (workingSource H (host p).val (8*r) (width_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale)).State)
    (hσg : ∀ i, ((workingSource H (host p).val (8*r) (width_nonneg hr)
      (MainScales.constants_working_width_lt hr hscale)).readout ((ann i).visibleImage p)).mapState σg =
      (FiniteEmbeddedWitness.toSource _ ((ann i).visibleImage_embedded p) (hX₂ i)
        ((ann i).visibleImage_enclosed p)).mapState ((H.restriction (hX₂ i) hU (hXU i)).mapState σ))
    (ρ : QState (OriginalBasis (H := H) (host p).val)) :
    ρ ∈ physicalFrozen hU σ hscale hX₂ hXU ann p ↔
      (fromOriginal (8*r) (width_nonneg hr) (MainScales.constants_working_width_lt hr hscale)
        (host p).val).mapState ρ ∈
      SigmaSeparate _ (BallDataOn.ofFiniteState (R := R) hU σ)
        (visibleRegion_subset_selectedWitnessRegion bH (8*r) KH (2*r))
        (MainScales.constants_reference_le_data hr hscale)
        ((ann false).large_visible p) ((ann true).large_visible p) σg := by
  constructor
  · rintro ⟨hρ,hknown⟩
    refine ⟨hρ,?_,?_⟩
    · exact ((reference_iff_image (ann false) (hX₂ false) p _ ρ).mp (hknown false)).trans (hσg false).symm
    · exact ((reference_iff_image (ann true) (hX₂ true) p _ ρ).mp (hknown true)).trans (hσg true).symm
  · rintro ⟨hρ,h₁,h₂⟩
    refine ⟨hρ,?_⟩
    intro i
    apply (reference_iff_image (ann i) (hX₂ i) p _ ρ).mpr
    cases i
    · exact h₁.trans (hσg false)
    · exact h₂.trans (hσg true)

/-- Source coordinates for the host at one endpoint of a deformation. -/
abbrev endpointSource := workingSource H (host p).val (8*r) (width_nonneg hr)
  (MainScales.constants_working_width_lt hr hscale)

/-- The reference state on the actual occurrence set of one annulus. -/
def annularReference (i : Bool) :=
  (FiniteEmbeddedWitness.toSource _ ((ann i).visibleImage_embedded p) (hX₂ i)
    ((ann i).visibleImage_enclosed p)).mapState ((H.restriction (hX₂ i) hU (hXU i)).mapState σ)

/-- The parameter used by `SigmaSeparate` can be constructed from its two
marginals. Disjointness here is on source occurrences, so the physical
images may overlap. -/
def coordinateAnchor (hd : Disjoint ((ann false).visibleImage p) ((ann true).visibleImage p)) :=
  (exists_separate_anchor (endpointSource (H := H) (host := host) (hr := hr) p hscale) hd
    (annularReference p hscale hU σ hX₂ hXU ann false)
    (annularReference p hscale hU σ hX₂ hXU ann true)).choose

theorem coordinateAnchor_marginal (hd : Disjoint ((ann false).visibleImage p) ((ann true).visibleImage p))
    (i : Bool) :
    ((endpointSource (H := H) (host := host) (hr := hr) p hscale).readout
      ((ann i).visibleImage p)).mapState (coordinateAnchor p hscale hU σ hX₂ hXU ann hd) =
      annularReference p hscale hU σ hX₂ hXU ann i := by
  have h := (exists_separate_anchor (endpointSource (H := H) (host := host) (hr := hr) p hscale) hd
    (annularReference p hscale hU σ hX₂ hXU ann false)
    (annularReference p hscale hU σ hX₂ hXU ann true)).choose_spec
  cases i
  · exact h.1
  · exact h.2

/-- The separate vacuum sector of the bridge at this endpoint, in the
source-coordinate convention used in the rest of Section 9. -/
def separateAt (hd : Disjoint ((ann false).visibleImage p) ((ann true).visibleImage p)) :=
  SigmaSeparate _ (BallDataOn.ofFiniteState (R := R) hU σ)
    (visibleRegion_subset_selectedWitnessRegion bH (8*r) KH (2*r))
    (MainScales.constants_reference_le_data hr hscale)
    ((ann false).large_visible p) ((ann true).large_visible p)
    (coordinateAnchor p hscale hU σ hX₂ hXU ann hd)

def endpointComparison (hd : Disjoint ((ann false).visibleImage p) ((ann true).visibleImage p)) :
    ChannelIso (physicalFrozen hU σ hscale hX₂ hXU ann p) (separateAt p hscale hU σ hX₂ hXU ann hd) := by
  let hw := MainScales.constants_working_width_lt hr hscale
  let src := (host p).val
  let fromOrig := fromOriginal (H := H) (8*r) (width_nonneg hr) hw src
  let toOrig := toOriginal (H := H) (8*r) (width_nonneg hr) hw src
  have hm := physicalFrozen_iff_sigmaSeparate p hscale hU σ hX₂ hXU ann
    (coordinateAnchor p hscale hU σ hX₂ hXU ann hd) (coordinateAnchor_marginal p hscale hU σ hX₂ hXU ann hd)
  refine ⟨fromOrig,toOrig,fun ρ h => (hm ρ).mp h,?_,fun ρ _ => toOriginal_fromOriginal _ _ _ _ ρ,
    fun ρ _ => fromOriginal_toOriginal _ _ _ _ ρ⟩
  intro ρ hρ
  apply (hm _).mpr
  exact (fromOriginal_toOriginal (8*r) (width_nonneg hr) hw src ρ).symm ▸ hρ

/-- Proposition 9.5 on the two actual separate bridge sectors for moving
annular families. The only disjointness needed for the two separate tests
is disjointness of the occurrence sets at the endpoints. -/
def sigmaSeparateComparison (hhost : Continuous host) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hKH : IsClopen KH) (hK : ∀ i, IsClopen (K₂ i))
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU σ)
      (standardScheduledConfigurations d micro r))
    {q : P} (γ : Path p q)
    (hp : Disjoint ((ann false).visibleImage p) ((ann true).visibleImage p))
    (hq : Disjoint ((ann false).visibleImage q) ((ann true).visibleImage q)) :
    ChannelIso (separateAt p hscale hU σ hX₂ hXU ann hp) (separateAt q hscale hU σ hX₂ hXU ann hq) :=
  (endpointComparison p hscale hU σ hX₂ hXU ann hp).symm.trans
    ((physicalComparison hhost hU σ hmicro hsmall hscale hKH hdata hK hX₂ hXU ann γ).trans
      (endpointComparison q hscale hU σ hX₂ hXU ann hq))

end TwoAnnuli
section JointAnnulus

variable (hscale : r ≤ (MainScales.constants d).macroscopic*R)
variable (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hXU : X ⊆ U)
variable (J : Family (b := b) (H := H) (X₀ := X) (hr := hr)
  (hw := MainScales.constants_working_width_lt hr hscale) host K)

def jointReference :=
  (FiniteEmbeddedWitness.toSource _ (J.visibleImage_embedded p) hX
    (J.visibleImage_enclosed p)).mapState ((H.restriction hX hU hXU).mapState σ)

def jointAnchor := (exists_joint_anchor (endpointSource (H := H) (host := host)
  (hr := hr) p hscale) (J.visibleImage p) (jointReference hX p hscale hU σ hXU J)).choose

def jointAt :=
  Sigma11 _ (BallDataOn.ofFiniteState (R := R) hU σ) (visibleRegion bH (8*r))
    (selectedWitnessRegion bH (8*r) KH (2*r)) (J.visibleImage p) (J.large_visible p)
    (visibleRegion_subset_selectedWitnessRegion bH (8*r) KH (2*r))
    (jointAnchor hX p hscale hU σ hXU J) r (MainScales.constants_reference_le_data hr hscale)

private theorem physicalFrozen_iff_sigmaJoint (ρ : QState (OriginalBasis (H := H) (host p).val)) :
    ρ ∈ physicalFrozen hU σ hscale (fun _ : Unit => hX) (fun _ => hXU) (fun _ => J) p ↔
    (fromOriginal (8*r) (width_nonneg hr) (MainScales.constants_working_width_lt hr hscale)
      (host p).val).mapState ρ ∈ jointAt hX p hscale hU σ hXU J := by
  have h := (exists_joint_anchor (endpointSource (H := H) (host := host) (hr := hr) p hscale)
    (J.visibleImage p) (jointReference hX p hscale hU σ hXU J)).choose_spec
  constructor
  · rintro ⟨hρ,hf⟩
    exact ⟨hρ,((reference_iff_image J hX p _ ρ).mp (hf ())).trans h.symm⟩
  · rintro ⟨hρ,hf⟩
    exact ⟨hρ,fun _ => (reference_iff_image J hX p _ ρ).mpr (hf.trans h)⟩

private def jointEndpointComparison :
    ChannelIso (physicalFrozen hU σ hscale (fun _ : Unit => hX) (fun _ => hXU) (fun _ => J) p)
      (jointAt hX p hscale hU σ hXU J) := by
  let hw := MainScales.constants_working_width_lt hr hscale
  let src := (host p).val
  have hm := physicalFrozen_iff_sigmaJoint hX p hscale hU σ hXU J
  refine ⟨fromOriginal (8*r) (width_nonneg hr) hw src,toOriginal (8*r) (width_nonneg hr) hw src,
    fun ρ h => (hm ρ).mp h,?_,fun ρ _ => toOriginal_fromOriginal _ _ _ _ ρ,
    fun ρ _ => fromOriginal_toOriginal _ _ _ _ ρ⟩
  intro ρ hρ
  apply (hm _).mpr
  exact (fromOriginal_toOriginal (8*r) (width_nonneg hr) hw src ρ).symm ▸ hρ

/-- Joint-fiber version in the literal `Sigma11` coordinates. The supplied
moving readout is the full embedded union, with a single correlated
reference density throughout. -/
def sigmaJointComparison (hhost : Continuous host) {micro : ℝ} (hmicro : 0<micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hKH : IsClopen KH) (hK : IsClopen K)
    (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU σ)
      (standardScheduledConfigurations d micro r))
    {q : P} (γ : Path p q) :
    ChannelIso (jointAt hX p hscale hU σ hXU J) (jointAt hX q hscale hU σ hXU J) :=
  (jointEndpointComparison hX p hscale hU σ hXU J).symm.trans
    ((physicalComparison hhost hU σ hmicro hsmall hscale hKH hdata (fun _ : Unit => hK)
      (fun _ => hX) (fun _ => hXU) (fun _ => J) γ).trans
      (jointEndpointComparison hX q hscale hU σ hXU J))

end JointAnnulus
end ExtendibilityPaper.SectionNine.MovingAnnuli
