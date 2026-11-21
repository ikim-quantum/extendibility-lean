import ExtendibilityPaper.SectionNine.FiberCoordinates
import ExtendibilityPaper.Quantum.TameSelectedEmbeddedReferencePath

/-! The embedded initial density supplies the joint annular and arm constraints, and the selected host path transports both with one channel. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.TransportedSeed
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
variable {host : P → BufferedRelativePoint f KH (8*r) U} (hhost : Continuous host)
variable (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
variable (hmicro : 0<micro) (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
variable (hscale : r ≤ (MainScales.constants d).macroscopic*R) (hKH : IsClopen KH)
variable (hdata : Admission.IsReferenceExtendible (BallDataOn.ofFiniteState (R := R) hU σ)
  (standardScheduledConfigurations d micro r))
variable (A : Type uA) [Fintype A] [DecidableEq A]
variable {ι : Type*} {K : ι → Set N} {X : ι → Set (Ambient d)}
variable (hK : ∀ i, IsClopen (K i)) (hX : ∀ i, Bornology.IsBounded (X i))
variable (hXU : ∀ i, X i ⊆ U)
variable (Y : ∀ i, Family (b := b) (H := H) (X₀ := X i) (hr := hr)
  (hw := MainScales.constants_working_width_lt hr hscale) host (K i))

open TameSelectedEmbeddedReferencePath MovingAnnuli ImmersedConstraints

/-- At an embedded endpoint the pullback of the actual physical density already
satisfies every moving readout, including readouts on disconnected unions. -/
theorem embedded_initial {p : P}
    (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val) :
    (reference hU KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val hp).mapState σ ∈
      physicalFrozen hU σ hscale hX hXU Y p := by
  constructor
  · unfold states TameSelectedStateFamily.stateSet
    simp only [Set.mem_ofPred_eq,reference,QChannel.mapState_comp,fromOriginal_toOriginal]
    exact FiniteEmbeddedWitness.toSource_mem_informationConvexOn _ hp.1 hU hp.2 σ
      (visibleRegion_subset_selectedWitnessRegion bH (8*r) KH (2*r)) _
  · intro i
    apply (reference_iff_image (Y i) (hX i) p _ _).mpr
    simp only [reference,QChannel.mapState_comp,fromOriginal_toOriginal]
    rw [FiniteEmbeddedWitness.restriction_toSource,FiniteEmbeddedReferenceWindow.toSource_restrict]

/-- Start with the embedded density, then use the actual CPTP comparison of
the host path. This single construction works for all observed subfamilies. -/
def transported {p q : P} (γ : Path p q)
    (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val) :
    QState (OriginalBasis (H := H) (host q).val) :=
  ((TameSelectedTransport.bufferedTransport.{u,vH,wH,0} (BallDataOn.ofFiniteState (R := R) hU σ)
    f KH hr hmicro hsmall hscale hKH hdata).comparison (γ.map hhost)).forward.mapState
    ((reference hU KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val hp).mapState σ)

/-- The transported state has a positive outer witness independently of
the selection of any observed subregions. -/
theorem transported_mem {p q : P} (γ : Path p q)
    (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val) :
    transported hhost hU σ hmicro hsmall hscale hKH hdata γ hp ∈
      states (BallDataOn.ofFiniteState (R := R) hU σ) KH hr (MainScales.constants_working_width_lt hr hscale)
        (MainScales.constants_reference_le_data hr hscale) (host q).val := by
  apply ((TameSelectedTransport.bufferedTransport.{u,vH,wH,0} (BallDataOn.ofFiniteState (R := R) hU σ)
    f KH hr hmicro hsmall hscale hKH hdata).comparison (γ.map hhost)).forward_mem
  unfold states TameSelectedStateFamily.stateSet
  simp only [Set.mem_ofPred_eq,reference,QChannel.mapState_comp,fromOriginal_toOriginal]
  exact FiniteEmbeddedWitness.toSource_mem_informationConvexOn _ hp.1 hU hp.2 σ
    (visibleRegion_subset_selectedWitnessRegion bH (8*r) KH (2*r)) _

include hK in
theorem transported_frozen {p q : P} (γ : Path p q)
    (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val) :
    transported hhost hU σ hmicro hsmall hscale hKH hdata γ hp ∈
      physicalFrozen hU σ hscale hX hXU Y q :=
  (physicalComparison hhost hU σ hmicro hsmall hscale hKH hdata hK hX hXU Y γ).forward_mem _
    (embedded_initial hU σ hscale hX hXU Y hp)

include hK hX in
/-- Literal occurrence marginal at the terminal visible patch. -/
theorem transported_occurrences {p q : P} (γ : Path p q)
    (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val)
    (i : ι) :
    ((workingSource H (host q).val (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale)).restriction ((Y i).large_visible q)).mapState
      ((fromOriginal (8*r) (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale)
        (host q).val).mapState (transported hhost hU σ hmicro hsmall hscale hKH hdata γ hp)) =
      (FiniteEmbeddedWitness.toSource _ ((Y i).visibleImage_embedded q) hU
        (((Y i).visibleImage_enclosed q).trans (hXU i))).mapState σ := by
  have ht := (transported_frozen hhost hU σ hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp).2 i
  exact ((reference_iff_image (Y i) (hX i) q _ _).mp ht).trans
    (FiniteEmbeddedReferenceWindow.toSource_restrict _ _ hU (hX i) (hXU i) _ σ)

include hK hX in
/-- The same exact physical reference is present on every subset after
cap truncation. The subsets may omit arbitrary sites on either arm. -/
theorem transported_subregion {p q : P} (γ : Path p q)
    (hp : EmbeddedIn (H := H) (X₀ := U) KH hr (MainScales.constants_working_width_lt hr hscale) (host p).val)
    (i : ι) {V : Set (Completion bH (8*r))} (hV : V ⊆ (Y i).visibleImage q) :
    ((workingSource H (host q).val (8*r) (by linarith only [hr])
      (MainScales.constants_working_width_lt hr hscale)).restriction (hV.trans ((Y i).large_visible q))).mapState
      ((fromOriginal (8*r) (by linarith only [hr]) (MainScales.constants_working_width_lt hr hscale)
        (host q).val).mapState (transported hhost hU σ hmicro hsmall hscale hKH hdata γ hp)) =
      (FiniteEmbeddedWitness.toSource _ (((Y i).visibleImage_embedded q).mono hV) hU
        ((image_mono hV).trans (((Y i).visibleImage_enclosed q).trans (hXU i)))).mapState σ := by
  have ht := transported_occurrences hhost hU σ hmicro hsmall hscale hKH hdata hK hX hXU Y γ hp i
  rw [← FiniteEmbeddedWitness.restriction_toSource _ ((Y i).visibleImage_embedded q) hU
    (((Y i).visibleImage_enclosed q).trans (hXU i)) hV, ← ht]
  exact (FiniteSystem.restrictState_trans _ _ _).symm

end ExtendibilityPaper.SectionNine.TransportedSeed
